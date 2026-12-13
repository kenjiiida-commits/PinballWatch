#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
眺めるピンボール（Pinball Watch） v0.13.0
自動で動き続けるピンボールを眺めるためのソフト。
台の大きさ・ボールの重さ・傾きは実物のピンボール台に合わせています。
  台: 幅 514mm × 奥行 1067mm（20.25 × 42 インチ）
  ボール: 直径 27mm（1-1/16 インチ）
  傾き: 6.5 度
物理計算は自作（外部ライブラリ不要、PySide6 だけで動きます）。
License: MIT  Author: 飯田顕治
"""
import bisect
import copy
import math
import os
import random
import struct
import sys
import wave

from PySide6.QtCore import (Qt, QTimer, QElapsedTimer, QPointF, QTime,
                            QSettings, QUrl, QRectF, QStandardPaths, QDateTime, QDate)
from PySide6.QtGui import (QPainter, QColor, QPen, QBrush, QRadialGradient,
                           QFont, QPainterPath, QPolygonF, QImage)
from PySide6.QtWidgets import QApplication, QWidget

try:
    from PySide6.QtMultimedia import QSoundEffect
    HAVE_SOUND = True
except Exception:          # QtMultimedia が入っていないときは音なしで動く
    HAVE_SOUND = False

VERSION = "0.13.0"

# 物理の計算だけで使う乱数（リプレイで同じ動きを再現するため、画面の演出用とは分ける）
rnd = random.Random()

# ---- 実物に合わせた寸法（単位: mm, 秒） ----
TW, TH = 514.0, 1067.0          # 台の幅・奥行
BALL_R = 13.5                   # ボールの半径
GRAVITY = 9800.0 * math.sin(math.radians(6.5))   # 傾き6.5度の重力（約1110 mm/s²）
DT = 1.0 / 1200.0               # 物理計算の刻み（1/1200秒）
MAX_SPEED = 5500.0
MINI_Z = 160.0                  # ミニ台の高さ（mm）
LANE_X = 474.0                  # 打ち出しレーンの壁
ROLL_DAMP = 0.06                # 転がり抵抗（毎秒の減速割合）
G_FULL = 9800.0 * math.cos(math.radians(6.5))    # ランプの坂にかかる重力


def rubber(base, speed):
    """ゴムは強く当たるほど跳ね返りが弱くなる（本物の性質）"""
    return max(0.35, base - speed / 9000.0)


class Ball:
    def __init__(self, x, y, vx, vy):
        self.x, self.y, self.vx, self.vy = x, y, vx, vy
        self.trail = []
        self.still = 0.0
        self.py = y
        self.held = False
        self.ramp_s = None      # ランプの上にいるときの位置（入口からの距離）
        self.ramp_v = 0.0
        self.ramp_cool = 0.0
        self.nudge_checked = False
        self.track = None       # いま乗っているレール（ランプ・地下・エレベーター・ワイヤー）
        self.level = 0          # 0 = 下の台、1 = ミニ台
        self.locked = False     # ミニ台のロック穴に止められている
        self.mini_t = 0.0       # ミニ台にいる時間
        self.vortex = None      # 渦巻きの中にいるとき [半径, 角度, 回る速さ, 中へ向かう速さ]


class Ramp:
    """2階建てのランプ。点を結んだなめらかな道と、高さの山を持つ"""

    def __init__(self, ctrl, peak_index, height):
        pts = []
        n = len(ctrl)
        peak_sample = 0
        for i in range(n - 1):
            p0 = ctrl[max(0, i - 1)]
            p1, p2 = ctrl[i], ctrl[i + 1]
            p3 = ctrl[min(n - 1, i + 2)]
            if i == peak_index:
                peak_sample = len(pts)
            for k in range(12):
                t = k / 12
                t2, t3 = t * t, t * t * t
                x = 0.5 * (2 * p1[0] + (-p0[0] + p2[0]) * t +
                           (2 * p0[0] - 5 * p1[0] + 4 * p2[0] - p3[0]) * t2 +
                           (-p0[0] + 3 * p1[0] - 3 * p2[0] + p3[0]) * t3)
                y = 0.5 * (2 * p1[1] + (-p0[1] + p2[1]) * t +
                           (2 * p0[1] - 5 * p1[1] + 4 * p2[1] - p3[1]) * t2 +
                           (-p0[1] + 3 * p1[1] - 3 * p2[1] + p3[1]) * t3)
                pts.append((x, y))
        pts.append(ctrl[-1])
        self.pts = pts
        self.cum = [0.0]
        for (ax, ay), (bx, by) in zip(pts, pts[1:]):
            self.cum.append(self.cum[-1] + math.hypot(bx - ax, by - ay))
        self.length = self.cum[-1]
        self.s_peak = self.cum[peak_sample]
        self.height = height
        self.kind, self.speed, self.hidden, self.nxt = "ramp", 0.0, False, None

    def _seg(self, s):
        s = max(0.0, min(self.length, s))
        i = max(0, min(len(self.pts) - 2, bisect.bisect_right(self.cum, s) - 1))
        return i, s

    def pos(self, s):
        i, s = self._seg(s)
        l = self.cum[i + 1] - self.cum[i]
        t = 0 if l == 0 else (s - self.cum[i]) / l
        (ax, ay), (bx, by) = self.pts[i], self.pts[i + 1]
        return ax + (bx - ax) * t, ay + (by - ay) * t

    def tangent(self, s):
        i, _ = self._seg(s)
        (ax, ay), (bx, by) = self.pts[i], self.pts[i + 1]
        l = math.hypot(bx - ax, by - ay) or 1.0
        return (bx - ax) / l, (by - ay) / l

    def h(self, s):
        if s < self.s_peak:
            return self.height * max(0.0, s) / self.s_peak
        return self.height * max(0.0, self.length - s) / (self.length - self.s_peak)

    def slope(self, s):
        if s < self.s_peak:
            return self.height / self.s_peak
        return -self.height / (self.length - self.s_peak)


class Track(Ramp):
    """ワイヤーレール・エレベーター・地下通路。高さは始めから終わりまでなめらかに変わる"""

    def __init__(self, ctrl, h_start, h_end, kind="wire", speed=0.0, hidden=False,
                 nxt=None, curve=1.0):
        super().__init__(ctrl, 0, 0.0)
        self.kind, self.speed, self.hidden, self.nxt = kind, speed, hidden, nxt
        self.h0, self.h1, self.curve = h_start, h_end, curve

    def h(self, s):
        f = max(0.0, min(1.0, s / self.length)) ** self.curve
        return self.h0 + (self.h1 - self.h0) * f

    def slope(self, s):
        e = 2.0
        return (self.h(s + e) - self.h(s - e)) / (2 * e)


class Flipper:
    def __init__(self, px, py, side, length=76.0, r0=11.0, r1=6.0, level=0):
        self.px, self.py, self.side = px, py, side   # side: 1=左, -1=右
        self.length = length         # 下の台は3インチ
        self.r0, self.r1 = r0, r1    # 根元と先の太さ（半径）
        self.level = level
        self.rest = math.radians(30)
        self.up = math.radians(-26)
        self.angle = self.rest
        self.omega = 0.0
        self.pressed = False
        self.hold = 0.0
        self.wait = -1.0

    def point(self, t):
        a = self.angle
        return (self.px + self.side * math.cos(a) * self.length * t,
                self.py + math.sin(a) * self.length * t)

    def vel(self, t):
        a = self.angle
        s = t * self.length * self.omega
        return (-self.side * math.sin(a) * s, math.cos(a) * s)

    def update(self, dt):
        if self.pressed:
            self.omega = -38.0       # 上げるのは速く（ソレノイド）
        else:
            self.omega = 18.0        # 戻るのはゆっくり
        self.angle += self.omega * dt
        if self.angle <= self.up:
            self.angle, self.omega = self.up, 0.0
        elif self.angle >= self.rest:
            self.angle, self.omega = self.rest, 0.0


# 日替わりの台（動かせる仕掛けの置き場所）。0 番が最初の台
LAYOUTS = [
    {"name": "はじまり",
     "bumpers": [(170, 300), (304, 300), (237, 410)], "bell": (215, 252),
     "posts": [(105, 560), (369, 560), (237, 640), (95, 430), (379, 430)],
     "windmill": (300, 770), "disc": (175, 690), "mtarget": (237, 470), "magnet": (237, 525)},
    # ここから下は、自動で作ってシミュレーションで確かめた配置
    {"name": "星座",
     "bumpers": [(266, 437), (204, 309), (301, 342)], "bell": (265, 255),
     "posts": [(244, 660), (106, 621), (89, 521), (194, 663), (379, 578)],
     "windmill": (252, 780), "disc": (289, 611), "mtarget": (295, 518), "magnet": (220, 481)},
    {"name": "迷い道",
     "bumpers": [(215, 338), (223, 430), (312, 305)], "bell": (189, 260),
     "posts": [(347, 599), (118, 655), (236, 645), (318, 420), (108, 601)],
     "windmill": (180, 738), "disc": (270, 719), "mtarget": (298, 513), "magnet": (251, 547)},
    {"name": "三つ星",
     "bumpers": [(218, 311), (298, 437), (113, 458)], "bell": (299, 334),
     "posts": [(380, 584), (110, 590), (172, 660), (223, 387), (215, 440)],
     "windmill": (213, 730), "disc": (276, 627), "mtarget": (299, 519), "magnet": (210, 482)},
    {"name": "流れ星",
     "bumpers": [(268, 308), (226, 441), (113, 460)], "bell": (190, 284),
     "posts": [(213, 680), (326, 599), (109, 618), (375, 565), (268, 680)],
     "windmill": (286, 768), "disc": (155, 690), "mtarget": (295, 514), "magnet": (318, 558)},
    {"name": "花火",
     "bumpers": [(114, 464), (291, 393), (222, 272)], "bell": (293, 311),
     "posts": [(314, 561), (252, 593), (205, 414), (275, 644), (392, 579)],
     "windmill": (307, 758), "disc": (189, 685), "mtarget": (284, 488), "magnet": (236, 625)},
    {"name": "月夜",
     "bumpers": [(267, 302), (295, 405), (111, 459)], "bell": (180, 281),
     "posts": [(128, 630), (230, 679), (269, 571), (113, 562), (328, 585)],
     "windmill": (180, 752), "disc": (303, 761), "mtarget": (288, 507), "magnet": (274, 609)},
]


class Table:
    def __init__(self, layout=0):
        self.balls = []
        self.walls = []       # (ax, ay, bx, by, 半径, 反発)
        self.kickers = []     # スリングショット (ax, ay, bx, by, 光る時間)
        self.bumpers = []     # [x, y, r, 光る時間]
        self.posts = []       # (x, y, r)
        self.hits = 0
        self.events = []      # 音を鳴らすための出来事
        self.drops = []       # ドロップターゲット [x, y1, y2, 倒れている]
        self.drop_reset = 0.0
        self.score = 0
        self.super_time = 0.0     # 両方のレーンが光るとバンパー得点2倍
        self.roll_reset = 0.0
        self.time = 0.0
        self.steps = 0            # 何回計算したか（リプレイの目印）
        self.nudges = []          # ナッジした時刻（揺らしすぎ防止）
        self.shake = 0.0          # 画面の揺れ
        self.msg, self.msg_t = "", 0.0    # 表示器に出す文字
        self.fx = []              # 画面の演出（種類, x, y）
        self.ramp_count = 0
        self.mb = False           # マルチボール中
        self.combo, self.last_major = 0, -10.0
        self.locks = 0            # ミニ台にロックしているボールの数
        self.elev_lit = True      # キックアウト穴からエレベーターへ行ける
        self.vortex_lit = True    # ランプの途中から渦巻きへ行ける
        self.next_million = 1000000
        self.build()
        self.layout = layout % len(LAYOUTS)
        self.apply_layout(LAYOUTS[self.layout])
        self.flippers = [Flipper(150.0, 958.0, 1), Flipper(324.0, 958.0, -1),
                         Flipper(310.0, 236.0, 1, 36.0, 6.0, 4.0, level=1),
                         Flipper(420.0, 236.0, -1, 36.0, 6.0, 4.0, level=1)]

    def build(self):
        w = self.walls
        # 上のアーチ（半円をこまかい線で）
        cx, cy, r = TW / 2, TW / 2, TW / 2
        n = 32
        pts = [(cx + r * math.cos(math.pi + math.pi * i / n),
                cy + r * math.sin(math.pi + math.pi * i / n)) for i in range(n + 1)]
        for (ax, ay), (bx, by) in zip(pts, pts[1:]):
            w.append((ax, ay, bx, by, 3.0, 0.35))
        w.append((0, cy, 0, TH, 3.0, 0.35))              # 左の壁
        w.append((TW, cy, TW, TH, 3.0, 0.35))            # 右の壁
        w.append((LANE_X, 300, LANE_X, TH, 3.0, 0.35))   # 打ち出しレーンの壁
        w.append((45, 280, 45, 620, 3.0, 0.35))          # 左オービットの壁
        w.append((LANE_X, 1045, TW, 1045, 3.0, 0.2))     # レーンの底
        # インレーンのガイド（フリッパーへ流す）
        w.append((0, 800, 145, 944, 4.0, 0.4))
        w.append((LANE_X, 800, LANE_X - 145, 944, 4.0, 0.4))
        # スリングショット（三角形。斜めの面がはじく）
        for (ax, ay, bx, by) in [(70, 700, 70, 800), (70, 800, 125, 835)]:
            w.append((ax, ay, bx, by, 5.0, 0.5))
        for (ax, ay, bx, by) in [(LANE_X - 70, 700, LANE_X - 70, 800),
                                 (LANE_X - 70, 800, LANE_X - 125, 835)]:
            w.append((ax, ay, bx, by, 5.0, 0.5))
        self.kickers = [[70, 700, 125, 835, 0.0],
                        [LANE_X - 70, 700, LANE_X - 125, 835, 0.0]]
        # ポップバンパー
        self.bumpers = [[170.0, 300.0, 30.0, 0.0], [304.0, 300.0, 30.0, 0.0],
                        [237.0, 410.0, 30.0, 0.0]]
        # ゴムのポスト
        self.posts = [(105.0, 560.0, 9.0), (LANE_X - 105.0, 560.0, 9.0),
                      (237.0, 640.0, 9.0), (95.0, 430.0, 9.0),
                      (LANE_X - 95.0, 430.0, 9.0)]
        # ドロップターゲット（右の壁ぎわに3つ）
        self.drops = [[462.0, y, y + 26.0, False] for y in (470.0, 504.0, 538.0)]
        # 一方通行ゲート（打ち出したボールは通すが、戻ってきたボールは台へ流す）
        self.gate = (TW, 262.0, LANE_X, 300.0)
        # 左オービットのスピナー
        self.spinner = {"y": 470.0, "x1": 3.0, "x2": 42.0, "angle": 0.0, "omega": 0.0}
        # キックアウト穴（ボールを少し持ってから打ち出す）
        self.saucer = {"x": 330.0, "y": 660.0, "ball": None, "t": 0.0, "cool": 0.0}
        # 鐘（当たるとカーンと鳴って揺れる）
        self.bell = {"x": 215.0, "y": 252.0, "r": 17.0, "swing": 0.0, "ring": 0.0}
        # 小さな穴（ドイーンと鳴ってから高速で打ち出す）
        # ランプ（入口は真ん中左、上の階を通って左のインレーンへ戻る）
        self.ramp = Ramp([(178, 532), (170, 470), (160, 400), (148, 335), (132, 285),
                          (100, 264), (70, 274), (48, 310), (32, 370), (25, 450),
                          (24, 550), (26, 650), (30, 760)], peak_index=4, height=120.0)
        # 地下通路 → エレベーター → ミニ台、ミニ台から らせんのワイヤーレールで下の台へ
        self.subway = Track([(330, 660), (375, 700), (425, 690), (455, 640)], 0, 0,
                            kind="subway", speed=320.0, hidden=True, nxt="elevator")
        self.elevator = Track([(455, 640), (455, 520), (455, 300), (455, 140),
                               (448, 108), (428, 100)], 0, MINI_Z + 10, kind="tube",
                              speed=240.0, nxt="mini", curve=0.8)
        spiral = []
        for i in range(19):                               # 1回半のらせん
            a = math.radians(-120 + i * 30)
            spiral.append((395 + 38 * math.cos(a), 430 + 38 * math.sin(a)))
        self.corkscrew = Track([(365, 262), (368, 320)] + spiral +
                               [(425, 520), (425, 640), (438, 730), (447, 772)],
                               MINI_Z, 0, kind="wire", nxt="main")
        # 渦巻き（上の階のすり鉢）：ランプのいちばん高い所から分かれて入り、
        # 中心の穴から地下を通ってキックアウト穴へ
        self.vx_ = {"x": 112.0, "y": 150.0, "R": 52.0, "spin": 0.0}
        self.vfeed = Track([(132, 285), (142, 250), (152, 222), (158, 196)], 120, 135,
                           kind="wire", nxt="vortex")
        self.vdrop = Track([(112, 150), (150, 260), (215, 400), (280, 560), (330, 660)],
                           0, 0, kind="subway", speed=650.0, hidden=True, nxt="saucer")
        self.tracks = [self.subway, self.elevator, self.corkscrew, self.vfeed, self.vdrop]
        # ミニ台（高さ160mmの小さな台）
        mw = []
        for seg in [(290, 110, 320, 80), (320, 80, 410, 80), (410, 80, 440, 110),
                    (290, 110, 290, 215), (440, 110, 440, 215),
                    (290, 215, 306, 232), (440, 215, 424, 232)]:
            mw.append(seg + (3.0, 0.4))
        self.mini_walls = mw
        self.mini_bumpers = [[333.0, 168.0, 14.0, 0.0], [397.0, 168.0, 14.0, 0.0]]
        self.mini_cup = {"x": 365.0, "y": 122.0, "cool": 0.0, "release": 0.0}
        # 動くおもちゃ：風車・ランプの扉・左右に動く的
        self.windmill = {"x": 300.0, "y": 770.0, "len": 30.0, "angle": 0.0, "w": 4.0}
        self.door = {"open": 1.0, "want": 1.0, "timer": rnd.uniform(6, 12)}
        self.mtarget = {"x": 237.0, "y": 470.0, "t": 0.0, "lit": 0.0, "cx": 237.0}
        # マグネット（ときどき動いて、ボールをつかんで投げる）
        self.magnet = {"x": 237.0, "y": 525.0, "on": 0.0, "next": rnd.uniform(12, 20),
                       "ball": None, "hold": 0.0}
        # 回転ディスク
        self.disc = {"x": 175.0, "y": 690.0, "r": 42.0, "w": 7.0, "angle": 0.0,
                     "flip": 15.0}
        self.scoop = {"x": 392.0, "y": 330.0, "ball": None, "t": 0.0, "cool": 0.0,
                      "pulse": 0.0, "count": 0}
        # 上のロールオーバーレーン
        self.rollovers = [[213.5, False, 0.0], [260.5, False, 0.0]]
        # 上の小さなレーン仕切り
        for x in (190.0, 237.0, 284.0):
            w.append((x, 150, x, 205, 4.0, 0.5))

    # ---- ボール ----
    def launch(self):
        b = Ball(494.0, 1045 - BALL_R - 1, 0.0, -rnd.uniform(2300, 2900))
        self.balls.append(b)
        self.events.append(("launch", 1.0))

    # ---- 当たり判定 ----
    @staticmethod
    def _closest(px, py, ax, ay, bx, by):
        dx, dy = bx - ax, by - ay
        l2 = dx * dx + dy * dy
        t = 0.0 if l2 == 0 else max(0.0, min(1.0, ((px - ax) * dx + (py - ay) * dy) / l2))
        return t, ax + dx * t, ay + dy * t

    @staticmethod
    def _bounce(b, nx, ny, svx, svy, rest, fric=0.02):
        rvx, rvy = b.vx - svx, b.vy - svy
        vn = rvx * nx + rvy * ny
        if vn < 0:
            if vn > -60:                 # 転がっているだけのときは、こすれて止まらないように
                fric = 0.0
            tx, ty = rvx - vn * nx, rvy - vn * ny
            rvx = tx * (1 - fric) - rest * vn * nx
            rvy = ty * (1 - fric) - rest * vn * ny
            b.vx, b.vy = rvx + svx, rvy + svy
            return -vn
        return 0.0

    def collide_seg(self, b, ax, ay, bx, by, rad, rest):
        t, qx, qy = self._closest(b.x, b.y, ax, ay, bx, by)
        nx, ny = b.x - qx, b.y - qy
        d = math.hypot(nx, ny)
        md = BALL_R + rad
        if 0 < d < md:
            nx, ny = nx / d, ny / d
            b.x, b.y = qx + nx * md, qy + ny * md
            return self._bounce(b, nx, ny, 0, 0, rest), nx, ny
        return 0.0, 0, 0

    def collide_flipper(self, b, f):
        ax, ay = f.point(0)
        bx, by = f.point(1)
        t, qx, qy = self._closest(b.x, b.y, ax, ay, bx, by)
        rad = f.r0 + (f.r1 - f.r0) * t
        nx, ny = b.x - qx, b.y - qy
        d = math.hypot(nx, ny)
        md = BALL_R + rad
        if 0 < d < md:
            nx, ny = nx / d, ny / d
            b.x, b.y = qx + nx * md, qy + ny * md
            svx, svy = f.vel(t)
            sp = math.hypot(b.vx - svx, b.vy - svy)
            imp = self._bounce(b, nx, ny, svx, svy,
                                rubber(0.7 if f.omega != 0 else 0.55, sp))
            if f.omega != 0 and imp > 300:
                self.events.append(("flip", min(1.0, imp / 3000)))

    def collide_circle(self, b, cx, cy, r, rest):
        dx, dy = b.x - cx, b.y - cy
        d = math.hypot(dx, dy)
        md = BALL_R + r
        if 0 < d < md:
            nx, ny = dx / d, dy / d
            b.x, b.y = cx + nx * md, cy + ny * md
            return self._bounce(b, nx, ny, 0, 0, rest), nx, ny
        return 0.0, 0, 0

    def apply_layout(self, L):
        self.bumpers = [[float(x), float(y), 30.0, 0.0] for (x, y) in L["bumpers"]]
        self.bell["x"], self.bell["y"] = float(L["bell"][0]), float(L["bell"][1])
        self.posts = [(float(x), float(y), 9.0) for (x, y) in L["posts"]]
        self.windmill["x"], self.windmill["y"] = map(float, L["windmill"])
        self.disc["x"], self.disc["y"] = map(float, L["disc"])
        mx, my = L["mtarget"]
        self.mtarget.update(x=float(mx), cx=float(mx), y=float(my))
        self.magnet["x"], self.magnet["y"] = map(float, L["magnet"])

    # ---- 壁の当たり判定を速くする（近くの壁だけ調べる） ----
    CELL = 64.0

    def wall_cell(self, b):
        g = getattr(self, "_wgrid", None)
        if g is None:
            g = {}
            for w in self.walls:
                ax, ay, bx, by, rad, rest = w
                m = rad + BALL_R + 3.0
                x0, x1 = int((min(ax, bx) - m) // self.CELL), int((max(ax, bx) + m) // self.CELL)
                y0, y1 = int((min(ay, by) - m) // self.CELL), int((max(ay, by) + m) // self.CELL)
                for cx in range(x0, x1 + 1):
                    for cy in range(y0, y1 + 1):
                        g.setdefault((cx, cy), []).append(w)
            self._wgrid = g
        return g.get((int(b.x // self.CELL), int(b.y // self.CELL)), ())

    # ---- 得点・仕掛け ----
    def add(self, pts):
        self.score += pts
        if self.score >= self.next_million:            # 100万点ごとのお祝い
            self.next_million += 1000000
            self.say(f"{self.score // 1000000} MILLION", 3.0)
            self.events.append(("million", 1.0))
            self.fx.append(("million", TW / 2, 500))

    def say(self, text, t=1.6):
        self.msg, self.msg_t = text, t

    def major(self, x, y):
        """大きな仕掛けを続けて決めるとコンボ"""
        if self.time - self.last_major < 3.0:
            self.combo += 1
        else:
            self.combo = 1
        self.last_major = self.time
        if self.combo >= 2:
            self.add(2500 * self.combo)
            self.say(f"COMBO x{self.combo}", 1.4)
            self.events.append((f"combo{min(self.combo, 5)}", 1.0))
            self.fx.append(("combo", x, y))

    def rain(self, n=30):
        """ボールの雨：台の上のあちこちから、たくさんのボールを降らせる"""
        placed = 0
        tries = 0
        while placed < n and tries < 3000:
            tries += 1
            x, y = rnd.uniform(40, 430), rnd.uniform(70, 470)
            if 285 < x < 445 and y < 270:              # ミニ台の下は見えないので避ける
                continue
            b = Ball(x, y, rnd.uniform(-150, 150), rnd.uniform(0, 200))
            ok = True
            for (ax, ay, bx, by, rad, rest) in self.wall_cell(b):
                t, qx, qy = self._closest(x, y, ax, ay, bx, by)
                if math.hypot(x - qx, y - qy) < BALL_R + rad + 2:
                    ok = False
                    break
            for (cx, cy, r) in [(bp[0], bp[1], bp[2]) for bp in self.bumpers] + \
                    [(px, py, pr) for (px, py, pr) in self.posts] + \
                    [(self.bell["x"], self.bell["y"], self.bell["r"]),
                     (self.vx_["x"], self.vx_["y"], 70.0)]:
                if math.hypot(x - cx, y - cy) < BALL_R + r + 4:
                    ok = False
            for o in self.balls:
                if math.hypot(x - o.x, y - o.y) < 2 * BALL_R + 2:
                    ok = False
            if ok:
                self.balls.append(b)
                placed += 1
        self.mb = True
        self.say("BALL RAIN", 3.0)
        self.events.append(("siren", 1.0))
        self.fx.append(("mb", TW / 2, 300))

    def start_multiball(self):
        self.mb = True
        self.say("MULTIBALL", 3.0)
        self.events.append(("siren", 1.0))
        self.fx.append(("mb", TW / 2, 500))
        for _ in range(2):
            if len(self.balls) < 8:
                self.launch()

    def nudge(self, b, push_x):
        """台を揺らしてボールを助ける。8秒に3回揺らすと危ないので2回まで"""
        self.nudges = [t for t in self.nudges if self.time - t < 8.0]
        if len(self.nudges) >= 2:
            return False
        self.nudges.append(self.time)
        b.vx += push_x
        b.vy -= rnd.uniform(120, 300)
        self.shake = 1.0
        self.events.append(("nudge", 1.0))
        if len(self.nudges) == 2:
            self.say("DANGER", 2.0)
            self.events.append(("danger", 1.0))
        return True

    @staticmethod
    def kick(b, nx, ny, speed):
        """バンパー・スリングは当たったボールを決まった強さで押し返す"""
        vn = b.vx * nx + b.vy * ny
        if vn < speed:
            b.vx += (speed - vn) * nx
            b.vy += (speed - vn) * ny

    def collide_gate(self, b):
        ax, ay, bx, by = self.gate
        side_ref = (bx - ax) * (200 - ay) - (by - ay) * (494 - ax)
        side_b = (bx - ax) * (b.y - ay) - (by - ay) * (b.x - ax)
        if side_ref * side_b > 0:          # ゲートの上側にいるボールだけ当たる
            self.collide_seg(b, ax, ay, bx, by, 2.0, 0.3)

    def check_lanes(self, b):
        rp = self.ramp
        if b.ramp_cool <= 0 and self.door["open"] > 0.6:
            ex, ey = rp.pts[0]
            tx, ty = rp.tangent(0)
            vd = b.vx * tx + b.vy * ty
            if math.hypot(b.x - ex, b.y - ey) < 20 and vd > 700:
                b.held = True
                b.track = rp
                b.ramp_s, b.ramp_v = 1.0, vd * 0.95
                self.events.append(("ramp_in", 1.0))
        sp = self.spinner
        if sp["x1"] < b.x < sp["x2"] and (b.py - sp["y"]) * (b.y - sp["y"]) <= 0 \
                and b.py != b.y:
            sp["omega"] += abs(b.vy) / 12.0 * (1 if b.vy < 0 else -1)
            self.add(10)
            self.events.append(("spin", min(1.0, abs(b.vy) / 2500)))
        for r in self.rollovers:
            if abs(b.x - r[0]) < 20 and (b.py - 180) * (b.y - 180) <= 0 and b.py != b.y:
                if not r[1]:
                    r[1] = True
                    self.add(1000)
                r[2] = 0.3
                self.events.append(("roll", 1.0))
        sq = self.scoop
        if sq["ball"] is None and sq["cool"] <= 0:
            if math.hypot(b.x - sq["x"], b.y - sq["y"]) < 9 and \
                    math.hypot(b.vx, b.vy) < 2600:
                b.x, b.y, b.vx, b.vy = sq["x"], sq["y"], 0.0, 0.0
                b.held = True
                sq["ball"], sq["t"] = b, 1.9
                self.major(b.x, b.y)
                sq["pulse"], sq["count"] = 0.15, 0
                self.add(3000)
                self.events.append(("hole", 1.0))
        sc = self.saucer
        if sc["ball"] is None and sc["cool"] <= 0:
            if math.hypot(b.x - sc["x"], b.y - sc["y"]) < 10 and \
                    math.hypot(b.vx, b.vy) < 1700:
                b.x, b.y, b.vx, b.vy = sc["x"], sc["y"], 0.0, 0.0
                b.held = True
                sc["ball"], sc["t"] = b, rnd.uniform(1.2, 2.0)
                self.fx.append(("saucer", b.x, b.y))
                self.add(2500)
                self.events.append(("hole", 1.0))

    # ---- レールの上のボール（ランプ・地下・エレベーター・ワイヤー） ----
    def put_on(self, b, tr, v=0.0):
        b.track, b.ramp_s, b.ramp_v = tr, 0.5, v
        b.held, b.level = True, 0
        b.trail = []
        b.x, b.y = tr.pos(0)

    def update_ramp(self, dt):
        for b in self.balls:
            if b.ramp_s is None:
                continue
            tr = b.track or self.ramp
            if tr is self.ramp:
                self.update_main_ramp(b, dt)
                continue
            if tr.speed > 0:                                # 一定の速さで運ぶ
                b.ramp_v = tr.speed
            else:                                          # 坂を転がる
                tx, ty = tr.tangent(b.ramp_s)
                a = GRAVITY * ty - G_FULL * tr.slope(b.ramp_s) - 260.0
                b.ramp_v = max(150.0, b.ramp_v + a * dt)
            b.ramp_s += b.ramp_v * dt
            if b.ramp_s >= tr.length:
                self.track_end(b, tr)
            else:
                b.x, b.y = tr.pos(b.ramp_s)
            b.py = b.y

    def track_end(self, b, tr):
        b.ramp_s, b.track = None, None
        b.trail = []
        if tr.nxt == "elevator":
            self.put_on(b, self.elevator)
            self.events.append(("elevator", 1.0))
        elif tr.nxt == "vortex":                         # 渦巻きに入る
            V = self.vx_
            b.x, b.y = tr.pos(tr.length)
            th = math.atan2(b.y - V["y"], b.x - V["x"])
            b.vortex = [V["R"] - 6, th, max(1100.0, b.ramp_v * 1.2), 0.0]
            b.held, b.level = True, 0
            self.say("VORTEX", 2.0)
            self.events.append(("whirl", 1.0))
            self.fx.append(("vortex", V["x"], V["y"]))
        elif tr.nxt == "saucer":                         # 地下からキックアウト穴へ出てくる
            sc = self.saucer
            b.x, b.y = sc["x"], sc["y"]
            if sc["ball"] is None:
                b.vx = b.vy = 0.0
                b.held = True
                sc["ball"], sc["t"] = b, 0.8
                sc["no_elev"] = True
            else:
                b.vx, b.vy, b.held = rnd.uniform(-300, 300), -900.0, False
            self.events.append(("hole", 1.0))
        elif tr.nxt == "mini":                           # ミニ台に入る
            b.x, b.y = tr.pos(tr.length)
            b.vx, b.vy = -450.0, 60.0
            b.level, b.held = 1, False
            b.mini_t = 0.0
            b.mini_limit = rnd.uniform(12, 25)       # この時間がたつとフリッパーが休む
            self.say("MINI PLAYFIELD", 1.8)
            self.events.append(("minibump", 1.0))
            self.fx.append(("mini", b.x, b.y))
        else:                                            # 下の台へ戻る
            b.x, b.y = tr.pos(tr.length)
            tx, ty = tr.tangent(tr.length)
            b.vx, b.vy = tx * b.ramp_v, ty * b.ramp_v
            b.level, b.held, b.ramp_cool = 0, False, 0.8
            self.events.append(("post", 0.6))

    def update_main_ramp(self, b, dt):
        rp = self.ramp
        if True:
            tx, ty = rp.tangent(b.ramp_s)
            a = GRAVITY * ty - G_FULL * rp.slope(b.ramp_s)
            a -= 180.0 if b.ramp_v > 0 else -180.0          # ころがり抵抗
            b.ramp_v += a * dt
            b.ramp_s += b.ramp_v * dt
            if self.vortex_lit and not self.mb and b.ramp_v > 0 and b.ramp_s >= rp.s_peak:
                self.vortex_lit = False                    # 分かれ道：渦巻きへ
                self.put_on(b, self.vfeed, b.ramp_v)
                self.events.append(("rail", 1.0))
                return
            if b.ramp_s <= 0:                              # 上りきれずに戻ってきた
                b.x, b.y = rp.pos(0)
                tx, ty = rp.tangent(0)
                b.vx, b.vy = tx * b.ramp_v, ty * b.ramp_v
                b.ramp_s, b.held, b.ramp_cool = None, False, 0.8
                b.track = None
                self.events.append(("post", 0.5))
            elif b.ramp_s >= rp.length:                    # 出口から台へ
                b.x, b.y = rp.pos(rp.length)
                tx, ty = rp.tangent(rp.length)
                b.vx, b.vy = tx * b.ramp_v, ty * b.ramp_v
                b.ramp_s, b.held, b.ramp_cool = None, False, 0.8
                b.track = None
                self.ramp_count += 1
                self.fx.append(("ramp", b.x, b.y))
                if self.mb:
                    self.add(50000)
                    self.say("JACKPOT", 2.5)
                    self.events.append(("jackpot", 1.0))
                    self.fx.append(("jackpot", TW / 2, 400))
                elif self.ramp_count % 3 == 0:
                    self.add(7500)
                    self.start_multiball()
                else:
                    self.add(7500)
                    self.say(f"RAMP {self.ramp_count % 3}/3")
                    self.events.append(("ramp", 1.0))
                self.major(b.x, b.y)
            else:
                b.x, b.y = rp.pos(b.ramp_s)
            b.py = b.y

    # ---- 渦巻き ----
    def update_vortex(self, dt):
        V = self.vx_
        V["spin"] += dt * 5.0
        for b in self.balls:
            if b.vortex is None:
                continue
            r, th, vt, vr = b.vortex
            vr += (vt * vt / r - 1500.0) * dt            # 回る勢いと すり鉢の傾き
            vr *= 1 - 3.0 * dt
            r += vr * dt
            if r > V["R"] - 4:
                r, vr = V["R"] - 4, -abs(vr) * 0.3
            vt -= (0.35 * vt + 70.0) * dt                # だんだん遅くなる
            vt = max(vt, 120.0)
            th += vt / max(r, 6.0) * dt
            b.vortex = [r, th, vt, vr]
            b.x, b.y = V["x"] + r * math.cos(th), V["y"] + r * math.sin(th)
            b.py = b.y
            if r < 9:                                     # 中心の穴へ落ちる
                b.vortex = None
                self.put_on(b, self.vdrop)
                self.add(15000)
                self.major(V["x"], V["y"])
                self.events.append(("subway", 1.0))
                self.fx.append(("vdrop", V["x"], V["y"]))
        if not self.vortex_lit and not any(b.vortex or b.track is self.vfeed
                                           for b in self.balls):
            if rnd.random() < dt / 25.0:              # しばらくするとまた点く
                self.vortex_lit = True

    # ---- ミニ台 ----
    def mini_step(self, dt):
        cup = self.mini_cup
        cup["cool"] = max(0.0, cup["cool"] - dt)
        for bp in self.mini_bumpers:
            bp[3] = max(0.0, bp[3] - dt)
        if cup["release"] > 0:
            cup["release"] -= dt
            if cup["release"] <= 0:                     # ロックしたボールを全部放す
                for lb in self.balls:
                    if lb.locked:
                        lb.locked, lb.held = False, False
                        lb.mini_t, lb.mini_limit = 0.0, rnd.uniform(6, 12)
                        lb.vx = rnd.uniform(-400, 400)
                        lb.vy = rnd.uniform(300, 700)
                self.locks = 0
                cup["cool"] = 8.0
                self.events.append(("throw", 1.0))
        for b in self.balls:
            if b.level != 1 or b.held:
                continue
            b.mini_t += dt
            b.py = b.y
            b.vy += GRAVITY * dt
            damp = 1 - ROLL_DAMP * dt
            b.vx *= damp
            b.vy *= damp
            b.x += b.vx * dt
            b.y += b.vy * dt
            for (ax, ay, bx, by, rad, rest) in self.mini_walls:
                self.collide_seg(b, ax, ay, bx, by, rad, rest)
            for bp in self.mini_bumpers:
                imp, nx, ny = self.collide_circle(b, bp[0], bp[1], bp[2], 0.6)
                if imp > 40:
                    a = math.atan2(ny, nx) + rnd.uniform(-0.45, 0.45)   # 少しばらつく
                    self.kick(b, math.cos(a), math.sin(a), 950)
                    bp[3] = 0.15
                    self.add(300)
                    self.events.append(("minibump", 1.0))
                    self.fx.append(("minibump", bp[0], bp[1]))
            for f in self.flippers:
                if f.level == 1:
                    self.collide_flipper(b, f)
            sp = math.hypot(b.vx, b.vy)
            if sp > 3500:
                b.vx *= 3500 / sp
                b.vy *= 3500 / sp
            # ロック穴（まわりが少しへこんでいて、ボールが寄っていく）
            dcx, dcy = cup["x"] - b.x, cup["y"] - b.y
            dc = math.hypot(dcx, dcy)
            lock_on = cup["cool"] <= 0 and cup["release"] <= 0 and not self.mb
            if 0 < dc < 26 and lock_on:
                b.vx += dcx / dc * 2500 * dt
                b.vy += dcy / dc * 2500 * dt
            if lock_on and math.hypot(b.x - cup["x"], b.y - cup["y"]) < 10 and sp < 1600:
                b.held, b.locked = True, True
                b.x, b.y = cup["x"] + (-28 if self.locks else 0), cup["y"]
                b.vx = b.vy = 0.0
                self.locks += 1
                cup["cool"] = 0.6
                if self.locks >= 2:
                    cup["release"] = 1.2
                    self.mb = True
                    self.add(25000)
                    self.say("MINI MULTIBALL", 3.0)
                    self.events.append(("siren", 1.0))
                    self.fx.append(("mb", 365, 170))
                else:
                    self.add(10000)
                    self.say("BALL LOCKED", 2.0)
                    self.events.append(("lock", 1.0))
                    self.fx.append(("lock", b.x, b.y))
                continue
            # 止まってしまったら少し揺らす
            b.still = b.still + dt if sp < 25 else 0.0
            if b.still > 2.5:
                b.vx += rnd.uniform(-500, 500)
                b.vy -= rnd.uniform(300, 600)
                b.still = 0.0
            # ミニ台から落ちたら らせんレールへ
            if b.y > 262:
                self.put_on(b, self.corkscrew, max(300.0, b.vy))
                self.events.append(("rail", 1.0))

    # ---- 動くおもちゃ ----
    def update_toys(self, dt):
        wm = self.windmill
        wm["angle"] += wm["w"] * dt
        dr = self.door
        dr["timer"] -= dt
        if dr["timer"] <= 0:
            dr["want"] = 1.0 - dr["want"]
            dr["timer"] = rnd.uniform(5, 11) if dr["want"] > 0.5 else rnd.uniform(3, 6)
            self.events.append(("door", 1.0))
        dr["open"] += max(-2.5 * dt, min(2.5 * dt, dr["want"] - dr["open"]))
        mt = self.mtarget
        mt["t"] += dt
        mt["x"] = mt["cx"] + 36.0 * math.sin(mt["t"] * 1.3)
        mt["lit"] = max(0.0, mt["lit"] - dt)

    def collide_toys(self, b):
        wm = self.windmill
        cx, cy = wm["x"], wm["y"]
        near_wm = abs(b.x - cx) < wm["len"] + 20 and abs(b.y - cy) < wm["len"] + 20
        if near_wm:
            self.collide_circle(b, cx, cy, 6.0, 0.5)
        for i in (range(3) if near_wm else ()):                              # 風車の羽根（回っている面で打つ）
            a = wm["angle"] + i * 2 * math.pi / 3
            ex, ey = cx + math.cos(a) * wm["len"], cy + math.sin(a) * wm["len"]
            t, qx, qy = self._closest(b.x, b.y, cx, cy, ex, ey)
            nx, ny = b.x - qx, b.y - qy
            d = math.hypot(nx, ny)
            md = BALL_R + 4.0
            if 0 < d < md:
                nx, ny = nx / d, ny / d
                b.x, b.y = qx + nx * md, qy + ny * md
                rx, ry = qx - cx, qy - cy
                imp = self._bounce(b, nx, ny, -wm["w"] * ry, wm["w"] * rx, 0.6)
                if imp > 200:
                    self.add(100)
                    self.events.append(("windmill", min(1.0, imp / 2000)))
        dr = self.door
        if dr["open"] < 0.6 and 520 < b.y < 580 and 130 < b.x < 226:  # 扉が閉まっているとランプに入れない
            self.collide_seg(b, 160, 550, 196, 550, 3.0, 0.4)
        mt = self.mtarget
        if abs(b.y - mt["y"]) > 24:
            return
        vx_t = 36.0 * 1.3 * math.cos(mt["t"] * 1.3)
        t, qx, qy = self._closest(b.x, b.y, mt["x"] - 16, mt["y"], mt["x"] + 16, mt["y"])
        nx, ny = b.x - qx, b.y - qy
        d = math.hypot(nx, ny)
        md = BALL_R + 4.0
        if 0 < d < md:
            nx, ny = nx / d, ny / d
            b.x, b.y = qx + nx * md, qy + ny * md
            imp = self._bounce(b, nx, ny, vx_t, 0.0, 0.5)
            if imp > 150 and mt["lit"] <= 0:
                mt["lit"] = 0.4
                self.add(1500)
                self.events.append(("target", 1.0))
                self.fx.append(("target", qx, qy))

    # ---- マグネット ----
    def update_magnet(self, dt):
        mg = self.magnet
        mg["next"] -= dt
        if mg["on"] <= 0 and mg["ball"] is None and mg["next"] <= 0:
            mg["on"] = 5.0
            mg["next"] = rnd.uniform(20, 35)
            self.say("MAGNET")
            self.fx.append(("magnet", mg["x"], mg["y"]))
            self.events.append(("magnet", 1.0))
        mg["on"] = max(0.0, mg["on"] - dt)
        if mg["ball"] is not None:
            mg["hold"] -= dt
            if mg["hold"] <= 0:                            # 投げる
                b = mg["ball"]
                a = math.radians(rnd.uniform(-165, -15))
                v = rnd.uniform(2200, 3200)
                b.vx, b.vy = math.cos(a) * v, math.sin(a) * v
                b.x += math.cos(a) * 3
                b.y += math.sin(a) * 3
                b.held = False
                mg["ball"], mg["on"] = None, 0.0
                self.events.append(("throw", 1.0))
                self.fx.append(("throw", b.x, b.y))

    # ---- 自動フリッパー（キャッチして狙う、ときどき迷う） ----
    def autopilot(self, dt):
        for f in self.flippers:
            ax, ay = f.point(0)
            bx, by = f.point(1)
            near = None
            k = f.length / 76.0                    # ミニ台のフリッパーは小さい
            for b in self.balls:
                if b.level != f.level or b.held:
                    continue
                if b.level == 1 and b.mini_t > getattr(b, "mini_limit", 20.0):
                    continue                           # ミニ台はそろそろ終わり
                if f.level == 0 and b.x > LANE_X:
                    continue
                t, qx, qy = self._closest(b.x, b.y, ax, ay, bx, by)
                d = math.hypot(b.x - qx, b.y - qy)
                if d < 75 * k and b.y < qy + 15 * k:
                    near = (b, t, d)
            if not hasattr(f, "mode"):
                f.mode, f.target_t, f.timer = "idle", 0.6, 0.0
            f.timer -= dt

            if f.mode == "cradle":
                # ボールを止めて持つ → しばらくして離す
                f.pressed = True
                if f.timer <= 0:
                    f.mode, f.pressed = "idle", False
                    f.target_t = rnd.uniform(0.35, 0.95)
                    f.decided = True      # 離したボールはそのまま打つ
                continue

            if not near:
                f.decided = False
            if f.mode == "idle" and near:
                b, t, d = near
                sp = math.hypot(b.vx, b.vy)
                # ボールが来たときに一度だけ「止めて持つか」を決める
                if not getattr(f, "decided", False) and b.vy > -50:
                    f.decided = True
                    if sp < 900 and rnd.random() < 0.3:
                        f.mode, f.timer = "cradle", rnd.uniform(0.8, 2.5)
                        continue
                if b.still > 1.2 and f.angle >= f.rest - 0.01:   # 止まったボールは打つ
                    f.mode, f.timer = "flip", 0.25
                    b.still = 0.0
                    self.events.append(("solenoid", 0.6))
                elif b.vy > -100:
                    # 速いボールは早めに、遅いボールは狙った位置まで待つ
                    lead = min(45.0, sp * 0.02) * k
                    if d < BALL_R + 22 * k + lead and t >= f.target_t - lead / f.length:
                        if rnd.random() < (0.06 if f.level == 0 else 0.22):  # 見送る
                            f.mode, f.timer = "miss", 0.35
                        else:
                            f.mode = "flip"
                            f.timer = rnd.uniform(0.13, 0.3)
                            self.events.append(("solenoid", 0.6))
            if f.mode == "flip":
                f.pressed = True
                if f.timer <= 0:
                    f.mode, f.pressed = "idle", False
                    f.target_t = rnd.uniform(0.35, 0.95)
            elif f.mode == "miss":
                f.pressed = False
                if f.timer <= 0:
                    f.mode = "idle"
            else:
                f.pressed = False

    # ---- 1刻み進める ----
    def step(self, dt):
        self.autopilot(dt)
        for f in self.flippers:
            f.update(dt)
        for k in self.kickers:
            k[4] = max(0.0, k[4] - dt)
        for bp in self.bumpers:
            bp[3] = max(0.0, bp[3] - dt)
        if all(d[3] for d in self.drops):
            self.drop_reset += dt
            if self.drop_reset > 1.0:
                for d in self.drops:
                    d[3] = False
                self.drop_reset = 0.0
                self.add(5000)
                self.elev_lit = True
                self.events.append(("reset", 1.0))
        sp_ = self.spinner
        sp_["omega"] *= math.exp(-1.6 * dt)
        sp_["angle"] += sp_["omega"] * dt
        self.super_time = max(0.0, self.super_time - dt)
        for r in self.rollovers:
            r[2] = max(0.0, r[2] - dt)
        if all(r[1] for r in self.rollovers):
            self.roll_reset += dt
            if self.roll_reset > 0.6:
                for r in self.rollovers:
                    r[1] = False
                self.roll_reset = 0.0
                self.super_time = 12.0
                self.add(10000)
                self.events.append(("reset", 1.0))
        self.time += dt
        self.steps += 1
        if len(self.fx) > 120:
            del self.fx[:60]
        self.shake *= math.exp(-9 * dt)
        self.msg_t = max(0.0, self.msg_t - dt)
        self.update_ramp(dt)
        self.update_vortex(dt)
        self.update_magnet(dt)
        dk = self.disc
        dk["angle"] += dk["w"] * dt
        dk["flip"] -= dt
        if dk["flip"] <= 0:                    # ときどき回る向きが変わる
            dk["w"] = -dk["w"]
            dk["flip"] = rnd.uniform(10, 20)
        bl_ = self.bell
        bl_["swing"] *= math.exp(-2.5 * dt)
        bl_["ring"] = max(0.0, bl_["ring"] - dt)
        sq = self.scoop
        sq["cool"] = max(0.0, sq["cool"] - dt)
        if sq["ball"] is not None:
            sq["t"] -= dt
            sq["pulse"] -= dt
            if sq["pulse"] <= 0 and sq["count"] < 3:
                sq["count"] += 1
                sq["pulse"] = 0.6
                self.events.append(("doiin", 1.0))
            if sq["t"] <= 0:
                b = sq["ball"]
                a = math.radians(rnd.uniform(185, 230))   # 左〜左上へ
                v = rnd.uniform(4200, 5000)               # 高速で打ち出す
                b.x += math.cos(a) * 4
                b.y += math.sin(a) * 4
                b.vx, b.vy = math.cos(a) * v, math.sin(a) * v
                b.held = False
                sq["ball"], sq["cool"] = None, 0.8
                self.add(5000)
                self.events.append(("shoot", 1.0))
                self.fx.append(("shoot", b.x, b.y))
        sc = self.saucer
        sc["cool"] = max(0.0, sc["cool"] - dt)
        if sc["ball"] is not None:
            sc["t"] -= dt
            if sc["t"] <= 0:
                b = sc["ball"]
                sc["ball"], sc["cool"] = None, 0.6
                if self.elev_lit and not sc.pop("no_elev", False):   # 地下へ落ちてエレベーターへ
                    self.elev_lit = False
                    self.put_on(b, self.subway)
                    self.say("ELEVATOR", 1.8)
                    self.events.append(("subway", 1.0))
                else:
                    sc.pop("no_elev", None)
                    a = math.radians(rnd.uniform(-150, -118))
                    v = rnd.uniform(2100, 2700)
                    b.vx, b.vy = math.cos(a) * v, math.sin(a) * v
                    b.held = False
                    self.events.append(("kick", 1.0))
                    self.elev_lit = rnd.random() < 0.6

        self.update_toys(dt)
        self.mini_step(dt)
        for b in self.balls:
            if b.held or b.level != 0:
                continue
            b.py = b.y
            b.vy += GRAVITY * dt
            damp = 1 - ROLL_DAMP * dt
            b.vx *= damp
            b.vy *= damp
            b.x += b.vx * dt
            b.y += b.vy * dt
            b.ramp_cool = max(0.0, b.ramp_cool - dt)
            dk = self.disc
            rx, ry = b.x - dk["x"], b.y - dk["y"]
            if rx * rx + ry * ry < dk["r"] ** 2:     # 回転ディスクの上は引きずられる
                mu = 4.5
                b.vx += mu * (-dk["w"] * ry - b.vx) * dt
                b.vy += mu * (dk["w"] * rx - b.vy) * dt
            mg = self.magnet
            if mg["on"] > 0 and mg["ball"] is None:
                mx, my = mg["x"] - b.x, mg["y"] - b.y
                d2 = mx * mx + my * my
                if d2 < 130 * 130:
                    d = math.sqrt(d2) or 1.0
                    f = min(9000.0, 6.0e6 / (d2 + 900))
                    b.vx += mx / d * f * dt
                    b.vy += my / d * f * dt
                    if d < 35:                          # 真上では吸いついて止まる
                        k = math.exp(-10 * dt)
                        b.vx *= k
                        b.vy *= k
                    if d < 9 and math.hypot(b.vx, b.vy) < 1300:
                        b.x, b.y, b.vx, b.vy = mg["x"], mg["y"], 0.0, 0.0
                        b.held = True
                        mg["ball"], mg["hold"] = b, rnd.uniform(0.8, 1.6)
                        self.add(2000)
                        self.events.append(("grab", 1.0))
                        continue

            for (ax, ay, bx, by, rad, rest) in self.wall_cell(b):
                self.collide_seg(b, ax, ay, bx, by, rad, rest)
            self.collide_gate(b)
            self.check_lanes(b)
            sp = math.hypot(b.vx, b.vy)
            bx_, by_ = b.x, b.y
            for k in (self.kickers if 660 < by_ < 870 else ()):
                imp, nx, ny = self.collide_seg(b, k[0], k[1], k[2], k[3], 5.0,
                                               rubber(0.75, sp))
                if imp > 120:
                    self.kick(b, nx, ny, 1500)
                    k[4] = 0.12
                    self.fx.append(("sling", (k[0] + k[2]) / 2, (k[1] + k[3]) / 2))
                    self.hits += 1
                    self.add(10)
                    self.events.append(("sling", 1.0))
            for bp in self.bumpers:
                lim = bp[2] + BALL_R
                if abs(bx_ - bp[0]) > lim or abs(by_ - bp[1]) > lim:
                    continue
                imp, nx, ny = self.collide_circle(b, bp[0], bp[1], bp[2], 0.6)
                if imp > 40:
                    self.kick(b, nx, ny, 1900)
                    bp[3] = 0.15
                    self.fx.append(("bumper", bp[0], bp[1]))
                    self.hits += 1
                    self.add(200 if self.super_time > 0 else 100)
                    self.events.append(("bumper", 1.0))
            bl_ = self.bell
            imp = 0.0
            if abs(bx_ - bl_["x"]) < 32 and abs(by_ - bl_["y"]) < 32:
                imp, nx, ny = self.collide_circle(b, bl_["x"], bl_["y"], bl_["r"], 0.5)
            if imp > 150:
                bl_["swing"] += max(-0.6, min(0.6, -nx * imp / 3000))
                bl_["ring"] = 1.2
                self.fx.append(("bell", bl_["x"], bl_["y"]))
                self.hits += 1
                self.add(1000)
                self.events.append(("bell", min(1.0, 0.4 + imp / 2500)))
            for (px, py, pr) in self.posts:
                if abs(bx_ - px) > pr + BALL_R or abs(by_ - py) > pr + BALL_R:
                    continue
                imp, _, _ = self.collide_circle(b, px, py, pr, rubber(0.85, sp))
                if imp > 400:
                    self.events.append(("post", min(1.0, imp / 2500)))
                    self.fx.append(("post", px, py))
            for dt_ in (self.drops if bx_ > 425 else ()):
                if not dt_[3]:
                    imp, _, _ = self.collide_seg(b, dt_[0], dt_[1], dt_[0], dt_[2],
                                                 4.0, 0.4)
                    if imp > 150:
                        dt_[3] = True
                        self.hits += 1
                        self.add(500)
                        self.events.append(("drop", 1.0))
            for f in self.flippers:
                if f.level == 0 and abs(by_ - f.py) < f.length + 30 \
                        and abs(bx_ - f.px) < f.length + 30:
                    self.collide_flipper(b, f)
            self.collide_toys(b)

            s = math.hypot(b.vx, b.vy)
            if s > MAX_SPEED:
                b.vx *= MAX_SPEED / s
                b.vy *= MAX_SPEED / s

        # ボールどうし
        bl = self.balls
        for i in range(len(bl)):
            for j in range(i + 1, len(bl)):
                a, c = bl[i], bl[j]
                if a.held or c.held or a.level != c.level:
                    continue
                dx, dy = c.x - a.x, c.y - a.y
                if dx > 27 or dx < -27 or dy > 27 or dy < -27:
                    continue
                d = math.hypot(dx, dy)
                if 0 < d < 2 * BALL_R:
                    nx, ny = dx / d, dy / d
                    ov = (2 * BALL_R - d) / 2
                    a.x -= nx * ov; a.y -= ny * ov
                    c.x += nx * ov; c.y += ny * ov
                    rv = (c.vx - a.vx) * nx + (c.vy - a.vy) * ny
                    if rv < 0:
                        j_ = -(1 + 0.9) * rv / 2
                        a.vx -= j_ * nx; a.vy -= j_ * ny
                        c.vx += j_ * nx; c.vy += j_ * ny

        # 打ち出しレーンで止まったら打ち直し、どこかで止まったら台を揺らす
        for b in self.balls:
            if b.held or b.level != 0:
                continue
            sp = math.hypot(b.vx, b.vy)
            b.still = b.still + dt if sp < 25 else 0.0
            if b.still > 0.6 and b.x > LANE_X and b.y > 950:
                b.vx, b.vy = 0.0, -rnd.uniform(2300, 2900)
                b.still = 0.0
            elif b.still > 3.0 and not (b.y > 870 and 100 < b.x < 380):
                if not self.nudge(b, rnd.uniform(-600, 600)):
                    b.vx += rnd.uniform(-600, 600)
                    b.vy -= rnd.uniform(300, 900)
                b.still = 0.0
            # 真ん中に落ちそうなボールは、ときどき台を揺らして助ける
            if 960 < b.y < 1010 and 200 < b.x < 275 and b.vy > 300:
                if not b.nudge_checked:
                    b.nudge_checked = True
                    if rnd.random() < 0.6:
                        self.nudge(b, -380 if b.x < 237 else 380)
            elif b.y < 900:
                b.nudge_checked = False

        if self.mb and len(self.balls) <= 1:
            self.mb = False
            self.events.append(("mb_end", 1.0))
        # 落ちたボールを片づけて、なくなったら打ち出す
        n = len(self.balls)
        self.balls = [b for b in self.balls
                      if -50 < b.x < TW + 50 and b.y < TH + 40]
        if len(self.balls) < n:
            self.events.append(("drain", 1.0))
        if n and not any(not b.locked for b in self.balls):
            self.launch()                     # 動けるボールがなくなったら次のボール


# ======================================================================
#  歴史の台（1931年ごろのバガテル、1960年代の電気機械式）
#  当たり判定やフリッパーの動かし方は、今の台（Table）のものをそのまま使う
# ======================================================================
ERA_NAMES = ["今の台", "1931年 バガテル（釘の台）", "1960年代 電気機械式（EM）",
             "1980年代 電子式（ソリッドステート）"]


class EraTable(Table):
    def __init__(self, era):
        self.era = era
        self.balls, self.events, self.fx = [], [], []
        self.walls, self.kickers, self.flippers = [], [], []
        self.circles = []         # [x, y, r, 反発, 種類, 光る時間, 番号]
        self.pockets = []         # 穴 [x, y, 点数, 入っているボール]
        self.targets = []         # 立っている的 [ax, ay, bx, by, 光る時間, 点いている]
        self.lanes = []           # 上のレーン [x, 点いている, 光る時間]
        self.score, self.hits, self.time, self.steps = 0, 0, 0.0, 0
        self.msg, self.msg_t = "", 0.0
        self.mb, self.super_time, self.shake = False, 0.0, 0.0
        self.layout = 0
        self.next_million = 10 ** 12
        self.nudges = []
        self.gate = (TW, 262.0, LANE_X, 300.0)
        self.launched, self.wait, self.round_over = 0, 0.8, 0.0
        self.rounds = 1
        # EM のためのもの
        self.pulses = []          # これから鳴らす得点のパルス（10/100/1000）
        self.pulse_t = 0.0
        self.ball_no, self.game_over, self.credits = 1, 0.0, 0
        self.match, self.match_t = None, 0.0
        self.replay_marks = [50000, 70000, 90000]
        self.lamps = {}           # ランプの名前 → 明るさ（電球はゆっくり点いて消える）
        self.saucer = None
        # 電子式のためのもの
        self.dbanks = []          # ドロップターゲットの列
        self.spinners = []
        self.bonus, self.mult = 0, 1
        self.counting, self.count_t = False, 0.0
        self.lock_lit, self.locks = False, 0
        self.spin_lit = False
        self.hiscore = 250000
        if era == 1:
            self.build_bagatelle()
        elif era == 2:
            self.build_em()
        else:
            self.build_ss()

    # ---- 共通の壁 ----
    def base_walls(self, bottom=True):
        w = self.walls
        cx, cy, r = TW / 2, TW / 2, TW / 2
        n = 32
        pts = [(cx + r * math.cos(math.pi + math.pi * i / n),
                cy + r * math.sin(math.pi + math.pi * i / n)) for i in range(n + 1)]
        for (ax, ay), (bx, by) in zip(pts, pts[1:]):
            w.append((ax, ay, bx, by, 3.0, 0.35))
        w.append((0, cy, 0, TH, 3.0, 0.35))
        w.append((TW, cy, TW, TH, 3.0, 0.35))
        w.append((LANE_X, 300, LANE_X, TH, 3.0, 0.35))
        w.append((LANE_X, 1045, TW, 1045, 3.0, 0.2))

    # ---- 1931年 バガテル ----
    def build_bagatelle(self):
        self.base_walls()
        w = self.walls
        w.append((0, 960, 205, 1035, 3.0, 0.3))          # 下のじょうご
        w.append((LANE_X, 960, 269, 1035, 3.0, 0.3))
        cups = [((110, 420), 100), ((237, 360), 500), ((364, 420), 100),
                ((170, 590), 200), ((304, 590), 200), ((237, 760), 1000),
                ((105, 800), 50), ((369, 800), 50)]
        for (cx, cy), val in cups:
            self.pockets.append([float(cx), float(cy), val, []])
            for k in range(10):                          # 上が開いた馬てい形の釘
                a = math.radians(-10 + k * 22.2)
                self.circles.append([cx + 24 * math.cos(a), cy + 24 * math.sin(a), 2.5,
                                     0.35, "pin", 0.0, 0])
            for side in (-1, 1):                         # 穴へ導くハの字の釘
                for k in range(4):
                    f = k / 3
                    self.circles.append([cx + side * (26 + 26 * f), cy - 18 - 46 * f, 2.5,
                                         0.35, "pin", 0.0, 0])
        y, j = 300.0, 0
        while y < 950:
            x = 40.0 + (18.0 if j % 2 else 0.0)
            while x < 440:
                ok = all(math.hypot(x - c[0][0], y - c[0][1]) > 46 and
                         not (abs(x - c[0][0]) < 60 and c[0][1] - 80 < y < c[0][1])
                         for c in cups)
                ok = ok and not (y > 930 and abs(x - 237) > 150)
                if ok:
                    self.circles.append([x, y, 2.5, 0.45, "pin", 0.0, 0])
                x += 36.0
            y += 32.0
            j += 1
        for k in range(9):                                # 上の飾りの釘
            a = math.radians(205 + k * 16.25)
            self.circles.append([237 + 150 * math.cos(a), 257 + 150 * math.sin(a), 2.5,
                                 0.45, "pin", 0.0, 0])

    # ---- 1960年代 EM ----
    def build_em(self):
        self.base_walls()
        w = self.walls
        w.append((0, 800, 145, 944, 4.0, 0.4))
        w.append((LANE_X, 800, LANE_X - 145, 944, 4.0, 0.4))
        for (ax, ay, bx, by) in [(70, 700, 70, 800), (70, 800, 125, 835),
                                 (LANE_X - 70, 700, LANE_X - 70, 800),
                                 (LANE_X - 70, 800, LANE_X - 125, 835)]:
            w.append((ax, ay, bx, by, 5.0, 0.5))
        self.kickers = [[70, 700, 125, 835, 0.0], [LANE_X - 70, 700, LANE_X - 125, 835, 0.0]]
        for x in (178.0, 237.0, 296.0):                   # 上のレーンの仕切り
            w.append((x, 150, x, 210, 4.0, 0.5))
        self.lanes = [[207.5, False, 0.0], [266.5, False, 0.0]]
        for i, (x, y) in enumerate([(170, 330), (304, 330), (237, 440)]):
            self.circles.append([float(x), float(y), 28.0, 0.6, "pop", 0.0, i])
        for (x, y) in [(105, 560), (369, 560), (90, 430), (384, 430)]:
            self.circles.append([float(x), float(y), 9.0, 0.8, "post", 0.0, 0])
        for y in (510.0, 552.0, 594.0):                   # 立っている的（左右に3つずつ）
            self.targets.append([22.0, y, 22.0, y + 28, 0.0, False])
            self.targets.append([LANE_X - 22.0, y, LANE_X - 22.0, y + 28, 0.0, False])
        self.saucer = {"x": 237.0, "y": 610.0, "ball": None, "t": 0.0, "cool": 0.0}
        self.flippers = [Flipper(150.0, 958.0, 1), Flipper(324.0, 958.0, -1)]

    # ---- 円の当たり判定を速くする ----
    def circle_cell(self, b):
        g = getattr(self, "_cgrid", None)
        if g is None:
            g = {}
            for c in self.circles:
                m = c[2] + BALL_R + 3.0
                for cx in range(int((c[0] - m) // self.CELL), int((c[0] + m) // self.CELL) + 1):
                    for cy in range(int((c[1] - m) // self.CELL), int((c[1] + m) // self.CELL) + 1):
                        g.setdefault((cx, cy), []).append(c)
            self._cgrid = g
        return g.get((int(b.x // self.CELL), int(b.y // self.CELL)), ())

    # ---- EM の得点：モーターが回って、チャイムを1つずつ鳴らす ----
    def add(self, pts):
        if self.era != 2:
            self.score += pts
            return
        for unit in (1000, 100, 10):
            while pts >= unit:
                self.pulses.append(unit)
                pts -= unit

    def lamp(self, name, on):
        self.lamps[name] = (self.lamps.get(name, (0.0, False))[0], on)

    def launch(self):
        if self.era == 2 and (self.game_over > 0 or self.balls):
            return
        if self.era == 3 and (self.game_over > 0 or self.counting or
                              any(not b.locked for b in self.balls)):
            return
        super().launch()

    def rain(self, n=30):
        for _ in range(n):
            x, y = rnd.uniform(40, 430), rnd.uniform(60, 280)
            if all(math.hypot(x - c[0], y - c[1]) > BALL_R + c[2] + 3 for c in self.circles) and \
                    all(math.hypot(x - o.x, y - o.y) > 2 * BALL_R + 2 for o in self.balls) and \
                    math.hypot(x - TW / 2, y - TW / 2) < TW / 2 - 20:
                self.balls.append(Ball(x, y, rnd.uniform(-100, 100), 0.0))
        self.say("BALL RAIN", 2.5)
        self.events.append(("knocker", 1.0))

    # ---- 1回分の計算 ----
    def step(self, dt):
        self.time += dt
        self.steps += 1
        if len(self.fx) > 120:
            del self.fx[:60]
        self.shake *= math.exp(-9 * dt)
        self.msg_t = max(0.0, self.msg_t - dt)
        for c in self.circles:
            c[5] = max(0.0, c[5] - dt)
        for t in self.targets:
            t[4] = max(0.0, t[4] - dt)
        for ln in self.lanes:
            ln[2] = max(0.0, ln[2] - dt)
        for k in self.kickers:
            k[4] = max(0.0, k[4] - dt)
        up, down = (18, 9) if self.era != 3 else (60, 40)     # 電球はゆっくり、80年代は速い
        for name, (v, on) in list(self.lamps.items()):
            v += (1.0 - v) * min(1.0, dt * up) if on else -v * min(1.0, dt * down)
            self.lamps[name] = (v, on)
        if self.flippers:
            self.autopilot(dt)
            for f in self.flippers:
                f.update(dt)
        if self.era == 1:
            self.bagatelle_rules(dt)
        elif self.era == 2:
            self.em_rules(dt)
        else:
            self.ss_rules(dt)
        for b in self.balls:
            if b.held:
                continue
            b.py = b.y
            b.vy += GRAVITY * dt
            damp = 1 - ROLL_DAMP * dt
            b.vx *= damp
            b.vy *= damp
            b.x += b.vx * dt
            b.y += b.vy * dt
            for (ax, ay, bx, by, rad, rest) in self.wall_cell(b):
                self.collide_seg(b, ax, ay, bx, by, rad, rest)
            self.collide_gate(b)
            sp = math.hypot(b.vx, b.vy)
            for c in self.circle_cell(b):
                if abs(b.x - c[0]) > c[2] + BALL_R or abs(b.y - c[1]) > c[2] + BALL_R:
                    continue
                rest = rubber(c[3], sp) if c[4] == "post" else c[3]
                imp, nx, ny = self.collide_circle(b, c[0], c[1], c[2], rest)
                if imp <= 0:
                    continue
                if c[4] == "pop" and imp > 40:
                    self.kick(b, nx, ny, 1700)
                    c[5] = 0.15
                    self.hits += 1
                    if self.era == 3:
                        self.add(1000)
                        self.bonus_add()
                    else:
                        self.add(100 if self.lamps.get("pops", (0, False))[1] else 10)
                    self.events.append(("pop", 1.0))
                    self.fx.append(("bumper", c[0], c[1]))
                elif c[4] == "pin" and imp > 150:
                    c[5] = 0.12
                    self.events.append(("pin", min(1.0, imp / 1500)))
                elif c[4] == "post" and imp > 400:
                    self.events.append(("post", 0.6))
            for k in (self.kickers if 660 < b.y < 870 else ()):
                imp, nx, ny = self.collide_seg(b, k[0], k[1], k[2], k[3], 5.0, rubber(0.75, sp))
                if imp > 120:
                    self.kick(b, nx, ny, 1400)
                    k[4] = 0.12
                    self.add(10 if self.era == 2 else 110)
                    self.events.append(("sling", 1.0))
                    self.fx.append(("sling", (k[0] + k[2]) / 2, (k[1] + k[3]) / 2))
            for t in self.targets:
                if abs(b.x - t[0]) > 25 or not (t[1] - 20 < b.y < t[3] + 20):
                    continue
                imp, nx, ny = self.collide_seg(b, t[0], t[1], t[2], t[3], 4.0, 0.4)
                if imp > 150 and t[4] <= 0:
                    t[4] = 0.3
                    t[5] = True
                    self.add(500)
                    self.events.append(("relay", 1.0))
                    self.fx.append(("target", t[0], (t[1] + t[3]) / 2))
            for bank in self.dbanks:                       # ドロップターゲット
                for dt_ in bank["t"]:
                    if dt_[4]:
                        continue
                    if not (min(dt_[0], dt_[2]) - 20 < b.x < max(dt_[0], dt_[2]) + 20 and
                            min(dt_[1], dt_[3]) - 20 < b.y < max(dt_[1], dt_[3]) + 20):
                        continue
                    imp, nx, ny = self.collide_seg(b, dt_[0], dt_[1], dt_[2], dt_[3], 4.0, 0.4)
                    if imp > 150:
                        dt_[4] = True
                        self.add(500)
                        self.bonus_add()
                        self.events.append(("drop", 1.0))
                        self.fx.append(("target", (dt_[0] + dt_[2]) / 2, (dt_[1] + dt_[3]) / 2))
            for spn in self.spinners:                      # スピナー
                if spn["x1"] < b.x < spn["x2"] and (b.py - spn["y"]) * (b.y - spn["y"]) <= 0 \
                        and b.py != b.y:
                    spn["omega"] += abs(b.vy) / 12.0 * (1 if b.vy < 0 else -1)
            for f in self.flippers:
                if abs(b.y - f.py) < f.length + 30 and abs(b.x - f.px) < f.length + 30:
                    self.collide_flipper(b, f)
            for ln in self.lanes:
                if abs(b.x - ln[0]) < 20 and (b.py - 180) * (b.y - 180) <= 0 and b.py != b.y:
                    if not ln[1]:
                        ln[1] = True
                    ln[2] = 0.3
                    self.add(100)
                    self.events.append(("relay", 0.7))
            for pk in self.pockets:                        # バガテルの穴（まわりが少しへこんでいる）
                dpx, dpy = pk[0] - b.x, pk[1] - b.y
                dp = math.hypot(dpx, dpy)
                if 0 < dp < 24:
                    b.vx += dpx / dp * 1800 * dt
                    b.vy += dpy / dp * 1800 * dt
                    k_ = math.exp(-5 * dt)
                    b.vx *= k_
                    b.vy *= k_
                if dp < 11 and sp < 900:
                    b.x, b.y, b.vx, b.vy = pk[0], pk[1], 0.0, 0.0
                    b.held = True
                    pk[3].append(b)                        # 2つめが来たら重なって入る
                    self.add(pk[2])
                    self.hits += 1
                    self.events.append(("cup", 1.0))
                    self.fx.append(("post", pk[0], pk[1]))
            sc = self.saucer
            if sc and sc["ball"] is None and sc["cool"] <= 0 and \
                    math.hypot(b.x - sc["x"], b.y - sc["y"]) < 10 and sp < 1600:
                b.x, b.y, b.vx, b.vy = sc["x"], sc["y"], 0.0, 0.0
                b.held = True
                sc["ball"], sc["t"] = b, 1.6
                if self.era == 3:
                    self.ss_saucer(b)
                else:
                    self.add(1000)
                    self.events.append(("relay", 1.0))
            if sp > MAX_SPEED:
                b.vx *= MAX_SPEED / sp
                b.vy *= MAX_SPEED / sp
            b.still = b.still + dt if sp < 25 else 0.0
            if b.still > 2.0 and not (b.y > 870 and 100 < b.x < 380):
                b.vx += rnd.uniform(-400, 400)       # 釘の上で止まったら、台を軽くたたく
                b.vy -= rnd.uniform(200, 500)
                b.still = 0.0
                self.shake = 0.6
        bl = self.balls
        for i in range(len(bl)):
            for j in range(i + 1, len(bl)):
                a, c = bl[i], bl[j]
                if a.held or c.held:
                    continue
                dx, dy = c.x - a.x, c.y - a.y
                if dx > 27 or dx < -27 or dy > 27 or dy < -27:
                    continue
                d = math.hypot(dx, dy)
                if 0 < d < 2 * BALL_R:
                    nx, ny = dx / d, dy / d
                    ov = (2 * BALL_R - d) / 2
                    a.x -= nx * ov; a.y -= ny * ov
                    c.x += nx * ov; c.y += ny * ov
                    rv = (c.vx - a.vx) * nx + (c.vy - a.vy) * ny
                    if rv < 0:
                        j_ = -(1 + 0.9) * rv / 2
                        a.vx -= j_ * nx; a.vy -= j_ * ny
                        c.vx += j_ * nx; c.vy += j_ * ny
        for b in self.balls:                               # 打ち出しレーンで止まったら打ち直す
            if not b.held and b.x > LANE_X and b.y > 950 and abs(b.vy) < 25:
                b.vy = -rnd.uniform(2300, 2900)
        n = len(self.balls)
        self.balls = [b for b in self.balls if -50 < b.x < TW + 50 and b.y < TH + 40]
        if len(self.balls) < n:
            self.events.append(("drain", 0.6))
            self.on_drain(n - len(self.balls))

    # ---- バガテルの決まり：10球打ったら1回おしまい ----
    def bagatelle_rules(self, dt):
        if self.round_over > 0:
            self.round_over -= dt
            if self.round_over <= 0:
                for pk in self.pockets:                     # 穴のボールを下に落とす
                    for b in pk[3]:
                        if b in self.balls:
                            self.balls.remove(b)
                    pk[3] = []
                self.score, self.launched, self.wait = 0, 0, 1.0
                self.rounds += 1
                self.events.append(("reset", 1.0))
            return
        self.wait -= dt
        if self.launched < 10 and self.wait <= 0 and not any(b.x > LANE_X for b in self.balls):
            Table.launch(self)
            self.launched += 1
            self.wait = rnd.uniform(1.4, 2.4)
            self.events.append(("spring", 1.0))
        if self.launched >= 10 and self.wait <= 0 and all(b.held for b in self.balls):
            self.say(f"{self.score:,} POINTS", 3.5)
            self.round_over = 3.5
            self.events.append(("cup", 1.0))

    def on_drain(self, k):
        if self.era == 3:
            free = [b for b in self.balls if not b.locked]
            if self.mb and len(free) <= 1:
                self.mb = False
            if not free and not self.counting and self.game_over <= 0:
                self.counting, self.count_t = True, 0.8      # ボーナスを数える
                self.say("BONUS", 2.0)
            return
        if self.era == 2 and not self.balls and self.game_over <= 0:
            if self.ball_no >= 5:                          # ゲームオーバー → マッチ
                self.game_over = 5.0
                self.match = rnd.randint(0, 9) * 10
                self.match_t = 1.2
                self.lamp("game_over", True)
                self.events.append(("relay", 1.0))
            else:
                self.ball_no += 1
                self.wait = 1.2

    # ---- 1980年代 電子式 ----
    def build_ss(self):
        self.base_walls()
        w = self.walls
        w.append((0, 800, 145, 944, 4.0, 0.4))
        w.append((LANE_X, 800, LANE_X - 145, 944, 4.0, 0.4))
        for (ax, ay, bx, by) in [(70, 700, 70, 800), (70, 800, 125, 835),
                                 (LANE_X - 70, 700, LANE_X - 70, 800),
                                 (LANE_X - 70, 800, LANE_X - 125, 835)]:
            w.append((ax, ay, bx, by, 5.0, 0.5))
        self.kickers = [[70, 700, 125, 835, 0.0], [LANE_X - 70, 700, LANE_X - 125, 835, 0.0]]
        for x in (178.0, 237.0, 296.0):
            w.append((x, 150, x, 210, 4.0, 0.5))
        self.lanes = [[207.5, False, 0.0], [266.5, False, 0.0]]
        w.append((420, 400, 420, 640, 3.0, 0.35))          # スピナーのレーンの壁
        self.spinners = [{"x1": 423.0, "x2": 471.0, "y": 520.0, "angle": 0.0, "omega": 0.0,
                          "acc": 0.0}]
        for i, (x, y) in enumerate([(165, 315), (305, 315), (235, 395)]):
            self.circles.append([float(x), float(y), 26.0, 0.6, "pop", 0.0, i])
        for (x, y) in [(369, 560), (110, 540)]:
            self.circles.append([float(x), float(y), 9.0, 0.8, "post", 0.0, 0])
        self.dbanks = [
            {"name": "center", "reset": 0.0,
             "t": [[x0, 505.0, x0 + 22, 505.0, False] for x0 in (176.0, 204.0, 232.0, 260.0)]},
            {"name": "left", "reset": 0.0,
             "t": [[26.0, y0, 26.0, y0 + 26, False] for y0 in (430.0, 462.0, 494.0)]},
        ]
        self.saucer = {"x": 237.0, "y": 640.0, "ball": None, "t": 0.0, "cool": 0.0}
        self.flippers = [Flipper(150.0, 958.0, 1), Flipper(324.0, 958.0, -1),
                         Flipper(60.0, 610.0, 1, 56.0, 8.0, 5.0)]   # 3本目のフリッパー
        self.ball_no = 1
        self.wait = 1.0
        self.say("NEON CITY", 2.5)

    def bonus_add(self, n=1):
        self.bonus = min(30, self.bonus + n)

    def ss_saucer(self, b):
        if self.lock_lit and not self.mb:                  # ロック
            self.lock_lit = False
            self.locks += 1
            b.locked = True
            self.saucer["ball"] = None
            self.saucer["cool"] = 1.0
            b.x, b.y = self.saucer["x"] + (self.locks - 1) * 6, self.saucer["y"]
            if self.locks >= 2:                            # 2つたまったらマルチボール
                self.locks = 0
                for lb in self.balls:
                    if lb.locked:
                        lb.locked, lb.held = False, False
                        a = math.radians(rnd.choice([-150, -30]) + rnd.uniform(-15, 15))
                        v = rnd.uniform(2000, 2700)
                        lb.vx, lb.vy = math.cos(a) * v, math.sin(a) * v
                self.saucer["cool"] = 3.0
                self.mb = True
                self.add(50000)
                self.say("MULTI-BALL", 3.0)
                self.events.append(("ss_mb", 1.0))
                self.fx.append(("mb", 237, 640))
            else:
                self.add(25000)
                self.say("BALL LOCKED", 2.0)
                self.events.append(("ss_lock", 1.0))
                Table.launch(self)
        else:
            self.add(5000)
            self.events.append(("ss_target", 1.0))

    def ss_rules(self, dt):
        # スピナー：回るたびに点数
        for spn in self.spinners:
            spn["omega"] *= math.exp(-1.4 * dt)
            spn["angle"] += spn["omega"] * dt
            spn["acc"] += abs(spn["omega"]) * dt
            while spn["acc"] >= math.pi:
                spn["acc"] -= math.pi
                self.add(1000 if self.spin_lit else 100)
                self.events.append(("ss_spin", 1.0))
        # 上のレーン：全部点いたら倍率アップ
        if self.lanes and all(ln[1] for ln in self.lanes):
            for ln in self.lanes:
                ln[1] = False
            if self.mult < 5:
                self.mult += 1
                self.say(f"BONUS {self.mult}X", 1.8)
            self.add(5000)
            self.events.append(("ss_up", 1.0))
        # ドロップターゲットの列
        for bank in self.dbanks:
            if all(t[4] for t in bank["t"]):
                bank["reset"] += dt
                if bank["reset"] > 1.2:
                    bank["reset"] = 0.0
                    for t in bank["t"]:
                        t[4] = False
                    self.add(25000)
                    self.bonus_add(3)
                    if bank["name"] == "center":
                        self.lock_lit = True
                        self.say("LOCK IS LIT", 2.0)
                    else:
                        self.spin_lit = True
                        self.say("SPINNER 1000", 2.0)
                    self.events.append(("ss_up", 1.0))
        # キックアウト穴（ロックでないとき）
        sc = self.saucer
        sc["cool"] = max(0.0, sc["cool"] - dt)
        if sc["ball"] is not None:
            sc["t"] -= dt
            if sc["t"] <= 0:
                b = sc["ball"]
                a = math.radians(rnd.choice([-150, -30]) + rnd.uniform(-12, 12))
                v = rnd.uniform(2200, 2800)
                b.vx, b.vy, b.held = math.cos(a) * v, math.sin(a) * v, False
                sc["ball"], sc["cool"] = None, 0.6
                self.events.append(("kick", 1.0))
        # ランプ
        self.lamp("lock", self.lock_lit)
        self.lamp("spin", self.spin_lit)
        for i in range(1, 4):
            self.lamp(f"ball{i}", self.ball_no == i and self.game_over <= 0)
        for i in range(1, 11):
            self.lamp(f"bonus{i}", self.bonus >= i)
        for m in range(2, 6):
            self.lamp(f"x{m}", self.mult >= m)
        self.lamp("game_over", self.game_over > 0)
        # ボーナスの数え上げ（ピッ、ピッ、ピッ）
        if self.counting:
            self.count_t -= dt
            if self.count_t <= 0:
                if self.bonus > 0:
                    self.bonus -= 1
                    self.score += 1000 * self.mult
                    self.events.append(("ss_bonus", 1.0))
                    self.count_t = 0.09
                else:
                    self.counting = False
                    self.mult = 1
                    self.spin_lit = False
                    if self.ball_no >= 3:                  # ゲームオーバー
                        self.game_over = 5.0
                        if self.score > self.hiscore:
                            self.hiscore = self.score
                            self.say("HIGH SCORE", 3.0)
                            self.events.append(("knocker", 1.0))
                        else:
                            self.say("GAME OVER", 3.0)
                        self.events.append(("ss_drain", 1.0))
                    else:
                        self.ball_no += 1
                        self.wait = 1.0
            return
        if self.game_over > 0:
            self.game_over -= dt
            if self.game_over <= 0:                        # 新しいゲーム
                self.score, self.ball_no, self.bonus, self.mult = 0, 1, 0, 1
                self.lock_lit, self.locks = False, 0
                for lb in list(self.balls):
                    self.balls.remove(lb)
                for bank in self.dbanks:
                    for t in bank["t"]:
                        t[4] = False
                self.events.append(("ss_start", 1.0))
                self.wait = 1.2
            return
        if not any(not b.locked for b in self.balls):
            self.wait -= dt
            if self.wait <= 0:
                Table.launch(self)
                self.events.append(("ss_launch", 1.0))
                self.wait = 1.0

    # ---- EM の決まり ----
    def em_rules(self, dt):
        self.pulse_t -= dt
        if self.pulses and self.pulse_t <= 0:              # 得点のパルス（チャイム）
            u = self.pulses.pop(0)
            before = self.score
            self.score += u
            self.events.append((f"chime{u}", 1.0))
            self.pulse_t = 0.11
            for m in self.replay_marks:                    # リプレイ点を超えたらノッカー
                if before < m <= self.score:
                    self.credits += 1
                    self.say("REPLAY", 2.0)
                    self.events.append(("knocker", 1.0))
        all_lanes = self.lanes and all(ln[1] for ln in self.lanes)
        self.lamp("pops", bool(all_lanes))
        if all_lanes and self.super_time <= 0:
            self.super_time = 15.0
        if self.super_time > 0:
            self.super_time -= dt
            if self.super_time <= 0:
                for ln in self.lanes:
                    ln[1] = False
        all_t = all(t[5] for t in self.targets)
        self.lamp("special", all_t)
        sc = self.saucer
        sc["cool"] = max(0.0, sc["cool"] - dt)
        if sc["ball"] is not None:
            sc["t"] -= dt
            if sc["t"] <= 0:
                b = sc["ball"]
                if all_t:                                  # 的が全部点いていたらスペシャル
                    self.credits += 1
                    self.say("SPECIAL", 2.0)
                    self.events.append(("knocker", 1.0))
                    for t in self.targets:
                        t[5] = False
                a = math.radians(rnd.choice([-150, -30]) + rnd.uniform(-12, 12))
                v = rnd.uniform(2200, 2800)
                b.vx, b.vy, b.held = math.cos(a) * v, math.sin(a) * v, False
                sc["ball"], sc["cool"] = None, 0.6
                self.events.append(("kick", 1.0))
        for i in range(1, 6):
            self.lamp(f"ball{i}", self.ball_no == i and self.game_over <= 0)
        if self.game_over > 0:
            self.game_over -= dt
            self.match_t -= dt
            if self.match_t <= 0 and self.match is not None:
                self.lamp("match", True)
                if self.match == self.score % 100:
                    self.credits += 1
                    self.events.append(("knocker", 1.0))
                self.match_t = 99
            if self.game_over <= 0:                        # 新しいゲーム
                self.score, self.ball_no = 0, 1
                self.pulses = []
                self.lamp("game_over", False)
                self.lamp("match", False)
                self.match = None
                for t in self.targets:
                    t[5] = False
                self.events.append(("reset", 1.0))
                self.wait = 1.0
            return
        if not self.balls:
            self.wait -= dt
            if self.wait <= 0:
                Table.launch(self)
                self.events.append(("relay", 0.6))
                self.wait = 1.0


# ======================================================================
#  台のデザイン
# ======================================================================
THEMES = {
    "night": {
        "name": "夜空",
        "bg": (10, 10, 20), "field": (26, 32, 72), "deco": (46, 56, 110),
        "wall": (190, 195, 215), "bumper": (80, 70, 180), "bumper_ring": (120, 110, 220),
        "bumper_cap": (170, 160, 240), "lit": (255, 210, 90), "sling": (230, 90, 60),
        "flipper": (220, 60, 50), "post": (240, 240, 240), "trail": (90, 220, 180),
        "drop": (90, 200, 240), "text": (175, 180, 205), "stars": True,
        "dmd": (255, 150, 40),
    },
    "retro": {
        "name": "昔風",
        "bg": (40, 28, 20), "field": (236, 222, 188), "deco": (222, 140, 70),
        "wall": (120, 84, 52), "bumper": (200, 50, 45), "bumper_ring": (250, 245, 230),
        "bumper_cap": (250, 230, 120), "lit": (255, 250, 200), "sling": (40, 120, 190),
        "flipper": (200, 50, 45), "post": (250, 250, 245), "trail": (220, 100, 40),
        "drop": (40, 150, 80), "text": (220, 200, 170), "stars": False,
        "dmd": (255, 120, 30),
    },
    "neon": {
        "name": "ネオン",
        "bg": (0, 0, 0), "field": (8, 6, 16), "deco": (50, 10, 70),
        "wall": (0, 230, 255), "bumper": (30, 0, 50), "bumper_ring": (255, 40, 200),
        "bumper_cap": (255, 120, 230), "lit": (255, 255, 120), "sling": (255, 230, 0),
        "flipper": (0, 255, 140), "post": (255, 255, 255), "trail": (255, 60, 200),
        "drop": (255, 140, 0), "text": (150, 255, 240), "stars": False,
        "dmd": (0, 255, 200),
    },
}
THEME_ORDER = ["night", "retro", "neon"]
PALETTE_SHIFTS = [0, 150, 40, 260, 200, 320, 100]   # 日替わりで色合いを回す角度


def shift_rgb(rgb, deg):
    if deg == 0:
        return rgb
    c = QColor(*rgb)
    h, s_, v, _ = c.getHsv()
    if h < 0:
        return rgb
    c.setHsv((h + deg) % 360, s_, v)
    return (c.red(), c.green(), c.blue())


_THEME_CACHE = {}


def themed(key, deg):
    """台のデザインに、日替わりの色合いをかける"""
    k = (key, deg)
    if k not in _THEME_CACHE:
        th = dict(THEMES[key])
        for name in ("bumper", "bumper_ring", "bumper_cap", "sling", "drop", "trail", "deco"):
            th[name] = shift_rgb(th[name], deg)
        _THEME_CACHE[k] = th
    return _THEME_CACHE[k]


def C(rgb, a=255):
    return QColor(rgb[0], rgb[1], rgb[2], a)


# ======================================================================
#  効果音（起動時にWAVを自分で作る。ファイルの持ち込み不要）
# ======================================================================
SOUND_DIR = os.path.join(os.path.expanduser("~"), ".cache", "pinball-watch")
MY_SOUND_DIR = os.path.join(os.path.expanduser("~"), ".local", "share",
                            "pinball-watch", "sounds")


def _write_wav(path, samples, rate=44100):
    if isinstance(samples, tuple):
        samples, rate = samples
    with wave.open(path, "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(rate)
        w.writeframes(b"".join(struct.pack("<h", int(max(-1, min(1, v)) * 30000))
                               for v in samples))


def _tone(freqs, dur, decay, noise=0.0, rate=44100):
    out = []
    n = int(dur * rate)
    rnd = random.Random(1)
    for i in range(n):
        t = i / rate
        env = math.exp(-t * decay)
        v = sum(math.sin(2 * math.pi * f * t) for f in freqs) / len(freqs)
        v = v * (1 - noise) + (rnd.random() * 2 - 1) * noise
        out.append(v * env * 0.8)
    return out


def _bell(dur=1.6, rate=44100):
    """鐘：倍音が整数倍でない（金属らしい）音が長く残る"""
    parts = [(1.0, 1.0, 2.2), (2.76, 0.55, 3.5), (5.40, 0.35, 5.0),
             (8.93, 0.2, 7.0), (0.5, 0.25, 1.6)]
    base = 820.0
    out = []
    for i in range(int(dur * rate)):
        t = i / rate
        v = sum(a * math.exp(-t * d) * math.sin(2 * math.pi * base * r * t)
                for r, a, d in parts)
        click = math.exp(-t * 300) * 0.6
        out.append((v * 0.45 + click * math.sin(2 * math.pi * 3000 * t)) * 0.9)
    return out


def _doiin(dur=0.55, rate=44100):
    """ドイーン：低い音が少し持ち上がって、うなりながら消える"""
    out = []
    ph1 = ph2 = 0.0
    for i in range(int(dur * rate)):
        t = i / rate
        f = 55 + 45 * (1 - math.exp(-t * 9))          # ド→イーン と音程が上がる
        ph1 += 2 * math.pi * f / rate
        ph2 += 2 * math.pi * (f * 1.012) / rate        # わずかにずらしてうならせる
        env = min(1.0, t / 0.015) * math.exp(-t * 3.2)
        v = math.sin(ph1) + 0.8 * math.sin(ph2) + 0.35 * math.sin(2 * ph1) \
            + 0.15 * math.sin(3 * ph1)
        out.append(v / 2.3 * env)
    return out


def _shoot(dur=0.3, rate=44100):
    """打ち出し：ドンという低音と、シュッという風切り音"""
    rnd = random.Random(3)
    out = []
    for i in range(int(dur * rate)):
        t = i / rate
        thump = math.sin(2 * math.pi * (90 - 50 * t) * t) * math.exp(-t * 18)
        hiss = (rnd.random() * 2 - 1) * math.exp(-t * 9) * 0.35
        out.append((thump + hiss) * 0.85)
    return out


def _buzz(freq, dur, beeps=1, rate=44100):
    """ブザー（四角い波）。DANGER やマグネットのうなり"""
    out = []
    for i in range(int(dur * rate)):
        t = i / rate
        seg = int(t / (dur / beeps))
        on = (t - seg * dur / beeps) < dur / beeps * 0.7
        v = 1.0 if math.sin(2 * math.pi * freq * t) > 0 else -1.0
        out.append(v * 0.35 if on else 0.0)
    return out


def _melody(notes, rate=22050, harm=0.3, decay=6.0, vol=0.7):
    """(周波数, 長さ) の並びを順に鳴らす"""
    out = []
    for f, d in notes:
        for i in range(int(d * rate)):
            t = i / rate
            env = min(1.0, t / 0.008) * math.exp(-t * decay)
            v = math.sin(2 * math.pi * f * t) + harm * math.sin(2 * math.pi * 2 * f * t) \
                + harm * 0.5 * math.sin(2 * math.pi * 3 * f * t)
            out.append(v / (1 + 1.5 * harm) * env * vol if f > 0 else 0.0)
    return out, rate


def _siren(dur=1.8, rate=22050):
    out = []
    ph = 0.0
    for i in range(int(dur * rate)):
        t = i / rate
        f = 750 + 450 * math.sin(2 * math.pi * t / 0.9 - math.pi / 2)
        ph += 2 * math.pi * f / rate
        v = math.sin(ph) + 0.4 * math.sin(3 * ph)
        out.append(v * 0.45 * min(1.0, (dur - t) * 6))
    return out, rate


def _music(rate=22050):
    """マルチボール中に流れる 8 秒の繰り返し曲（ベースと分散和音）"""
    beat = 0.25
    chords = [(110.0, [440, 523.3, 659.3]), (87.3, [349.2, 440, 523.3]),
              (130.8, [523.3, 659.3, 784.0]), (98.0, [392.0, 493.9, 587.3])]
    total = int(8.0 * rate)
    out = [0.0] * total
    for ci, (bass, arp) in enumerate(chords):
        start = ci * 2.0
        for k in range(8):                       # ベース（8分音符）
            t0 = start + k * beat
            for i in range(int(beat * 0.9 * rate)):
                t = i / rate
                idx = int((t0 + t) * rate)
                v = (1 if math.sin(2 * math.pi * bass * t) > 0 else -1) * 0.18
                out[idx] += v * math.exp(-t * 6)
        for k in range(16):                      # 分散和音（16分音符）
            t0 = start + k * beat / 2
            f = arp[k % 3] * (2 if k % 6 >= 3 else 1)
            for i in range(int(beat / 2 * rate)):
                t = i / rate
                idx = int((t0 + t) * rate)
                out[idx] += math.sin(2 * math.pi * f * t) * 0.16 * math.exp(-t * 14)
    return out, rate


def _crackle(dur=0.5, rate=22050):
    """放電のバチバチ"""
    rnd = random.Random(9)
    out = []
    burst = 0.0
    for i in range(int(dur * rate)):
        if rnd.random() < 0.004:
            burst = rnd.uniform(0.5, 1.0)
        burst *= 0.9985
        out.append((rnd.random() * 2 - 1) * burst * 0.8 * (1 - i / (dur * rate)) ** 0.5)
    return out, rate


def _whirl(dur=1.6, rate=22050):
    """渦巻き：ヒューッと音程が上がりながら回る"""
    rnd = random.Random(4)
    out = []
    ph = 0.0
    for i in range(int(dur * rate)):
        t = i / rate
        f = 200 + 500 * t / dur
        ph += 2 * math.pi * f / rate
        trem = 0.6 + 0.4 * math.sin(2 * math.pi * (4 + 10 * t) * t)
        v = math.sin(ph) * 0.5 + (rnd.random() * 2 - 1) * 0.25
        out.append(v * trem * min(1.0, t * 8) * min(1.0, (dur - t) * 4) * 0.8)
    return out, rate


def _note(freq, dur=0.9, rate=22050):
    """音楽になるバンパーの音（鉄琴のような音）"""
    out = []
    for i in range(int(dur * rate)):
        t = i / rate
        v = math.sin(2 * math.pi * freq * t) * math.exp(-t * 4) \
            + 0.35 * math.sin(2 * math.pi * freq * 3.98 * t) * math.exp(-t * 9) \
            + 0.15 * math.sin(2 * math.pi * freq * 9.1 * t) * math.exp(-t * 18)
        out.append(v * 0.55 * min(1.0, t / 0.003))
    return out, rate


def _chime(freq, dur=1.4, rate=22050):
    """EM のチャイム（金属の棒をたたく音）"""
    out = []
    for i in range(int(dur * rate)):
        t = i / rate
        v = math.sin(2 * math.pi * freq * t) * math.exp(-t * 2.2) \
            + 0.5 * math.sin(2 * math.pi * freq * 2.01 * t) * math.exp(-t * 4) \
            + 0.25 * math.sin(2 * math.pi * freq * 3.3 * t) * math.exp(-t * 8)
        out.append(v * 0.5 * min(1.0, t / 0.002))
    return out, rate


def _knocker(rate=22050):
    """リプレイのノッカー（台の中をゴンとたたく）"""
    rnd_ = random.Random(2)
    out = []
    for i in range(int(0.35 * rate)):
        t = i / rate
        v = math.sin(2 * math.pi * (70 - 30 * t) * t) * math.exp(-t * 14) \
            + (rnd_.random() * 2 - 1) * math.exp(-t * 60) * 0.8
        out.append(v * 0.95)
    return out, rate


def _relay(dur, freq=1800.0, rate=22050):
    """リレーのカチッという音"""
    rnd_ = random.Random(5)
    out = []
    for i in range(int(dur * rate)):
        t = i / rate
        v = (rnd_.random() * 2 - 1) * 0.6 + math.sin(2 * math.pi * freq * t) * 0.5
        out.append(v * math.exp(-t * 160) * 0.8)
    return out, rate


def _spring(rate=22050):
    """打ち出しのばね（ビョン）"""
    out = []
    ph = 0.0
    for i in range(int(0.4 * rate)):
        t = i / rate
        f = 300 + 120 * math.sin(2 * math.pi * 18 * t) * math.exp(-t * 6)
        ph += 2 * math.pi * f / rate
        out.append(math.sin(ph) * math.exp(-t * 7) * 0.6)
    return out, rate


def _sq_sweep(f0, f1, dur, decay=6.0, vol=0.35, rate=22050):
    """四角い波で音程をすべらせる（80年代の電子音）"""
    out = []
    ph = 0.0
    n = int(dur * rate)
    for i in range(n):
        t = i / rate
        f = f0 + (f1 - f0) * (i / n)
        ph += f / rate
        v = 1.0 if (ph % 1.0) < 0.5 else -1.0
        out.append(v * vol * math.exp(-t * decay) * min(1.0, t / 0.002))
    return out, rate


def _sq_notes(notes, decay=8.0, vol=0.3, rate=22050):
    out = []
    for f, d in notes:
        o, _ = _sq_sweep(f, f, d, decay, vol, rate)
        out += o
    return out, rate


def _warble(dur=1.0, rate=22050):
    out = []
    ph = 0.0
    for i in range(int(dur * rate)):
        t = i / rate
        f = 600 if int(t * 12) % 2 == 0 else 900
        ph += f / rate
        out.append((0.3 if (ph % 1.0) < 0.5 else -0.3) * min(1.0, (dur - t) * 5))
    return out, rate


SS_SOUND = {"pop": "ss_pop", "sling": "ss_sling", "relay": "ss_target", "post": "ss_post",
            "drop": "ss_target", "kick": "ss_kick", "drain": "ss_drain2", "launch": "ss_launch"}


PENTA = [523.3, 587.3, 659.3, 784.0, 880.0, 1046.5, 1174.7, 1318.5, 1568.0, 1760.0]


def make_sounds():
    os.makedirs(SOUND_DIR, exist_ok=True)
    defs = {
        "bumper": ([523, 784], 0.18, 22, 0.05),
        "sling": ([330, 660], 0.09, 45, 0.35),
        "post": ([1200], 0.05, 80, 0.2),
        "solenoid": ([90, 140], 0.07, 60, 0.55),
        "flip": ([180], 0.05, 70, 0.3),
        "drop": ([700, 420], 0.08, 40, 0.25),
        "reset": ([880, 1175, 1568], 0.35, 8, 0.0),
        "launch": ([200], 0.25, 12, 0.7),
        "drain": ([220, 165], 0.4, 7, 0.0),
        "spin": ([1500], 0.03, 120, 0.3),
        "roll": ([1046, 1318], 0.12, 25, 0.0),
        "hole": ([150, 100], 0.3, 10, 0.2),
        "kick": ([120], 0.12, 30, 0.6),
        "nudge": ([55, 80], 0.18, 22, 0.5),
        "ramp_in": ([330, 495], 0.35, 7, 0.75),
        "ramp": ([523, 659, 784, 1046], 0.6, 4.5, 0.0),
        "grab": ([300, 150], 0.12, 28, 0.3),
        "throw": ([200, 260], 0.18, 18, 0.55),
        "minibump": ([1568, 2349], 0.09, 35, 0.05),
        "target": ([1318, 1760], 0.12, 22, 0.1),
        "windmill": ([260], 0.06, 50, 0.5),
        "door": ([140, 150], 0.5, 3, 0.3),
        "subway": ([45, 60], 0.9, 3, 0.6),
        "elevator": ([95, 190], 1.6, 1.2, 0.25),
        "rail": ([900, 1350], 0.7, 4, 0.85),
    }
    files = {}
    for name, (fr, dur, dec, nz) in defs.items():
        p = os.path.join(SOUND_DIR, f"{name}_v12.wav")
        if not os.path.exists(p):
            _write_wav(p, _tone(fr, dur, dec, nz))
        files[name] = p
    notes = [(f"note{i}", (lambda f=f: _note(f))) for i, f in enumerate(PENTA)]
    for name, gen in notes + [("bell", _bell), ("doiin", _doiin), ("shoot", _shoot),
                      ("danger", lambda: _buzz(220, 0.6, 2)),
                      ("magnet", lambda: _buzz(100, 0.7, 1)),
                      ("siren", _siren),
                      ("mbmusic", _music),
                      ("jackpot", lambda: _melody([(523.3, 0.12), (659.3, 0.12),
                                                   (784.0, 0.12), (1046.5, 0.6)],
                                                  decay=3.0)),
                      ("mb_end", lambda: _melody([(784.0, 0.12), (587.3, 0.12),
                                                  (392.0, 0.4)], decay=5.0)),
                      ("lock", lambda: _melody([(659.3, 0.1), (880.0, 0.1), (659.3, 0.1),
                                                (1318.5, 0.35)], decay=6.0)),
                      ("zap", _crackle),
                      ("chime10", lambda: _chime(2093.0)),
                      ("chime100", lambda: _chime(1318.5)),
                      ("chime1000", lambda: _chime(784.0)),
                      ("knocker", _knocker),
                      ("relay", lambda: _relay(0.04)),
                      ("pop", lambda: _melody([(110.0, 0.12)], harm=0.8, decay=25, vol=0.9)),
                      ("pin", lambda: _relay(0.025, 2600.0)),
                      ("cup", lambda: _melody([(196.0, 0.2)], harm=0.6, decay=14, vol=0.9)),
                      ("spring", _spring),
                      ("ss_pop", lambda: _sq_sweep(700, 180, 0.12, 12)),
                      ("ss_sling", lambda: _sq_sweep(1200, 900, 0.06, 30)),
                      ("ss_target", lambda: _sq_sweep(1100, 1900, 0.08, 18)),
                      ("ss_post", lambda: _sq_sweep(2400, 2400, 0.02, 80, 0.2)),
                      ("ss_spin", lambda: _sq_sweep(2000, 2000, 0.018, 60, 0.25)),
                      ("ss_bonus", lambda: _sq_sweep(880, 880, 0.05, 20, 0.3)),
                      ("ss_up", lambda: _sq_notes([(523, 0.06), (659, 0.06), (784, 0.06),
                                                   (1047, 0.18)])),
                      ("ss_mb", _warble),
                      ("ss_lock", lambda: _sq_notes([(784, 0.12), (523, 0.25)], 5)),
                      ("ss_drain", lambda: _sq_sweep(800, 90, 0.7, 2.5)),
                      ("ss_drain2", lambda: _sq_sweep(500, 150, 0.3, 6, 0.25)),
                      ("ss_start", lambda: _sq_notes([(392, 0.08), (523, 0.08), (659, 0.08),
                                                      (784, 0.08), (1047, 0.3)], 4)),
                      ("ss_kick", lambda: _sq_sweep(160, 90, 0.1, 20, 0.4)),
                      ("ss_launch", lambda: _sq_sweep(200, 1200, 0.3, 4)),
                      ("whirl", _whirl),
                      ("million", lambda: _melody([(523.3, 0.1), (659.3, 0.1), (784.0, 0.1),
                                                   (1046.5, 0.2), (784.0, 0.1), (1046.5, 0.1),
                                                   (1318.5, 0.1), (1568.0, 0.8)], decay=2.5)),
                      ("combo2", lambda: _melody([(880.0, 0.25)], decay=10)),
                      ("combo3", lambda: _melody([(988.0, 0.1), (1318.5, 0.25)], decay=10)),
                      ("combo4", lambda: _melody([(1046.5, 0.08), (1318.5, 0.08),
                                                  (1568.0, 0.3)], decay=9)),
                      ("combo5", lambda: _melody([(1046.5, 0.07), (1318.5, 0.07),
                                                  (1568.0, 0.07), (2093.0, 0.4)], decay=7))]:
        p = os.path.join(SOUND_DIR, f"{name}_v12.wav")
        if not os.path.exists(p):
            _write_wav(p, gen())
        files[name] = p
    # 自分の音に差し替え：~/.local/share/pinball-watch/sounds/bell.wav などを置く
    os.makedirs(MY_SOUND_DIR, exist_ok=True)
    for name in list(files):
        mine = os.path.join(MY_SOUND_DIR, f"{name}.wav")
        if os.path.exists(mine):
            files[name] = mine
    return files


class SoundBox:
    def __init__(self):
        self.ok = False
        self.pool = {}
        self.last = {}
        self.volume = 0.5
        if not HAVE_SOUND:
            return
        try:
            for name, path in make_sounds().items():
                effects = []
                for _ in range(3):
                    e = QSoundEffect()
                    e.setSource(QUrl.fromLocalFile(path))
                    e.setVolume(self.volume)
                    effects.append(e)
                self.pool[name] = effects
            self.ok = True
        except Exception:
            self.ok = False

    def loop(self, name, on):
        """繰り返し鳴らす音（マルチボール中の音楽）"""
        if not self.ok or name not in self.pool:
            return
        e = self.pool[name][0]
        if on and not e.isPlaying():
            e.setLoopCount(-2)              # 無限に繰り返す
            e.setVolume(self.volume * 0.7)
            e.play()
        elif not on and e.isPlaying():
            e.stop()

    def play(self, name, now, strength=1.0):
        if not self.ok or name not in self.pool:
            return
        if now - self.last.get(name, -1) < 0.035:
            return
        self.last[name] = now
        for e in self.pool[name]:
            if not e.isPlaying():
                e.setVolume(self.volume * (0.4 + 0.6 * strength))
                e.play()
                return


# ======================================================================
#  画面
# ======================================================================
# フラッシャー（大きく光るドーム型のランプ）
FLASHERS = {
    "tl": (80.0, 350.0, (255, 70, 60)),
    "tr": (160.0, 125.0, (80, 160, 255)),
    "mid": (446.0, 400.0, (255, 220, 60)),
    "ramp": (142.0, 600.0, (60, 255, 140)),
}


class PinballView(QWidget):
    def __init__(self, fullscreen=False, watch=False, child=False, era=None, layout=None,
                 arcade=None, sound=None):
        super().__init__()
        self.child, self.arcade = child, arcade          # ゲームセンターの中の1台か
        self.setWindowTitle(f"眺めるピンボール v{VERSION}")
        self.resize(560, 1000)
        self.settings = QSettings("iida", "pinball-watch")
        st = self.settings
        self.theme_key = st.value("theme", "night")
        if self.theme_key not in THEMES:
            self.theme_key = "night"
        self.trail = st.value("trail", True, type=bool)
        self.sound_on = st.value("sound", True, type=bool)
        self.speed = float(st.value("speed", 1.0))
        day = QDate.currentDate().toJulianDay()
        self.layout_idx = day % len(LAYOUTS)            # 毎晩ちがう台
        self.palette = PALETTE_SHIFTS[(day // len(LAYOUTS)) % len(PALETTE_SHIFTS)]
        self.era = int(st.value("era", 0))
        if self.era not in (0, 1, 2, 3):
            self.era = 0
        if era is not None:
            self.era = era
        if layout is not None:
            self.layout_idx = layout % len(LAYOUTS)
        self.season_mode = st.value("season", "auto")
        self.flakes = []          # 季節の飾り（雪・桜・ほたる・もみじ）
        self.table = self.make_table()
        if self.era == 0:
            self.table.say(f"No.{self.layout_idx + 1} {LAYOUTS[self.layout_idx]['name']}", 4.0)
        self.rain_t = random.uniform(400, 800)          # 眺めモードでときどき雨
        if not self.era:
            self.table.launch()
        self.paused = False
        self.acc = 0.0
        self.help_time = 6.0 if not child else 0.0
        self.msg, self.msg_time = "", 0.0
        self.watch = False
        self.watch_clock = 0.0
        self.sim_time = 0.0
        self.anim = 0.0
        rnd = random.Random(7)
        self.stars = [(rnd.uniform(0, TW), rnd.uniform(0, TH), rnd.uniform(0.6, 1.8),
                       rnd.randint(60, 200)) for _ in range(140)]
        self.sound = sound if sound is not None else SoundBox()
        self.sparks = []          # 火花 [x, y, vx, vy, 寿命, 色]
        self.flash = {k: 0.0 for k in FLASHERS}
        self.gi_blink = 0.0       # 台全体の照明が点滅する時間
        self.lshow, self.lshow_t, self.lshow_len = "", 0.0, 1.0
        self.last_msg, self.msg_age = "", 0.0
        # リプレイ
        self.replay_on = st.value("replay", True, type=bool)
        self.replay = None        # 再生中なら {"end": 終わりの計算回数}
        self.live = None          # 再生中に預けておく本番の台
        self.snaps = []           # 少し前の台の写し [(計算回数, 台, 乱数)]
        self.replay_queue = None
        self.replay_cool = 0.0
        self.acc_r = 0.0
        # カメラ
        self.cam_mode = st.value("camera", "full")
        if self.cam_mode not in ("full", "follow", "auto"):
            self.cam_mode = "full"
        if child:
            self.cam_mode = "full"
            self.setFocusPolicy(Qt.NoFocus)
        self.cam = [TW / 2, TH / 2, 1.0]
        self.focus, self.focus_t = None, 0.0
        self.auto_follow, self.auto_t = False, 12.0
        # 通り道の地図（1mm を 2 画素で描きためる）
        self.map_img = QImage(int(TW * 2), int(TH * 2), QImage.Format_ARGB32_Premultiplied)
        self.map_img.fill(0)
        self.map_mode = 0         # 0 = なし、1 = 台に重ねる、2 = 地図だけ
        self.map_prev = {}
        self.map_time = 0.0
        self.ripples = []         # 光の波紋 [x, y, 経過時間, 色, 速さ, 強さ]
        self.arcs = []            # 稲妻 [x1, y1, x2, y2, 残り時間]
        self.grid = []            # 台一面の小さなランプ（六角形に並べる）
        j = 0
        y = 30.0
        while y < 1040:
            x = 16.0 + (15.0 if j % 2 else 0.0)
            while x < LANE_X - 10:
                if y > TW / 2 or math.hypot(x - TW / 2, y - TW / 2) < TW / 2 - 22:
                    self.grid.append((x, y))
                x += 30.0
            y += 26.0
            j += 1
        self.grid_poly = QPolygonF([QPointF(x, y) for x, y in self.grid])
        self.clock = QElapsedTimer()
        self.clock.start()
        self.timer = QTimer(self)
        self.timer.timeout.connect(self.tick)
        self.timer.start(16)
        self.setMouseTracking(True)
        if watch:
            self.enter_watch()
        elif fullscreen:
            self.showFullScreen()

    def make_table(self):
        if self.era:
            return EraTable(self.era)
        t = Table(self.layout_idx)
        return t

    # ---- 設定の保存 ----
    def save(self):
        if self.child:
            return
        st = self.settings
        st.setValue("season", self.season_mode)
        st.setValue("theme", self.theme_key)
        st.setValue("trail", self.trail)
        st.setValue("sound", self.sound_on)
        st.setValue("speed", self.speed)
        st.setValue("replay", self.replay_on)
        st.setValue("camera", self.cam_mode)
        st.setValue("era", self.era)

    def say(self, text):
        self.msg, self.msg_time = text, 2.0

    # ---- 眺めモード ----
    def enter_watch(self):
        self.watch = True
        self.watch_clock = 0.0
        self.help_time = 0.0
        self.showFullScreen()
        self.setCursor(Qt.BlankCursor)

    def leave_watch(self):
        self.watch = False
        self.unsetCursor()
        self.showNormal()
        self.help_time = 4.0

    def watch_variety(self, el):
        """眺めモードでは、ときどきボールの数を変えて飽きないようにする"""
        if self.replay:
            return
        self.rain_t -= el
        if self.rain_t <= 0 and not self.table.mb:
            self.rain_t = random.uniform(600, 1200)     # 10〜20分に一度、ボールの雨
            self.table.rain(30)
        self.watch_clock += el
        if self.watch_clock > 150:          # 2分半ごと
            self.watch_clock = 0.0
            want = random.choice([1, 1, 2, 3, 5])
            while len(self.table.balls) < want:
                self.table.launch()

    # ---- 時間を進める ----
    def tick(self):
        el = min(self.clock.restart() / 1000.0, 0.05)
        self.help_time -= el
        self.msg_time -= el
        self.anim += el
        if self.help_time < 0 and self.isFullScreen():
            self.setCursor(Qt.BlankCursor)
        if self.watch:
            self.watch_variety(el)
        self.replay_cool = max(0.0, self.replay_cool - el)
        if self.replay:                                    # リプレイ中はゆっくり再生
            self.acc_r += el * 0.35
            while self.acc_r >= DT:
                self.table.step(DT)
                self.acc_r -= DT
            for b in self.table.balls:
                b.trail.append((b.x, b.y))
                while len(b.trail) > (45 if len(self.table.balls) <= 8 else 12):
                    b.trail.pop(0)
            if self.table.steps >= self.replay["end"]:
                self.stop_replay()
        elif not self.paused:
            self.acc += el * self.speed
            steps = 0
            while self.acc >= DT and steps < 3600:
                self.table.step(DT)
                self.acc -= DT
                steps += 1
                if self.table.steps % 600 == 0:           # 0.5秒ごとに台の写しをとる
                    self.snaps.append((self.table.steps, copy.deepcopy(self.table),
                                       rnd.getstate()))
                    if len(self.snaps) > 12:
                        self.snaps.pop(0)
            self.sim_time += el
            self.map_time += el
            for b in self.table.balls:
                b.trail.append((b.x, b.y))
                while len(b.trail) > (45 if len(self.table.balls) <= 8 else 12):
                    b.trail.pop(0)
            self.draw_map_step()
            if self.replay_queue is not None:
                self.replay_queue[1] -= el
                if self.replay_queue[1] <= 0:
                    self.start_replay(self.replay_queue[0])
                    self.replay_queue = None
        self.update_camera(el)
        self.update_fx(el)
        ev = self.table.events
        self.table.events = []
        if not self.child:
            self.sound.loop("mbmusic", self.sound_on and self.table.mb and not self.paused
                            and not self.replay)
        self.update_season(el)
        if self.sound_on and not self.paused and not self.replay:
            ss = isinstance(self.table, EraTable) and self.table.era == 3
            for name, strength in ev[-6:]:
                if ss:
                    name = SS_SOUND.get(name, name)      # 80年代は電子音に
                if self.child:
                    strength *= 0.55
                self.sound.play(name, self.sim_time, strength)
        self.update()

    # ---- 季節の飾り ----
    def season_now(self):
        if self.season_mode != "auto":
            return self.season_mode
        m = QDate.currentDate().month()
        return {12: "winter", 1: "winter", 2: "winter", 3: "spring", 4: "spring",
                5: "spring", 6: "summer", 7: "summer", 8: "summer"}.get(m, "autumn")

    def update_season(self, el):
        sea = self.season_now()
        if sea == "none":
            self.flakes = []
            return
        target = {"winter": 90, "spring": 45, "summer": 26, "autumn": 32}[sea]
        first = not self.flakes                            # 最初は台いっぱいに散らす
        while len(self.flakes) < target:
            if sea == "summer":                            # ほたるは台のあちこちに
                fl = [random.uniform(20, LANE_X - 20), random.uniform(150, 900),
                      random.uniform(-15, 15), random.uniform(-15, 15),
                      random.uniform(0, 6.3), random.uniform(2.0, 3.2)]
            else:
                y0 = random.uniform(-20, TH) if first else -20
                fl = [random.uniform(-20, TW + 20), y0, 0.0,
                      {"winter": random.uniform(35, 75), "spring": random.uniform(40, 80),
                       "autumn": random.uniform(50, 95)}[sea],
                      random.uniform(0, 6.3), random.uniform(2.2, 4.2)]
            self.flakes.append(fl)
        t = self.anim
        for fl in self.flakes:
            if sea == "summer":
                fl[2] += random.uniform(-30, 30) * el
                fl[3] += random.uniform(-30, 30) * el
                fl[2] = max(-25, min(25, fl[2]))
                fl[3] = max(-25, min(25, fl[3]))
                fl[0] += fl[2] * el
                fl[1] += fl[3] * el
            else:
                sway = {"winter": 18, "spring": 40, "autumn": 30}[sea]
                fl[0] += math.sin(t * 1.3 + fl[4]) * sway * el
                fl[1] += fl[3] * el
                fl[4] += el * (2.5 if sea != "winter" else 0.6)
        self.flakes = [fl for fl in self.flakes if fl[1] < TH + 20 and -40 < fl[0] < TW + 40]
        # 夏は、ときどき上で花火
        if sea == "summer" and random.random() < el / 9.0:
            x, y = random.uniform(80, 400), random.uniform(60, 200)
            col = random.choice([(255, 120, 80), (120, 200, 255), (255, 230, 100), (230, 120, 255)])
            for k in range(36):
                a = k * math.pi * 2 / 36
                v = random.uniform(140, 220)
                self.sparks.append([x, y, math.cos(a) * v, math.sin(a) * v,
                                    random.uniform(0.7, 1.2), col])

    def draw_season(self, p):
        sea = self.season_now()
        if sea == "none" or not self.flakes:
            return
        p.setPen(Qt.NoPen)
        for (x, y, vx, vy, ph, sz) in self.flakes:
            if sea == "winter":                            # 雪
                p.setBrush(QColor(255, 255, 255, 200))
                p.drawEllipse(QPointF(x, y), sz, sz)
            elif sea == "spring":                          # 桜の花びら
                p.save()
                p.translate(x, y)
                p.rotate(math.degrees(ph))
                p.setBrush(QColor(255, 190, 215, 220))
                p.drawEllipse(QPointF(0, 0), sz * 2.2, sz * 1.2)
                p.restore()
            elif sea == "autumn":                          # もみじ
                p.save()
                p.translate(x, y)
                p.rotate(math.degrees(ph))
                leaf = QPainterPath()
                for k in range(10):
                    r = sz * 3.2 if k % 2 == 0 else sz * 1.3
                    a = -math.pi / 2 + k * math.pi / 5
                    q = QPointF(r * math.cos(a), r * math.sin(a))
                    leaf.moveTo(q) if k == 0 else leaf.lineTo(q)
                leaf.closeSubpath()
                hue = int(ph * 37) % 3
                p.fillPath(leaf, [QColor(230, 70, 40, 220), QColor(245, 150, 40, 220),
                                  QColor(220, 190, 60, 220)][hue])
                p.restore()
            else:                                          # ほたる
                a = (math.sin(self.anim * 2.2 + ph) + 1) / 2
                g = QRadialGradient(x, y, 10)
                g.setColorAt(0.0, QColor(210, 255, 120, int(230 * a)))
                g.setColorAt(1.0, QColor(210, 255, 120, 0))
                p.setBrush(QBrush(g))
                p.drawEllipse(QPointF(x, y), 10, 10)

    # ---- リプレイ ----
    def start_replay(self, ev_steps):
        target = ev_steps - int(2.0 / DT)
        cand = [sn for sn in self.snaps if sn[0] <= target]
        if not cand:
            cand = [sn for sn in self.snaps if sn[0] <= ev_steps - int(1.0 / DT)]
        if not cand:
            return
        steps, tab, state = cand[-1]
        self.live = (self.table, rnd.getstate(), self.acc)
        self.table = copy.deepcopy(tab)
        self.table.events, self.table.fx = [], []
        for b in self.table.balls:
            b.trail = []
        rnd.setstate(state)
        self.replay = {"end": ev_steps + int(1.0 / DT)}
        self.acc_r = 0.0
        self.focus = None

    def stop_replay(self):
        if not self.replay:
            return
        self.table, state, self.acc = self.live
        rnd.setstate(state)
        self.live, self.replay = None, None
        self.focus = None

    # ---- カメラ ----
    def update_camera(self, el):
        T = self.table
        follow = self.cam_mode == "follow"
        if self.cam_mode == "auto":
            self.auto_t -= el
            if self.auto_t <= 0:
                self.auto_follow = not self.auto_follow
                self.auto_t = random.uniform(15, 30) if self.auto_follow else random.uniform(10, 20)
            follow = self.auto_follow and not T.mb
        if self.replay and self.cam_mode != "full":
            follow = True
        balls = T.balls
        if self.focus not in balls:
            self.focus = None
        self.focus_t -= el
        if balls and (self.focus is None or self.focus_t <= 0):
            def score(b):
                sp = math.hypot(b.vx, b.vy)
                return sp + (800 if b.level or b.vortex or b.ramp_s is not None else 0)
            self.focus = max(balls, key=score)
            self.focus_t = 3.0
        if follow and self.focus is not None:
            z = 2.2
            hx, hy = TW / (2 * z), TH / (2 * z)
            tx = min(max(self.focus.x, hx), TW - hx)
            ty = min(max(self.focus.y, hy), TH - hy)
        else:
            z, tx, ty = 1.0, TW / 2, TH / 2
        k = 1 - math.exp(-3.5 * el)
        self.cam[0] += (tx - self.cam[0]) * k
        self.cam[1] += (ty - self.cam[1]) * k
        self.cam[2] += (z - self.cam[2]) * k

    # ---- 通り道の地図 ----
    def draw_map_step(self):
        p = QPainter(self.map_img)
        p.setRenderHint(QPainter.Antialiasing)
        p.setCompositionMode(QPainter.CompositionMode_Plus)
        p.scale(2, 2)
        seen = {}
        for b in self.table.balls:
            if b.track is not None and b.track.hidden:
                continue
            key = id(b)
            prev = self.map_prev.get(key)
            if prev is not None:
                d = math.hypot(b.x - prev[0], b.y - prev[1])
                if 0.3 < d < 150:
                    sp = d * 60.0                          # だいたいの速さ（mm/s）
                    hue = int(max(0.0, 220 - sp / 18)) % 360   # 遅いと青、速いと赤
                    col = QColor.fromHsv(hue, 200, 255, 16)
                    p.setPen(QPen(col, 2.4, Qt.SolidLine, Qt.RoundCap))
                    p.drawLine(QPointF(*prev), QPointF(b.x, b.y))
            seen[key] = (b.x, b.y)
        p.end()
        self.map_prev = seen

    def save_map(self):
        folder = QStandardPaths.writableLocation(QStandardPaths.PicturesLocation) \
            or os.path.expanduser("~")
        folder = os.path.join(folder, "pinball-watch")
        os.makedirs(folder, exist_ok=True)
        name = "michi-" + QDateTime.currentDateTime().toString("yyyyMMdd-HHmmss") + ".png"
        img = QImage(self.map_img.size(), QImage.Format_RGB32)
        img.fill(QColor(0, 0, 0))
        p = QPainter(img)
        p.setCompositionMode(QPainter.CompositionMode_Plus)
        p.drawImage(0, 0, self.map_img)
        p.drawImage(0, 0, self.map_img)
        p.end()
        path = os.path.join(folder, name)
        img.save(path)
        self.say(f"地図を保存しました：{path}")

    # ---- 演出 ----
    def spark(self, x, y, n, color, speed=500.0, up=False):
        for _ in range(n):
            a = random.uniform(-math.pi, 0) if up else random.uniform(0, 2 * math.pi)
            v = random.uniform(0.3, 1.0) * speed
            self.sparks.append([x, y, math.cos(a) * v, math.sin(a) * v,
                                random.uniform(0.3, 0.8), color])
        if len(self.sparks) > 500:
            del self.sparks[:len(self.sparks) - 500]

    def start_lshow(self, name, length):
        self.lshow, self.lshow_t, self.lshow_len = name, length, length

    def update_fx(self, el):
        T = self.table
        RC = {"bumper": (255, 210, 90), "sling": (255, 130, 60), "post": (200, 220, 255),
              "bell": (255, 220, 120), "target": (255, 170, 60), "saucer": (120, 255, 200),
              "shoot": (110, 220, 255), "throw": (130, 180, 255), "ramp": (110, 255, 160),
              "jackpot": (255, 90, 200), "mb": (255, 255, 255), "vortex": (190, 110, 255),
              "vdrop": (190, 110, 255), "million": (255, 240, 120), "combo": (255, 120, 220),
              "magnet": (120, 200, 255), "mini": (120, 220, 255)}
        for kind, x, y in T.fx:
            if kind in RC and len(self.ripples) < 10:
                big = kind in ("jackpot", "mb", "million", "vdrop", "ramp")
                self.ripples.append([x, y, 0.0, RC[kind], 520.0 if big else 380.0,
                                     1.0 if big else 0.75])
            if kind in ("jackpot", "mb", "vdrop", "million", "lock") and self.replay_on \
                    and not self.replay and self.replay_cool <= 0 and self.replay_queue is None:
                self.replay_queue = [T.steps, 1.4]       # 少し間をおいてスロー再生
                self.replay_cool = 25.0
            if kind in ("bumper", "sling", "post", "target", "minibump") and self.sound_on \
                    and not self.replay and not isinstance(T, EraTable):
                idx = max(0, min(9, int(x / TW * 10)))      # 場所で音の高さが決まる
                if kind == "post":
                    idx = min(9, idx + 2)
                self.sound.play(f"note{idx}", self.sim_time, 0.6)
            if kind in ("jackpot", "mb", "million", "vdrop", "lock"):
                pts = [(fx_[0], fx_[1]) for fx_ in FLASHERS.values()] + [(x, y)]
                for _ in range(4 if kind != "million" else 9):
                    a, b2 = random.sample(pts, 2)
                    self.arcs.append([a[0], a[1], b2[0], b2[1], random.uniform(0.25, 0.6)])
                if self.sound_on and not self.replay:
                    self.sound.play("zap", self.sim_time, 1.0)
            if kind == "million":
                for k in self.flash:
                    self.flash[k] = 1.0
                self.gi_blink = 2.0
                self.start_lshow("strobe", 3.0)
                for _ in range(6):
                    self.spark(random.uniform(60, 420), random.uniform(150, 800), 25,
                               random.choice([(255, 240, 120), (255, 120, 220),
                                              (120, 220, 255)]), 900)
                    self.ripples.append([random.uniform(60, 420), random.uniform(150, 900),
                                         random.uniform(-0.5, 0.0), (255, 240, 140), 500.0, 1.0])
            if kind in ("vortex", "vdrop"):
                self.spark(x, y, 18, (200, 140, 255), 500)
                self.flash["tl"] = 1.0
                self.start_lshow("radial", 1.5)
            if kind == "bumper":
                self.spark(x, y, 10, (255, 230, 120), 450)
            elif kind == "sling":
                self.spark(x, y, 8, (255, 150, 60), 400)
            elif kind == "bell":
                self.spark(x, y, 16, (255, 215, 90), 500)
                self.flash["tl"] = 1.0
            elif kind == "ramp":
                self.spark(x, y, 18, (120, 255, 180), 600, up=True)
                self.flash["ramp"] = self.flash["tl"] = 1.0
                self.start_lshow("sweep", 1.2)
            elif kind == "jackpot":
                for k in self.flash:
                    self.flash[k] = 1.0
                self.gi_blink = 1.2
                self.start_lshow("strobe", 2.0)
                for _ in range(4):
                    self.spark(random.uniform(80, 400), random.uniform(250, 700), 25,
                               random.choice([(255, 80, 80), (255, 230, 80),
                                              (80, 200, 255), (120, 255, 150)]), 800)
            elif kind == "mb":
                for k in self.flash:
                    self.flash[k] = 1.0
                self.gi_blink = 1.6
                self.start_lshow("radial", 3.0)
                self.spark(x, y, 60, (255, 255, 255), 900)
            elif kind == "shoot":
                self.spark(x, y, 22, (120, 230, 255), 700)
                self.flash["tr"] = self.flash["mid"] = 1.0
            elif kind == "throw":
                self.spark(x, y, 14, (140, 200, 255), 500)
                self.flash["mid"] = 1.0
            elif kind == "saucer":
                self.flash["mid"] = 1.0
                self.start_lshow("sweep", 0.8)
            elif kind == "combo":
                self.spark(x, y, 20, (255, 120, 220), 600)
                self.start_lshow("rainbow", 1.0)
            elif kind == "mini":
                self.spark(x, y, 20, (120, 220, 255), 500)
                self.flash["tr"] = self.flash["mid"] = 1.0
                self.start_lshow("sweep", 1.0)
            elif kind == "minibump":
                self.spark(x, y, 6, (255, 140, 230), 300)
            elif kind == "lock":
                self.spark(x, y, 24, (255, 90, 200), 600)
                self.flash["tr"] = 1.0
                self.gi_blink = 0.5
                self.start_lshow("radial", 1.5)
            elif kind == "target":
                self.spark(x, y, 10, (255, 200, 80), 400)
            elif kind == "magnet":
                self.start_lshow("radial", 1.2)
        T.fx = []
        for r in self.ripples:
            r[2] += el
        self.ripples = [r for r in self.ripples if r[2] < 2.2]
        for a in self.arcs:
            a[4] -= el
        self.arcs = [a for a in self.arcs if a[4] > 0]
        for sp in self.sparks:
            sp[0] += sp[2] * el
            sp[1] += sp[3] * el
            sp[3] += 600 * el
            sp[2] *= 1 - 2.0 * el
            sp[4] -= el
        self.sparks = [sp for sp in self.sparks if sp[4] > 0]
        for k in self.flash:
            self.flash[k] = max(0.0, self.flash[k] - el * 3.0)
        self.gi_blink = max(0.0, self.gi_blink - el)
        self.lshow_t = max(0.0, self.lshow_t - el)
        if T.msg != self.last_msg or (T.msg_t > 0 and self.msg_age > 3.5):
            self.last_msg, self.msg_age = T.msg, 0.0
        self.msg_age += el
        # 何もないときも、たまに飾りのライトショー
        if self.lshow_t <= 0 and random.random() < el / 12.0:
            self.start_lshow(random.choice(["sweep", "radial", "rainbow"]), 1.5)

    def lshow_on(self, x, y):
        """ライトショー中のランプの点き方"""
        t = self.lshow_len - self.lshow_t
        if self.lshow == "sweep":
            return abs(y - (1050 - t / self.lshow_len * 1150)) < 90
        if self.lshow == "radial":
            d = math.hypot(x - 237, y - 600)
            return int((d - t * 420) / 45) % 2 == 0
        if self.lshow == "strobe":
            return int(t * 14) % 2 == 0
        if self.lshow == "rainbow":
            return abs(x - (-60 + t / self.lshow_len * 600)) < 80
        return False

    # ---- 描画 ----
    def paintEvent(self, ev):
        th = themed(self.theme_key, self.palette)
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        p.fillRect(self.rect(), C(th["bg"]))
        margin = 16
        ph = max(44, int(self.height() * 0.06))          # 得点パネルの高さ
        s = min((self.width() - margin * 2) / TW,
                (self.height() - ph - margin * 2) / TH)
        ox = (self.width() - TW * s) / 2
        oy = ph + margin + (self.height() - ph - margin * 2 - TH * s) / 2
        p.save()
        sh = self.table.shake
        cx, cy, z = self.cam
        S = s * z                                       # カメラの寄り
        acx, acy = ox + TW * s / 2, oy + TH * s / 2
        p.translate(acx - cx * S + sh * 7 * math.sin(self.anim * 95),
                    acy - cy * S + sh * 4 * math.cos(self.anim * 70))
        p.scale(S, S)
        T = self.table
        if isinstance(T, EraTable):
            self.draw_era(p, th, T)
        else:
            self.draw_modern(p, th, T)
        self.draw_lights_fx(p, th, T)
        if self.map_mode:                                # 通り道の地図
            if self.map_mode == 2:
                p.fillRect(QRectF(-3000, -3000, 7000, 7000), QColor(0, 0, 0))
            else:
                p.fillRect(QRectF(-3000, -3000, 7000, 7000), QColor(0, 0, 0, 150))
            p.setCompositionMode(QPainter.CompositionMode_Plus)
            for _ in range(2):
                p.drawImage(QRectF(0, 0, TW, TH), self.map_img)
            p.setCompositionMode(QPainter.CompositionMode_SourceOver)
        self.draw_season(p)
        p.restore()
        if self.cam[2] > 1.01:                           # 寄っているときは、表示器の所を隠す
            p.fillRect(QRectF(0, 0, self.width(), oy - 4), C(th["bg"]))
        self.draw_panel(p, th, ox, oy - ph - 6, TW * s, ph)
        if self.map_mode:
            p.setPen(QColor(200, 210, 255))
            p.setFont(QFont("Sans", 10))
            mm = int(self.map_time)
            p.drawText(QRectF(ox, oy + 4, TW * s - 8, 20), Qt.AlignRight,
                       f"通り道の地図  {mm // 3600}時間{mm // 60 % 60}分{mm % 60}秒")
        if self.replay:                                  # リプレイ中のしるし
            p.fillRect(QRectF(ox, oy, TW * s, TH * s), QColor(255, 200, 120, 22))
            p.setPen(QPen(QColor(230, 40, 40), 3))
            p.setBrush(Qt.NoBrush)
            p.drawRect(QRectF(ox + 2, oy + 2, TW * s - 4, TH * s - 4))
            if int(self.anim * 2) % 2 == 0:
                p.setPen(Qt.NoPen)
                p.setBrush(QColor(230, 40, 40))
                p.drawEllipse(QPointF(ox + 22, oy + 24), 8, 8)
            f = QFont("Sans")
            f.setPixelSize(20)
            f.setBold(True)
            p.setFont(f)
            p.setPen(QColor(255, 255, 255))
            p.drawText(QPointF(ox + 38, oy + 31), "REPLAY  スロー再生")

        # 時計（眺めモード）
        if self.watch:
            p.setPen(C(th["text"], 150))
            f = QFont("Sans")
            f.setPixelSize(max(28, int(self.height() * 0.07)))
            p.setFont(f)
            side = ox - margin
            if side > self.height() * 0.2:
                rect = QRectF(0, self.height() * 0.08, ox, self.height() * 0.1)
            else:
                rect = QRectF(0, 10, self.width(), self.height() * 0.08)
            p.drawText(rect, Qt.AlignCenter, QTime.currentTime().toString("HH:mm"))
            p.end()
            return

        p.setPen(C(th["text"]))
        p.setFont(QFont("Sans", 10))
        snd = "音 " + ("あり" if self.sound_on else "なし")
        if not self.sound.ok:
            snd = "音 使えません"
        cam = {"full": "全体", "follow": "追いかけ", "auto": "自動"}[self.cam_mode]
        name = ERA_NAMES[T.era] if isinstance(T, EraTable) else \
            f"No.{T.layout + 1} {LAYOUTS[T.layout]['name']}"
        if self.child:
            p.setPen(C(th["text"]))
            p.setFont(QFont("Sans", 9))
            p.drawText(QRectF(0, self.height() - 18, self.width(), 16), Qt.AlignCenter, name)
            p.end()
            return
        info = (f"{name}   "
                f"ボール {len(T.balls)}   ヒット {T.hits}   速さ {self.speed:g}倍   "
                f"{THEMES[self.theme_key]['name']}   {snd}   カメラ {cam}   "
                f"リプレイ {'あり' if self.replay_on else 'なし'}")
        if self.paused:
            info += "   一時停止中"
        p.drawText(12, self.height() - 12, info)
        if self.help_time > 0:
            p.setPen(QColor(235, 235, 240))
            p.setFont(QFont("Sans", 11))
            lines = ["スペース: ボール追加　T: 軌跡　＋/−: 速さ　D: デザイン",
                     "S: 音　W: 眺めモード　P: 一時停止　R: やり直し",
                     "C: カメラ　Y: リプレイ　M: 通り道の地図　G: 地図を保存",
                     "N: 次の台　B: ボールの雨　H: 時代（今・1931・1960年代・1980年代）",
                     "A: ゲームセンター（台を並べる）　K: 季節",
                     "F11: 全画面　Esc: 終了"]
            p.fillRect(QRectF(4, 4, 490, 140), QColor(0, 0, 0, 140))
            for i, t in enumerate(lines):
                p.drawText(12, 24 + i * 22, t)
        if self.msg_time > 0:
            p.setPen(QColor(255, 255, 255))
            f = QFont("Sans")
            f.setPixelSize(22)
            p.setFont(f)
            p.drawText(QRectF(0, self.height() * 0.45, self.width(), 40),
                       Qt.AlignCenter, self.msg)
        p.end()

    # ---- 歴史の台を描く ----
    def draw_era(self, p, th, T):
        path = QPainterPath()
        path.moveTo(0, TH)
        path.lineTo(0, TW / 2)
        path.arcTo(0, 0, TW, TW, 180, -180)
        path.lineTo(TW, TH)
        path.closeSubpath()
        if T.era == 1:
            self.draw_bagatelle(p, T, path)
        elif T.era == 2:
            self.draw_em(p, T, path)
        else:
            self.draw_ss(p, T, path)
        # 軌跡とボール（共通）
        if self.trail:
            for b in T.balls:
                pts = b.trail
                for i in range(1, len(pts)):
                    a = int(150 * i / len(pts))
                    p.setPen(QPen(QColor(255, 240, 200, a), 3, Qt.SolidLine, Qt.RoundCap))
                    p.drawLine(QPointF(*pts[i - 1]), QPointF(*pts[i]))
        for b in T.balls:
            self.draw_ball(p, b.x, b.y, 0)

    def era_grain(self):
        """木目（一度だけ作っておく）"""
        if not hasattr(self, "_grain"):
            r = random.Random(31)
            lines = []
            for i in range(70):
                x0 = r.uniform(-20, TW + 20)
                amp, ph, fr = r.uniform(2, 9), r.uniform(0, 6.3), r.uniform(0.004, 0.012)
                pts = [QPointF(x0 + amp * math.sin(y * fr + ph) + 3 * math.sin(y * 0.05 + i), y)
                       for y in range(0, int(TH) + 20, 20)]
                lines.append((QPolygonF(pts), r.randint(25, 70)))
            self._grain = lines
        return self._grain

    def draw_bagatelle(self, p, T, path):
        g = QRadialGradient(TW / 2, TH * 0.45, TH * 0.75)
        g.setColorAt(0.0, QColor(176, 112, 58))
        g.setColorAt(1.0, QColor(110, 62, 28))
        p.fillPath(path, QBrush(g))
        p.save()
        p.setClipPath(path)
        for poly, a in self.era_grain():
            p.setPen(QPen(QColor(70, 35, 12, a), 1.6))
            p.drawPolyline(poly)
        # 手描きの飾り：題字と星
        f = QFont("Serif")
        f.setPixelSize(34)
        f.setItalic(True)
        p.setFont(f)
        p.setPen(QColor(240, 210, 140, 200))
        p.drawText(QRectF(0, 95, LANE_X, 50), Qt.AlignCenter, "Bagatelle")
        f.setPixelSize(18)
        f.setItalic(False)
        p.setFont(f)
        p.drawText(QRectF(0, 140, LANE_X, 30), Qt.AlignCenter, "~ 1931 ~")
        for (sx, sy) in [(60, 280), (410, 280), (237, 520), (60, 690), (410, 690)]:
            star = QPainterPath()
            for k in range(10):
                rr = 12 if k % 2 == 0 else 5
                a = -math.pi / 2 + k * math.pi / 5
                q = QPointF(sx + rr * math.cos(a), sy + rr * math.sin(a))
                star.moveTo(q) if k == 0 else star.lineTo(q)
            star.closeSubpath()
            p.fillPath(star, QColor(235, 200, 120, 130))
        p.restore()
        # 穴（点数の輪）
        cols = {50: (90, 140, 200), 100: (60, 150, 90), 200: (200, 120, 60),
                500: (190, 60, 60), 1000: (220, 180, 60)}
        f = QFont("Serif")
        f.setPixelSize(15)
        f.setBold(True)
        p.setFont(f)
        for (x, y, val, ball) in T.pockets:
            p.setPen(Qt.NoPen)
            p.setBrush(C(cols.get(val, (200, 200, 200)), 200))
            p.drawEllipse(QPointF(x, y), 34, 34)
            p.setBrush(QColor(40, 20, 8))
            p.drawEllipse(QPointF(x, y), 14, 14)
            p.setPen(QColor(255, 245, 220))
            p.drawText(QRectF(x - 30, y - 34, 60, 18), Qt.AlignCenter, str(val))
            if len(ball) > 1:
                p.drawText(QRectF(x - 30, y + 14, 60, 18), Qt.AlignCenter, f"×{len(ball)}")
        # 壁（木のふち）
        for (ax, ay, bx, by, rad, rest) in T.walls:
            p.setPen(QPen(QColor(70, 38, 14), rad * 2 + 4, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
            p.setPen(QPen(QColor(190, 140, 70), 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
        # 真鍮の釘
        for c in T.circles:
            lit = c[5] > 0
            p.setPen(Qt.NoPen)
            p.setBrush(QColor(255, 250, 200) if lit else QColor(214, 170, 70))
            p.drawEllipse(QPointF(c[0], c[1]), 3.2, 3.2)
            p.setBrush(QColor(255, 255, 230, 200))
            p.drawEllipse(QPointF(c[0] - 0.9, c[1] - 0.9), 1.1, 1.1)

    def lamp_v(self, T, name):
        return T.lamps.get(name, (0.0, False))[0]

    def bulb(self, p, x, y, r, v, col=(255, 196, 90)):
        """電球のランプ（明るさ v は 0〜1）"""
        if v > 0.02:
            g = QRadialGradient(x, y, r * 2.6)
            g.setColorAt(0.0, C(col, int(170 * v)))
            g.setColorAt(1.0, C(col, 0))
            p.setPen(Qt.NoPen)
            p.setBrush(QBrush(g))
            p.drawEllipse(QPointF(x, y), r * 2.6, r * 2.6)
        base = QColor(110, 80, 50)
        lit = QColor(col[0], col[1], col[2])
        mix = QColor(int(base.red() + (lit.red() - base.red()) * v),
                     int(base.green() + (lit.green() - base.green()) * v),
                     int(base.blue() + (lit.blue() - base.blue()) * v))
        p.setPen(QPen(QColor(60, 40, 20), 1.2))
        p.setBrush(mix)
        p.drawEllipse(QPointF(x, y), r, r)

    def draw_em(self, p, T, path):
        p.fillPath(path, QColor(238, 228, 200))
        p.save()
        p.setClipPath(path)
        # 1960年代ふうの絵：大きな丸、星、しま
        p.setPen(Qt.NoPen)
        for (x, y, r, col) in [(80, 250, 90, (120, 190, 220)), (420, 520, 110, (240, 170, 120)),
                               (120, 640, 80, (240, 220, 120)), (330, 840, 70, (160, 210, 150)),
                               (237, 330, 140, (240, 200, 210))]:
            p.setBrush(C(col, 150))
            p.drawEllipse(QPointF(x, y), r, r)
        for i in range(7):
            p.setBrush(QColor(200, 80, 70, 60) if i % 2 == 0 else QColor(60, 120, 180, 60))
            p.drawRect(QRectF(0, 890 + i * 12, LANE_X, 6))
        for (sx, sy, rr) in [(60, 150, 16), (410, 160, 14), (237, 560, 18), (420, 760, 12)]:
            star = QPainterPath()
            for k in range(10):
                r2 = rr if k % 2 == 0 else rr * 0.42
                a = -math.pi / 2 + k * math.pi / 5
                q = QPointF(sx + r2 * math.cos(a), sy + r2 * math.sin(a))
                star.moveTo(q) if k == 0 else star.lineTo(q)
            star.closeSubpath()
            p.fillPath(star, QColor(220, 60, 50, 170))
        f = QFont("Sans")
        f.setPixelSize(30)
        f.setBold(True)
        f.setItalic(True)
        p.setFont(f)
        p.setPen(QColor(200, 60, 60, 170))
        p.drawText(QRectF(0, 64, LANE_X, 40), Qt.AlignCenter, "SPACE AGE 1960")
        p.restore()
        # ランプ
        for i, ln in enumerate(T.lanes):
            self.bulb(p, ln[0], 232, 8, 1.0 if ln[1] or ln[2] > 0 else 0.0)
        self.bulb(p, 237, 500, 9, self.lamp_v(T, "pops"), (255, 120, 90))
        self.bulb(p, 237, 650, 10, self.lamp_v(T, "special"), (255, 90, 90))
        for t in T.targets:
            x = t[0] + (22 if t[0] < TW / 2 else -22)
            self.bulb(p, x, (t[1] + t[3]) / 2, 6, 1.0 if t[5] else 0.0)
        # 壁（クロームのレール）
        for (ax, ay, bx, by, rad, rest) in T.walls:
            p.setPen(QPen(QColor(150, 150, 160), rad * 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
            p.setPen(QPen(QColor(235, 235, 245), 1.5, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
        for k in T.kickers:                                # 白いゴムと赤い帯
            p.setPen(QPen(QColor(250, 250, 250), 11, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(k[0], k[1]), QPointF(k[2], k[3]))
            p.setPen(QPen(QColor(255, 230, 120) if k[4] > 0 else QColor(210, 50, 50), 4))
            p.drawLine(QPointF(k[0], k[1]), QPointF(k[2], k[3]))
        for t in T.targets:
            p.setPen(QPen(QColor(255, 255, 160) if t[4] > 0 else QColor(240, 190, 40), 9,
                          Qt.SolidLine, Qt.FlatCap))
            p.drawLine(QPointF(t[0], t[1]), QPointF(t[2], t[3]))
        sc = T.saucer
        p.setPen(QPen(QColor(170, 170, 180), 3))
        p.setBrush(QColor(30, 30, 30))
        p.drawEllipse(QPointF(sc["x"], sc["y"]), 16, 16)
        f = QFont("Sans")
        f.setPixelSize(11)
        f.setBold(True)
        for c in T.circles:
            x, y, r = c[0], c[1], c[2]
            if c[4] == "pop":                              # ポップバンパー（赤いかさ）
                lit = c[5] > 0 or self.lamp_v(T, "pops") > 0.5
                p.setPen(QPen(QColor(250, 250, 250), 4))
                p.setBrush(QColor(255, 120, 100) if lit else QColor(200, 40, 40))
                p.drawEllipse(QPointF(x, y), r, r)
                p.setBrush(QColor(255, 240, 200) if c[5] > 0 else QColor(250, 245, 235))
                p.drawEllipse(QPointF(x, y), r * 0.55, r * 0.55)
                p.setFont(f)
                p.setPen(QColor(180, 30, 30))
                p.drawText(QRectF(x - 20, y - 8, 40, 16), Qt.AlignCenter,
                           "100" if self.lamp_v(T, "pops") > 0.5 else "10")
            else:                                          # ゴムのポスト
                p.setPen(QPen(QColor(60, 60, 60), 1.5))
                p.setBrush(QColor(250, 250, 250))
                p.drawEllipse(QPointF(x, y), r, r)
        for fl in T.flippers:                              # 白いフリッパーに赤いゴム
            ax, ay = fl.point(0)
            bx, by = fl.point(1)
            p.setPen(QPen(QColor(200, 40, 40), fl.r0 * 2 + 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
            p.setPen(QPen(QColor(250, 250, 245), fl.r0 * 2 - 4, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))

    # ---- 1980年代 電子式を描く ----
    def draw_ss(self, p, T, path):
        g = QRadialGradient(TW / 2, 300, TH)
        g.setColorAt(0.0, QColor(46, 18, 70))
        g.setColorAt(1.0, QColor(8, 4, 22))
        p.fillPath(path, QBrush(g))
        p.save()
        p.setClipPath(path)
        # 沈む太陽（しま模様）と、遠くへのびる格子
        sun = QRadialGradient(237, 300, 95)
        sun.setColorAt(0.0, QColor(255, 220, 90))
        sun.setColorAt(1.0, QColor(255, 60, 140))
        p.setPen(Qt.NoPen)
        p.setBrush(QBrush(sun))
        p.drawEllipse(QPointF(237, 300), 95, 95)
        for i in range(6):
            p.fillRect(QRectF(130, 318 + i * 13, 220, 4 + i), QColor(30, 10, 50))
        p.fillRect(QRectF(0, 395, TW, 600), QColor(20, 6, 40))
        for (x0, h) in [(20, 40), (60, 70), (95, 30), (130, 55), (330, 60), (365, 35), (400, 80),
                        (440, 45)]:
            p.fillRect(QRectF(x0, 395 - h, 30, h), QColor(14, 6, 30))
            for wy in range(int(395 - h) + 6, 392, 10):
                if (wy + x0) % 3:
                    p.fillRect(QRectF(x0 + 6, wy, 4, 3), QColor(255, 210, 120, 150))
        p.setPen(QPen(QColor(255, 60, 200, 110), 1.5))
        for k in range(-10, 11):
            p.drawLine(QPointF(237 + k * 6, 395), QPointF(237 + k * 70, 1100))
        y = 400.0
        step = 6.0
        while y < 1100:
            p.drawLine(QPointF(0, y), QPointF(TW, y))
            step *= 1.18
            y += step
        f = QFont("Sans")
        f.setPixelSize(32)
        f.setBold(True)
        f.setItalic(True)
        p.setFont(f)
        p.setPen(QColor(80, 240, 255))
        p.drawText(QRectF(0, 90, LANE_X, 40), Qt.AlignCenter, "NEON CITY")
        f.setPixelSize(16)
        p.setFont(f)
        p.setPen(QColor(255, 120, 220))
        p.drawText(QRectF(0, 128, LANE_X, 24), Qt.AlignCenter, "1982")
        p.restore()
        attract = T.game_over > 0
        ch = int(self.anim * 12)
        # 差し込みランプ（四角・矢印）
        def ins(x, y, on, col, shape="round", r=7):
            if attract:
                on = (int(x / 30 + y / 40) + ch) % 5 == 0
            path2 = QPainterPath()
            if shape == "arrow":
                path2.moveTo(x - 12, y + 8)
                path2.lineTo(x, y - 8)
                path2.lineTo(x + 12, y + 8)
                path2.lineTo(x, y + 2)
                path2.closeSubpath()
            else:
                path2.addEllipse(QPointF(x, y), r, r)
            if on:
                p.setPen(Qt.NoPen)
                p.setBrush(C(col, 80))
                p.drawEllipse(QPointF(x, y), r * 2.2, r * 2.2)
                p.fillPath(path2, C(col))
            else:
                p.fillPath(path2, C(col, 55))
        for ln in T.lanes:
            ins(ln[0], 232, ln[1] or ln[2] > 0, (80, 240, 255))
        for i in range(10):                                # ボーナスのはしご
            ins(152 + i * 19, 872, self.lamp_v(T, f"bonus{i + 1}") > 0.5, (255, 200, 60), r=6)
        for j, m in enumerate(range(2, 6)):
            ins(182 + j * 37, 900, self.lamp_v(T, f"x{m}") > 0.5, (255, 80, 160), r=8)
        for k in range(3):
            ins(229, 575 + k * 18, T.lock_lit and (ch + k) % 3 == 0, (80, 255, 140), "arrow")
        for k in range(3):
            ins(446, 690 - k * 20, T.spin_lit and (ch + k) % 3 == 0, (255, 140, 60), "arrow")
        ins(237, 680, T.lock_lit, (80, 255, 140), r=9)
        # 壁（ネオンのふち）
        for (ax, ay, bx, by, rad, rest) in T.walls:
            p.setPen(QPen(QColor(60, 200, 255, 90), rad * 2 + 5, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
            p.setPen(QPen(QColor(200, 240, 255), 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
        for k in T.kickers:
            p.setPen(QPen(QColor(255, 240, 120) if k[4] > 0 else QColor(255, 60, 160), 10,
                          Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(k[0], k[1]), QPointF(k[2], k[3]))
        for bank in T.dbanks:                              # ドロップターゲット
            for t in bank["t"]:
                if t[4]:
                    p.setPen(QPen(QColor(80, 60, 100), 3))
                else:
                    p.setPen(QPen(QColor(255, 220, 60), 8, Qt.SolidLine, Qt.FlatCap))
                p.drawLine(QPointF(t[0], t[1]), QPointF(t[2], t[3]))
        for spn in T.spinners:                             # スピナー
            hw = (spn["x2"] - spn["x1"]) / 2
            hh = 2 + 9 * abs(math.cos(spn["angle"]))
            p.setPen(QPen(QColor(40, 40, 40), 1))
            p.setBrush(QColor(255, 160, 80) if T.spin_lit else QColor(220, 225, 235))
            p.drawRect(QRectF(spn["x1"] + 2, spn["y"] - hh / 2, hw * 2 - 4, hh))
        sc = T.saucer
        p.setPen(QPen(QColor(80, 255, 140) if T.lock_lit else QColor(150, 150, 170), 3))
        p.setBrush(QColor(0, 0, 0))
        p.drawEllipse(QPointF(sc["x"], sc["y"]), 16, 16)
        for c in T.circles:
            x, y, r = c[0], c[1], c[2]
            if c[4] == "pop":
                lit = c[5] > 0
                p.setPen(QPen(QColor(255, 255, 255) if lit else QColor(120, 220, 255), 3))
                p.setBrush(QColor(255, 80, 200) if lit else QColor(40, 40, 90))
                p.drawEllipse(QPointF(x, y), r, r)
                g2 = QRadialGradient(x - 5, y - 5, r * 0.7)
                g2.setColorAt(0.0, QColor(255, 255, 255))
                g2.setColorAt(1.0, QColor(150, 160, 190))
                p.setBrush(QBrush(g2))
                p.setPen(Qt.NoPen)
                p.drawEllipse(QPointF(x, y), r * 0.55, r * 0.55)
            else:
                p.setPen(QPen(QColor(255, 80, 200), 2))
                p.setBrush(QColor(250, 250, 250))
                p.drawEllipse(QPointF(x, y), r, r)
        for fl in T.flippers:
            ax, ay = fl.point(0)
            bx, by = fl.point(1)
            p.setPen(QPen(QColor(250, 250, 250), fl.r0 * 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
            p.setPen(QPen(QColor(255, 60, 160), fl.r0 * 2 - 5, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))

    # ---- 7セグメントの数字 ----
    def seg7(self, p, x, y, w, h, ch, col):
        segs = {"0": "abcdef", "1": "bc", "2": "abdeg", "3": "abcdg", "4": "bcfg", "5": "acdfg",
                "6": "acdefg", "7": "abc", "8": "abcdefg", "9": "abcdfg", " ": "", "-": "g"}
        on = segs.get(ch, "")
        t = max(2.0, w * 0.16)
        sk = w * 0.12                                      # すこし斜めにする
        def P_(px, py):
            return QPointF(x + px + sk * (1 - py / h), y + py)
        pos = {
            "a": [(t, 0), (w - t, 0), (w - 2 * t, t), (2 * t, t)],
            "d": [(2 * t, h - t), (w - 2 * t, h - t), (w - t, h), (t, h)],
            "g": [(t, h / 2), (2 * t, h / 2 - t / 2), (w - 2 * t, h / 2 - t / 2), (w - t, h / 2),
                  (w - 2 * t, h / 2 + t / 2), (2 * t, h / 2 + t / 2)],
            "f": [(0, t), (t, 2 * t), (t, h / 2 - t), (0, h / 2 - t / 2)],
            "b": [(w, t), (w, h / 2 - t / 2), (w - t, h / 2 - t), (w - t, 2 * t)],
            "e": [(0, h / 2 + t / 2), (t, h / 2 + t), (t, h - 2 * t), (0, h - t)],
            "c": [(w, h / 2 + t / 2), (w, h - t), (w - t, h - 2 * t), (w - t, h / 2 + t)],
        }
        p.setPen(Qt.NoPen)
        for name, pts in pos.items():
            poly = QPolygonF([P_(a, b) for a, b in pts])
            p.setBrush(C(col) if name in on else C(col, 22))
            p.drawPolygon(poly)

    def draw_ss_panel(self, p, x, y, w, h):
        T = self.table
        p.setPen(QPen(QColor(60, 60, 70), 2))
        p.setBrush(QColor(5, 5, 8))
        p.drawRoundedRect(QRectF(x, y, w, h), 6, 6)
        col = (255, 90, 40)
        if T.msg_t > 0 and int(self.anim * 6) % 2 == 0 and T.msg:
            f = QFont("Sans")
            f.setPixelSize(int(h * 0.5))
            f.setBold(True)
            p.setFont(f)
            p.setPen(C(col))
            p.drawText(QRectF(x, y, w * 0.72, h), Qt.AlignCenter, T.msg)
        else:
            sc = T.score if not T.counting else T.score
            txt = f"{sc:7d}"[-7:]
            dw = min(h * 0.42, w * 0.075)
            for i, ch in enumerate(txt):
                self.seg7(p, x + 10 + i * dw * 1.3, y + h * 0.14, dw, h * 0.72, ch, col)
        # 小さな表示：ボール・ボーナス
        sx = x + w * 0.74
        sw = h * 0.2
        f2 = QFont("Sans")
        f2.setPixelSize(max(9, int(h * 0.18)))
        f2.setBold(True)
        p.setFont(f2)
        p.setPen(C(col, 200))
        p.drawText(QPointF(sx, y + h * 0.3), "BALL")
        p.drawText(QPointF(sx, y + h * 0.78), "BONUS")
        self.seg7(p, sx + h * 0.55, y + h * 0.1, sw, h * 0.32, str(T.ball_no), col)
        btxt = f"{T.bonus:2d}"
        for i, ch in enumerate(btxt):
            self.seg7(p, sx + h * 0.72 + i * sw * 1.3, y + h * 0.56, sw, h * 0.32, ch, col)
        p.setPen(C(col, 220))
        p.drawText(QPointF(sx + h * 0.72 + sw * 2.8, y + h * 0.82), f"×{T.mult}")

    # ---- 歴史の台の表示（得点の窓） ----
    def draw_era_panel(self, p, x, y, w, h):
        T = self.table
        if T.era == 3:
            self.draw_ss_panel(p, x, y, w, h)
            return
        if T.era == 1:                                     # 木の札
            p.setPen(QPen(QColor(70, 38, 14), 3))
            p.setBrush(QColor(150, 95, 45))
            p.drawRoundedRect(QRectF(x, y, w, h), 6, 6)
            f = QFont("Serif")
            f.setPixelSize(int(h * 0.42))
            f.setBold(True)
            p.setFont(f)
            p.setPen(QColor(255, 235, 180))
            msg = T.msg if T.msg_t > 0 else f"Round {T.rounds}   ·   {T.score:,}"
            p.drawText(QRectF(x + 10, y, w - 20, h), Qt.AlignVCenter | Qt.AlignLeft, msg)
            f.setPixelSize(int(h * 0.3))
            p.setFont(f)
            p.drawText(QRectF(x + 10, y, w - 20, h), Qt.AlignVCenter | Qt.AlignRight,
                       f"{min(T.launched, 10)}/10")
            return
        # EM：裏のガラスと、数字の書かれたドラム（スコアリール）
        p.setPen(QPen(QColor(120, 20, 20), 3))
        p.setBrush(QColor(25, 10, 30))
        p.drawRoundedRect(QRectF(x, y, w, h), 6, 6)
        digits = f"{T.score % 1000000:06d}"
        if not hasattr(self, "reels") or len(self.reels) != 6:
            self.reels = [0.0] * 6
        rw = min(h * 0.62, w * 0.075)
        rx0 = x + w * 0.27
        f = QFont("Sans")
        f.setPixelSize(int(h * 0.55))
        f.setBold(True)
        for i, ch in enumerate(digits):
            tgt = int(ch)
            cur = self.reels[i]
            diff = (tgt - cur) % 10
            if diff > 0.001:                               # ドラムがくるっと回る
                cur = (cur + min(diff, 0.35)) % 10
                self.reels[i] = cur
            rx = rx0 + i * rw * 1.1
            p.save()
            rect = QRectF(rx, y + h * 0.12, rw, h * 0.76)
            p.setClipRect(rect)
            p.fillRect(rect, QColor(240, 238, 230))
            p.setFont(f)
            p.setPen(QColor(20, 20, 20))
            base = int(cur)
            frac = cur - base
            for k in (0, 1):
                d = (base + k) % 10
                ty = rect.y() + (k - frac) * rect.height()
                p.drawText(QRectF(rect.x(), ty, rect.width(), rect.height()), Qt.AlignCenter, str(d))
            p.restore()
            p.setPen(QPen(QColor(80, 80, 80), 1))
            p.setBrush(Qt.NoBrush)
            p.drawRect(rect)
        # 小さなランプの文字
        f2 = QFont("Sans")
        f2.setPixelSize(max(9, int(h * 0.2)))
        f2.setBold(True)
        p.setFont(f2)
        def lamp_text(tx, ty, text, v):
            p.setPen(QColor(255, 200, 90) if v > 0.5 else QColor(90, 60, 50))
            p.drawText(QPointF(tx, ty), text)
        lamp_text(x + 8, y + h * 0.38, "BALL", 1.0)
        for i in range(1, 6):
            lamp_text(x + 8 + h * 0.62 + (i - 1) * h * 0.16, y + h * 0.38, str(i),
                      self.lamp_v(T, f"ball{i}"))
        lamp_text(x + 8, y + h * 0.8, "GAME OVER", self.lamp_v(T, "game_over"))
        mt = f"MATCH {T.match:02d}" if T.match is not None and self.lamp_v(T, "match") > 0.5 \
            else "MATCH"
        lamp_text(rx0 + rw * 6.7, y + h * 0.38, mt, self.lamp_v(T, "match"))
        lamp_text(rx0 + rw * 6.7, y + h * 0.8, f"CREDITS {T.credits}", 1.0)
        if T.msg_t > 0 and int(self.anim * 6) % 2 == 0:
            lamp_text(x + w * 0.5 - h * 0.6, y + h * 0.98, T.msg, 1.0)

    # ---- 今の台を描く ----
    def draw_modern(self, p, th, T):

        path = QPainterPath()
        path.moveTo(0, TH)
        path.lineTo(0, TW / 2)
        path.arcTo(0, 0, TW, TW, 180, -180)
        path.lineTo(TW, TH)
        path.closeSubpath()
        p.fillPath(path, C(th["field"]))
        p.setClipPath(path)

        if th["stars"]:
            p.setPen(Qt.NoPen)
            for (x, y, r, a) in self.stars:
                p.setBrush(QColor(255, 255, 255, a))
                p.drawEllipse(QPointF(x, y), r, r)

        p.setPen(QPen(C(th["deco"]), 3))
        p.setBrush(Qt.NoBrush)
        for r in (60, 110, 160):
            p.drawEllipse(QPointF(237, 640), r, r)
        if self.theme_key == "retro":
            p.setPen(Qt.NoPen)
            for i, (x, y) in enumerate([(120, 700), (354, 700), (237, 520), (150, 470), (324, 470)]):
                p.setBrush(C([(220, 90, 60), (60, 140, 200), (240, 190, 60)][i % 3], 170))
                p.drawEllipse(QPointF(x, y), 16, 16)
        p.setClipping(False)
        self.draw_grid(p, th, T)
        self.draw_inserts(p, th, T)
        self.draw_disc(p, th, T)
        self.draw_magnet(p, th, T)

        for (ax, ay, bx, by, rad, rest) in T.walls:
            p.setPen(QPen(C(th["wall"]), rad * 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))

        ax, ay, bx, by = T.gate
        p.setPen(QPen(C(th["wall"], 160), 3, Qt.SolidLine, Qt.RoundCap))
        p.drawLine(QPointF(ax, ay), QPointF(bx, by))
        sp_ = T.spinner
        hw = (sp_["x2"] - sp_["x1"]) / 2
        hh = 2 + 9 * abs(math.cos(sp_["angle"]))
        p.setPen(QPen(QColor(30, 30, 30), 1))
        p.setBrush(QColor(225, 228, 235))
        p.drawRect(QRectF(sp_["x1"] + 2, sp_["y"] - hh / 2, hw * 2 - 4, hh))
        sc = T.saucer
        p.setPen(QPen(C(th["wall"]), 3))
        p.setBrush(QColor(5, 5, 8))
        p.drawEllipse(QPointF(sc["x"], sc["y"]), 17, 17)
        self.draw_scoop(p, th, T)
        self.draw_bell(p, th, T)

        for k in T.kickers:
            col = C(th["lit"]) if k[4] > 0 else C(th["sling"])
            p.setPen(QPen(col, 10, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(k[0], k[1]), QPointF(k[2], k[3]))

        for d in T.drops:
            if d[3]:
                p.setPen(QPen(C(th["drop"], 60), 4, Qt.SolidLine, Qt.RoundCap))
            else:
                p.setPen(QPen(C(th["drop"]), 9, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(d[0], d[1]), QPointF(d[0], d[2]))

        blink = T.super_time > 0 and int(self.anim * 6) % 2 == 0
        for (x, y, r, fl) in T.bumpers:
            lit = fl > 0 or blink
            p.setPen(QPen(C(th["lit"]) if lit else C(th["bumper_ring"]), 4))
            p.setBrush(C(th["lit"]) if lit else C(th["bumper"]))
            p.drawEllipse(QPointF(x, y), r, r)
            p.setPen(Qt.NoPen)
            p.setBrush(QColor(255, 255, 255) if lit else C(th["bumper_cap"]))
            p.drawEllipse(QPointF(x, y), r * 0.45, r * 0.45)

        p.setPen(QPen(QColor(20, 20, 20), 2))
        p.setBrush(C(th["post"]))
        for (x, y, r) in T.posts:
            p.drawEllipse(QPointF(x, y), r, r)

        self.draw_toys(p, th, T)
        for f in T.flippers:
            if f.level != 0:
                continue
            ax, ay = f.point(0)
            bx, by = f.point(1)
            p.setPen(QPen(QColor(250, 250, 250), f.r0 * 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
            p.setPen(QPen(C(th["flipper"]), f.r0 * 2 - 6, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))

        if self.trail:
            for b in T.balls:
                if b.track is not None and b.track.hidden:
                    continue
                pts = b.trail
                for i in range(1, len(pts)):
                    a = int(180 * i / len(pts))
                    p.setPen(QPen(C(th["trail"], a), 4, Qt.SolidLine, Qt.RoundCap))
                    p.drawLine(QPointF(*pts[i - 1]), QPointF(*pts[i]))

        for b in T.balls:
            if b.ramp_s is not None or b.level != 0:
                continue
            if b is T.scoop["ball"]:
                # 穴の中のボールは沈んで、ドイーンに合わせて震える
                jig = 1.2 * math.sin(self.anim * 60) if T.scoop["pulse"] > 0.3 else 0
                g = QRadialGradient(b.x - 3 + jig, b.y - 3, BALL_R)
                g.setColorAt(0.0, QColor(150, 150, 160))
                g.setColorAt(1.0, QColor(20, 20, 25))
                p.setPen(Qt.NoPen)
                p.setBrush(QBrush(g))
                p.drawEllipse(QPointF(b.x + jig, b.y), BALL_R * 0.8, BALL_R * 0.8)
                continue
            p.setPen(Qt.NoPen)
            p.setBrush(QColor(0, 0, 0, 70))
            p.drawEllipse(QPointF(b.x + 3, b.y + 4), BALL_R, BALL_R)
            g = QRadialGradient(b.x - 4, b.y - 5, BALL_R * 1.4)
            g.setColorAt(0.0, QColor(255, 255, 255))
            g.setColorAt(0.5, QColor(185, 190, 200))
            g.setColorAt(1.0, QColor(70, 75, 85))
            p.setBrush(QBrush(g))
            p.drawEllipse(QPointF(b.x, b.y), BALL_R, BALL_R)
        self.draw_ramp(p, th, T)
        self.draw_upper(p, th, T)

    # ---- 得点パネル（昔のドットの表示器ふう） ----
    def draw_panel(self, p, th, x, y, w, h):
        if isinstance(self.table, EraTable):
            self.draw_era_panel(p, x, y, w, h)
            return
        p.setPen(QPen(C(th["dmd"], 90), 2))
        p.setBrush(QColor(14, 8, 4))
        p.drawRoundedRect(QRectF(x, y, w, h), 8, 8)
        f = QFont("Monospace")
        f.setStyleHint(QFont.TypeWriter)
        f.setBold(True)
        f.setPixelSize(int(h * 0.55))
        p.setFont(f)
        p.setPen(C(th["dmd"]))
        if self.table.msg_t > 0:
            msg = self.table.msg
            big = msg in ("JACKPOT", "MULTIBALL")
            pop = 1.0 + 0.45 * math.exp(-self.msg_age * 9)          # 飛び出すように
            f.setPixelSize(int(h * 0.55 * pop))
            p.setFont(f)
            if big:                                                # まわりの光
                hue = int(self.anim * 400) % 360
                p.setPen(QPen(QColor.fromHsv(hue, 255, 255), 3))
                p.setBrush(Qt.NoBrush)
                p.drawRoundedRect(QRectF(x + 2, y + 2, w - 4, h - 4), 7, 7)
                for i in range(10):
                    sx = x + w * ((i * 0.137 + self.anim * 0.6) % 1.0)
                    sy = y + h * (0.2 + 0.6 * ((i * 0.31) % 1.0))
                    p.setPen(Qt.NoPen)
                    p.setBrush(C(th["dmd"], 160))
                    p.drawEllipse(QPointF(sx, sy), 2, 2)
            p.setPen(C(th["dmd"]))
            if not big or int(self.anim * 8) % 4 != 0:
                p.drawText(QRectF(x, y, w, h), Qt.AlignCenter, msg)
            return
        p.drawText(QRectF(x + 12, y, w - 24, h), Qt.AlignVCenter | Qt.AlignRight,
                   f"{self.table.score:,}")
        f.setPixelSize(int(h * 0.32))
        p.setFont(f)
        label = "SUPER" if self.table.super_time > 0 and int(self.anim * 4) % 2 else ""
        p.drawText(QRectF(x + 12, y, w - 24, h), Qt.AlignVCenter | Qt.AlignLeft,
                   f"BALL {len(self.table.balls)}  {label}")

    # ---- 回転ディスク ----
    def draw_disc(self, p, th, T):
        dk = T.disc
        x, y, r = dk["x"], dk["y"], dk["r"]
        p.setPen(QPen(C(th["wall"]), 2))
        p.setBrush(C(th["deco"], 200))
        p.drawEllipse(QPointF(x, y), r, r)
        p.setPen(QPen(C(th["lit"], 170), 3, Qt.SolidLine, Qt.RoundCap))
        for i in range(6):
            a = dk["angle"] + i * math.pi / 3
            p.drawLine(QPointF(x + math.cos(a) * 8, y + math.sin(a) * 8),
                       QPointF(x + math.cos(a) * (r - 5), y + math.sin(a) * (r - 5)))
        p.setPen(Qt.NoPen)
        p.setBrush(C(th["wall"]))
        p.drawEllipse(QPointF(x, y), 6, 6)

    # ---- マグネット ----
    def draw_magnet(self, p, th, T):
        mg = T.magnet
        x, y = mg["x"], mg["y"]
        on = mg["on"] > 0 or mg["ball"] is not None
        if on:
            for i in range(3):
                ph = (self.anim * 1.5 + i / 3) % 1.0
                rr = 60 * (1 - ph) + 10
                p.setPen(QPen(QColor(120, 200, 255, int(200 * ph)), 2))
                p.setBrush(Qt.NoBrush)
                p.drawEllipse(QPointF(x, y), rr, rr)
        p.setPen(QPen(C(th["wall"]), 2))
        p.setBrush(QColor(120, 200, 255) if on and int(self.anim * 8) % 2 else C(th["deco"]))
        p.drawEllipse(QPointF(x, y), 13, 13)
        p.setPen(QPen(QColor(20, 20, 30), 2))
        p.drawLine(QPointF(x - 6, y), QPointF(x + 6, y))
        p.drawLine(QPointF(x, y - 6), QPointF(x, y + 6))

    # ---- ランプ（2階） ----
    def draw_ramp(self, p, th, T):
        rp = T.ramp
        pts = rp.pts
        left, right = [], []
        for i, (x, y) in enumerate(pts):
            s = rp.cum[i]
            tx, ty = rp.tangent(s)
            nx, ny = -ty, tx
            hh = rp.h(s)
            sx, sy = hh * 0.06, hh * 0.08       # 高いところほど影がずれる
            left.append(QPointF(x + nx * 18 - sx * 0, y + ny * 18))
            right.append(QPointF(x - nx * 18, y - ny * 18))
        # 影
        shadow = QPainterPath()
        shadow.moveTo(pts[0][0], pts[0][1])
        for i, (x, y) in enumerate(pts):
            hh = rp.h(rp.cum[i])
            shadow.lineTo(x + hh * 0.08, y + hh * 0.1)
        p.setPen(QPen(QColor(0, 0, 0, 70), 30, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
        p.setBrush(Qt.NoBrush)
        p.drawPath(shadow)
        # 透明なプラスチックの床
        band = QPainterPath()
        band.moveTo(pts[0][0], pts[0][1])
        for (x, y) in pts[1:]:
            band.lineTo(x, y)
        p.setPen(QPen(C(th["wall"], 55), 36, Qt.SolidLine, Qt.FlatCap, Qt.RoundJoin))
        p.drawPath(band)
        # 両側の柵（レール）
        for side in (left, right):
            path = QPainterPath()
            path.moveTo(side[0])
            for q in side[1:]:
                path.lineTo(q)
            p.setPen(QPen(C(th["wall"]), 3, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
            p.drawPath(path)
        # 入口
        ex, ey = pts[0]
        p.setPen(QPen(C(th["lit"]), 4, Qt.SolidLine, Qt.RoundCap))
        p.drawLine(left[0], right[0])
        # ランプの上のボール（高いほど大きく、影が離れる）
        for b in T.balls:
            if b.ramp_s is None or b.track is not T.ramp:
                continue
            hh = rp.h(b.ramp_s)
            sc = 1.0 + hh / 500.0
            p.setPen(Qt.NoPen)
            p.setBrush(QColor(0, 0, 0, 80))
            p.drawEllipse(QPointF(b.x + 3 + hh * 0.08, b.y + 4 + hh * 0.1), BALL_R, BALL_R)
            g = QRadialGradient(b.x - 4, b.y - 5, BALL_R * 1.4 * sc)
            g.setColorAt(0.0, QColor(255, 255, 255))
            g.setColorAt(0.5, QColor(185, 190, 200))
            g.setColorAt(1.0, QColor(70, 75, 85))
            p.setBrush(QBrush(g))
            p.drawEllipse(QPointF(b.x, b.y), BALL_R * sc, BALL_R * sc)

    # ---- 高い所のボール ----
    def draw_ball(self, p, x, y, hh):
        sc = 1.0 + hh / 500.0
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(0, 0, 0, 80))
        p.drawEllipse(QPointF(x + 3 + hh * 0.08, y + 4 + hh * 0.1), BALL_R, BALL_R)
        g = QRadialGradient(x - 4, y - 5, BALL_R * 1.4 * sc)
        g.setColorAt(0.0, QColor(255, 255, 255))
        g.setColorAt(0.5, QColor(185, 190, 200))
        g.setColorAt(1.0, QColor(70, 75, 85))
        p.setBrush(QBrush(g))
        p.drawEllipse(QPointF(x, y), BALL_R * sc, BALL_R * sc)

    # ---- 動くおもちゃ（下の台） ----
    def draw_toys(self, p, th, T):
        # 地下通路：ボールが通るときだけ光が流れる
        sub = T.subway
        busy = any(b.track is sub for b in T.balls)
        for i in range(10):
            s_ = sub.length * (i + 0.5) / 10
            x, y = sub.pos(s_)
            on = busy and int(self.anim * 14 - i) % 3 == 0
            self.light(p, th, x, y, 4, on, (255, 180, 60))
        # 渦巻きから地下を通る光の列
        vd = T.vdrop
        busy = any(b.track is vd for b in T.balls)
        for i in range(16):
            s_ = vd.length * (i + 0.5) / 16
            x, y = vd.pos(s_)
            on = busy and int(self.anim * 18 - i) % 4 == 0
            self.light(p, th, x, y, 3.5, on, (200, 120, 255))
        # 風車
        wm = T.windmill
        p.setPen(QPen(C(th["wall"]), 7, Qt.SolidLine, Qt.RoundCap))
        for i in range(3):
            a = wm["angle"] + i * 2 * math.pi / 3
            p.drawLine(QPointF(wm["x"], wm["y"]),
                       QPointF(wm["x"] + math.cos(a) * wm["len"], wm["y"] + math.sin(a) * wm["len"]))
        p.setPen(QPen(C(th["sling"]), 3, Qt.SolidLine, Qt.RoundCap))
        for i in range(3):
            a = wm["angle"] + i * 2 * math.pi / 3
            p.drawLine(QPointF(wm["x"] + math.cos(a) * 10, wm["y"] + math.sin(a) * 10),
                       QPointF(wm["x"] + math.cos(a) * (wm["len"] - 3),
                               wm["y"] + math.sin(a) * (wm["len"] - 3)))
        p.setPen(QPen(QColor(30, 30, 30), 1.5))
        p.setBrush(C(th["lit"]))
        p.drawEllipse(QPointF(wm["x"], wm["y"]), 7, 7)
        # ランプの扉（ちょうつがいで開け閉め）
        dr = T.door
        ang = (1.0 - dr["open"]) * 90.0
        p.save()
        p.translate(160, 550)
        p.rotate(-90 + ang)
        closed = dr["open"] < 0.6
        p.setPen(QPen(QColor(255, 80, 70) if closed else C(th["wall"]), 6, Qt.SolidLine, Qt.RoundCap))
        p.drawLine(QPointF(0, 0), QPointF(36, 0))
        p.restore()
        self.light(p, th, 205, 552, 4, closed and int(self.anim * 4) % 2 == 0, (255, 80, 70))
        # 左右に動く的
        mt = T.mtarget
        p.setPen(QPen(QColor(80, 80, 90), 2))
        p.drawLine(QPointF(mt["cx"] - 42, mt["y"] + 8),
                   QPointF(mt["cx"] + 42, mt["y"] + 8))         # 走るレール
        col = (255, 255, 150) if mt["lit"] > 0 else (255, 120, 40)
        p.setPen(QPen(C(col), 8, Qt.SolidLine, Qt.RoundCap))
        p.drawLine(QPointF(mt["x"] - 16, mt["y"]), QPointF(mt["x"] + 16, mt["y"]))

    # ---- 上の階：エレベーター・ワイヤーレール・ミニ台 ----
    def draw_track_shape(self, p, th, tr):
        pts = tr.pts
        # 影（高いほどずれる）
        sh = QPainterPath()
        for i, (x, y) in enumerate(pts):
            hh = tr.h(tr.cum[i])
            q = QPointF(x + hh * 0.08, y + hh * 0.1)
            sh.moveTo(q) if i == 0 else sh.lineTo(q)
        w = 34 if tr.kind == "tube" else 22
        p.setPen(QPen(QColor(0, 0, 0, 60), w, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
        p.setBrush(Qt.NoBrush)
        p.drawPath(sh)
        path = QPainterPath()
        path.moveTo(*pts[0])
        for (x, y) in pts[1:]:
            path.lineTo(x, y)
        if tr.kind == "tube":                           # ガラスの管
            p.setPen(QPen(QColor(180, 220, 255, 60), 34, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
            p.drawPath(path)
            p.setPen(QPen(QColor(220, 240, 255, 150), 2, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
            for off in (-15, 15):
                side = QPainterPath()
                for i, (x, y) in enumerate(pts):
                    tx, ty = tr.tangent(tr.cum[i])
                    q = QPointF(x - ty * off, y + tx * off)
                    side.moveTo(q) if i == 0 else side.lineTo(q)
                p.drawPath(side)
            p.setPen(QPen(QColor(255, 255, 255, 90), 4, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
            hl = QPainterPath()
            for i, (x, y) in enumerate(pts):
                tx, ty = tr.tangent(tr.cum[i])
                q = QPointF(x + ty * 8, y - tx * 8)
                hl.moveTo(q) if i == 0 else hl.lineTo(q)
            p.drawPath(hl)
        else:                                           # 針金のレール（2本＋横木）
            for off in (-9, 9):
                side = QPainterPath()
                for i, (x, y) in enumerate(pts):
                    tx, ty = tr.tangent(tr.cum[i])
                    q = QPointF(x - ty * off, y + tx * off)
                    side.moveTo(q) if i == 0 else side.lineTo(q)
                p.setPen(QPen(QColor(215, 220, 230), 2.5, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
                p.drawPath(side)
            p.setPen(QPen(QColor(160, 165, 175), 1.5))
            s_ = 0.0
            while s_ < tr.length:
                x, y = tr.pos(s_)
                tx, ty = tr.tangent(s_)
                p.drawLine(QPointF(x - ty * 11, y + tx * 11), QPointF(x + ty * 11, y - tx * 11))
                s_ += 22.0

    def draw_mini(self, p, th, T):
        z = MINI_Z
        ox, oy = z * 0.08, z * 0.1
        shape = QPainterPath()
        shape.moveTo(290, 262)
        shape.lineTo(290, 110)
        shape.lineTo(320, 80)
        shape.lineTo(410, 80)
        shape.lineTo(440, 110)
        shape.lineTo(440, 262)
        shape.closeSubpath()
        p.setPen(Qt.NoPen)
        p.fillPath(shape.translated(ox, oy), QColor(0, 0, 0, 90))        # 影
        p.fillPath(shape, QColor(20, 30, 60, 225))
        p.setPen(QPen(QColor(120, 200, 255, 120), 1))
        for i in range(1, 6):                                            # 方眼の飾り
            p.drawLine(QPointF(290 + i * 25, 85), QPointF(290 + i * 25, 258))
        for (ax, ay, bx, by, rad, rest) in T.mini_walls:
            p.setPen(QPen(QColor(200, 210, 230), rad * 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
        cup = T.mini_cup
        for i in range(2):                                               # ロックのランプ
            self.light(p, th, 351 + i * 28, 205, 5, T.locks > i, (255, 90, 200))
        p.setPen(QPen(QColor(200, 210, 230), 2))
        p.setBrush(QColor(0, 0, 0))
        p.drawEllipse(QPointF(cup["x"], cup["y"]), 14, 14)
        for (x, y, r, fl) in T.mini_bumpers:
            lit = fl > 0
            p.setPen(QPen(QColor(255, 255, 255) if lit else QColor(255, 120, 220), 3))
            p.setBrush(QColor(255, 220, 120) if lit else QColor(140, 40, 120))
            p.drawEllipse(QPointF(x, y), r, r)
        for f in T.flippers:
            if f.level != 1:
                continue
            ax, ay = f.point(0)
            bx, by = f.point(1)
            p.setPen(QPen(QColor(250, 250, 250), f.r0 * 2, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))
            p.setPen(QPen(QColor(80, 200, 255), f.r0 * 2 - 4, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(ax, ay), QPointF(bx, by))

    def draw_vortex(self, p, th, T):
        V = T.vx_
        x, y, R = V["x"], V["y"], V["R"]
        z = 135
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(0, 0, 0, 90))
        p.drawEllipse(QPointF(x + z * 0.08, y + z * 0.1), R + 6, R + 6)
        g = QRadialGradient(x, y, R + 6)
        g.setColorAt(0.0, QColor(5, 0, 15))
        g.setColorAt(0.35, QColor(60, 20, 110))
        g.setColorAt(1.0, QColor(150, 110, 230))
        p.setBrush(QBrush(g))
        p.drawEllipse(QPointF(x, y), R + 6, R + 6)
        for k in range(5):                                # 回るうずの腕
            path = QPainterPath()
            for i in range(30):
                r = R - i * (R - 6) / 29
                a = V["spin"] + k * 2 * math.pi / 5 + (R - r) * 0.09
                q = QPointF(x + r * math.cos(a), y + r * math.sin(a))
                path.moveTo(q) if i == 0 else path.lineTo(q)
            p.setPen(QPen(QColor(220, 180, 255, 150), 2, Qt.SolidLine, Qt.RoundCap))
            p.setBrush(Qt.NoBrush)
            p.drawPath(path)
        lit = T.vortex_lit and int(self.anim * 4) % 2 == 0
        p.setPen(QPen(QColor(255, 220, 120) if lit else QColor(210, 215, 230), 4))
        p.drawEllipse(QPointF(x, y), R + 5, R + 5)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(0, 0, 0))
        p.drawEllipse(QPointF(x, y), 10, 10)

    def draw_upper(self, p, th, T):
        self.draw_track_shape(p, th, T.elevator)
        self.draw_mini(p, th, T)
        self.draw_track_shape(p, th, T.corkscrew)
        self.draw_track_shape(p, th, T.vfeed)
        self.draw_vortex(p, th, T)
        # 高い所にあるボールを、低い順に描く
        ups = []
        V = T.vx_
        for b in T.balls:
            if b.vortex is not None:
                ups.append((135 - 45 * (1 - b.vortex[0] / V["R"]), b))
        for b in T.balls:
            if b.level == 1:
                ups.append((MINI_Z, b))
            elif b.ramp_s is not None and b.track is not None and b.track is not T.ramp \
                    and not b.track.hidden:
                ups.append((b.track.h(b.ramp_s), b))
        for hh, b in sorted(ups, key=lambda u: u[0]):
            if b.track is T.elevator:                      # エレベーターのかご
                p.setPen(QPen(QColor(255, 200, 80), 3))
                p.setBrush(Qt.NoBrush)
                p.drawEllipse(QPointF(b.x, b.y), BALL_R * 1.5, BALL_R * 1.5)
            self.draw_ball(p, b.x, b.y, hh)

    # ---- 小さな穴 ----
    def draw_scoop(self, p, th, T):
        sq = T.scoop
        x, y = sq["x"], sq["y"]
        if sq["ball"] is not None:
            k = max(0.0, sq["pulse"]) / 0.6          # ドイーンのたびに広がる光
            r = 16 + 22 * (1 - k)
            p.setPen(QPen(C(th["lit"], int(220 * k)), 3))
            p.setBrush(Qt.NoBrush)
            p.drawEllipse(QPointF(x, y), r, r)
        p.setPen(QPen(C(th["wall"]), 2.5))
        p.setBrush(QColor(0, 0, 0))
        p.drawEllipse(QPointF(x, y), 15, 15)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(255, 255, 255, 25))
        p.drawEllipse(QPointF(x - 3, y - 4), 8, 6)

    # ---- 鐘 ----
    def draw_bell(self, p, th, T):
        bl = T.bell
        x, y, r = bl["x"], bl["y"], bl["r"]
        if bl["ring"] > 0:                          # 鳴っている間の音の輪
            for i in range(3):
                ph = (1.2 - bl["ring"]) * 1.5 + i * 0.33
                ph = ph - int(ph)
                p.setPen(QPen(QColor(255, 220, 120, int(160 * (1 - ph) * bl["ring"])), 2))
                p.setBrush(Qt.NoBrush)
                p.drawEllipse(QPointF(x, y), r + 6 + ph * 30, r + 6 + ph * 30)
        p.save()
        p.translate(x, y - r - 6)                   # 吊り下げ点
        p.rotate(math.degrees(bl["swing"] * math.sin(self.anim * 14)))
        p.setPen(QPen(QColor(90, 70, 30), 2))
        p.drawLine(QPointF(0, -6), QPointF(0, 4))
        path = QPainterPath()
        path.moveTo(-r * 0.55, 8)
        path.cubicTo(-r * 0.6, -2, r * 0.6, -2, r * 0.55, 8)
        path.cubicTo(r * 0.7, r * 1.2, r * 1.0, r * 1.6, r * 1.15, r * 1.85)
        path.lineTo(-r * 1.15, r * 1.85)
        path.cubicTo(-r * 1.0, r * 1.6, -r * 0.7, r * 1.2, -r * 0.55, 8)
        g = QRadialGradient(-r * 0.3, r * 0.6, r * 2)
        lit = bl["ring"] > 0.9
        g.setColorAt(0.0, QColor(255, 250, 210) if lit else QColor(255, 235, 150))
        g.setColorAt(0.6, QColor(220, 170, 50))
        g.setColorAt(1.0, QColor(130, 90, 20))
        p.setPen(QPen(QColor(110, 75, 15), 1.5))
        p.setBrush(QBrush(g))
        p.drawPath(path)
        p.setBrush(QColor(120, 85, 20))
        p.drawEllipse(QPointF(0, r * 1.95), 3.5, 3.5)   # 舌（ぜつ）
        p.restore()

    def chevron(self, p, th, x, y, on, col):
        if self.lshow_t > 0:
            on = self.lshow_on(x, y)
        path = QPainterPath()
        path.moveTo(x - 14, y + 6)
        path.lineTo(x, y - 6)
        path.lineTo(x + 14, y + 6)
        path.lineTo(x + 14, y + 12)
        path.lineTo(x, y)
        path.lineTo(x - 14, y + 12)
        path.closeSubpath()
        p.setPen(Qt.NoPen)
        if on:
            p.fillPath(path, C(col))
        else:
            p.fillPath(path, C(th["deco"], 140))

    # ---- フラッシャー・火花・照明 ----
    def draw_lights_fx(self, p, th, T):
        gi = 1.0
        if self.gi_blink > 0:
            gi = 0.12 if int(self.gi_blink * 10) % 2 else 1.0
        if gi < 1.0:
            p.fillRect(QRectF(-3000, -3000, 7000, 7000), QColor(0, 0, 0, int(210 * (1 - gi))))
        p.setCompositionMode(QPainter.CompositionMode_Plus)
        for k, (x, y, col) in FLASHERS.items():
            f = self.flash[k]
            if f > 0:
                g = QRadialGradient(x, y, 170)
                g.setColorAt(0.0, C(col, int(200 * f)))
                g.setColorAt(1.0, C(col, 0))
                p.setPen(Qt.NoPen)
                p.setBrush(QBrush(g))
                p.drawEllipse(QPointF(x, y), 170, 170)
        for (x1, y1, x2, y2, life) in self.arcs:          # 稲妻（毎回かたちが変わる）
            n = 12
            path = QPainterPath()
            path.moveTo(x1, y1)
            dx, dy = x2 - x1, y2 - y1
            L = math.hypot(dx, dy) or 1.0
            nx, ny = -dy / L, dx / L
            for i in range(1, n):
                f = i / n
                o = random.uniform(-1, 1) * min(26.0, L * 0.08) * math.sin(math.pi * f)
                path.lineTo(x1 + dx * f + nx * o, y1 + dy * f + ny * o)
            path.lineTo(x2, y2)
            a = min(1.0, life * 3)
            p.setBrush(Qt.NoBrush)
            p.setPen(QPen(QColor(120, 160, 255, int(90 * a)), 9, Qt.SolidLine, Qt.RoundCap))
            p.drawPath(path)
            p.setPen(QPen(QColor(235, 240, 255, int(255 * a)), 2.2, Qt.SolidLine, Qt.RoundCap))
            p.drawPath(path)
        if T.mb:                                          # マルチボール中のレーザー
            p.save()
            p.setClipRect(QRectF(0, 0, TW, TH))
            for k, (ox, oy) in enumerate([(25.0, 1050.0), (450.0, 1050.0)]):
                ang = math.radians(-90 + (1 if k else -1) * 30 * math.sin(self.anim * 1.3 + k)
                                   + (1 if k else -1) * 8)
                ex, ey = ox + math.cos(ang) * 1300, oy + math.sin(ang) * 1300
                hue = int(self.anim * 90 + k * 180) % 360
                col = QColor.fromHsv(hue, 255, 255)
                for w, al in ((14, 40), (5, 110), (1.6, 255)):
                    col.setAlpha(al)
                    p.setPen(QPen(col, w, Qt.SolidLine, Qt.RoundCap))
                    p.drawLine(QPointF(ox, oy), QPointF(ex, ey))
            p.restore()
        for sp in self.sparks:
            a = int(255 * min(1.0, sp[4] * 2.5))
            p.setPen(QPen(C(sp[5], a), 2.5, Qt.SolidLine, Qt.RoundCap))
            p.drawLine(QPointF(sp[0], sp[1]), QPointF(sp[0] - sp[2] * 0.02, sp[1] - sp[3] * 0.02))
        p.setCompositionMode(QPainter.CompositionMode_SourceOver)
        # ドーム本体（今の台だけ）
        for k, (x, y, col) in (FLASHERS.items() if not isinstance(T, EraTable) else ()):
            f = self.flash[k]
            g = QRadialGradient(x - 3, y - 4, 13)
            g.setColorAt(0.0, QColor(255, 255, 255) if f > 0.3 else C(col, 230))
            g.setColorAt(1.0, C(col, 255 if f > 0 else 140))
            p.setPen(QPen(QColor(30, 30, 30), 1.5))
            p.setBrush(QBrush(g))
            p.drawEllipse(QPointF(x, y), 11, 11)

    # ---- 台の上のライト ----
    def light(self, p, th, x, y, r, on, col=None):
        if self.lshow_t > 0:
            on = self.lshow_on(x, y)
        if on:
            c = col or th["lit"]
            p.setPen(Qt.NoPen)
            p.setBrush(C(c, 70))
            p.drawEllipse(QPointF(x, y), r * 1.9, r * 1.9)
            p.setBrush(C(c))
        else:
            p.setPen(QPen(C(th["deco"]), 1.5))
            p.setBrush(C(th["deco"], 120))
        p.drawEllipse(QPointF(x, y), r, r)

    # ---- 台一面の小さなランプ（波紋・ライトショー・虹） ----
    def draw_grid(self, p, th, T):
        p.setPen(QPen(C(th["deco"], 120), 3.5, Qt.SolidLine, Qt.RoundCap))
        p.drawPoints(self.grid_poly)
        rings = [(r[0], r[1], r[2] * r[4], r[3], r[5] * max(0.0, 1 - r[2] / 2.2))
                 for r in self.ripples if r[2] >= 0]
        show = self.lshow_t > 0
        mb = T.mb
        if not rings and not show and not mb:
            return
        p.setPen(Qt.NoPen)
        for (x, y) in self.grid:
            best, col = 0.0, None
            for (rx, ry, rr, rc, st) in rings:
                d = math.hypot(x - rx, y - ry) - rr
                if -45 < d < 45:
                    v = st * math.exp(-(d / 20.0) ** 2)
                    if v > best:
                        best, col = v, rc
            if best > 0.08:
                p.setBrush(C(col, min(255, int(255 * best))))
                p.drawEllipse(QPointF(x, y), 3 + 3 * best, 3 + 3 * best)
            elif show and self.lshow_on(x, y):
                p.setBrush(C(th["lit"], 110))
                p.drawEllipse(QPointF(x, y), 3.5, 3.5)
            elif mb:                                       # マルチボール中は虹色が流れる
                hue = int((x + y) * 0.6 + self.anim * 240) % 360
                p.setBrush(QColor.fromHsv(hue, 220, 255, 70))
                p.drawEllipse(QPointF(x, y), 3, 3)

    def draw_inserts(self, p, th, T):
        # アーチにそった虹色のライト（ぐるっと流れる）
        rainbow = [(255, 70, 70), (255, 150, 50), (255, 230, 60), (90, 230, 90),
                   (60, 200, 255), (110, 120, 255), (200, 90, 255)]
        k = 11
        head = (self.anim * (14 if T.mb else 6)) % (k + 4)
        for i in range(k):
            a = math.radians(200 + 140 * i / (k - 1))
            x, y = 257 + 225 * math.cos(a), 257 + 225 * math.sin(a)
            self.light(p, th, x, y, 6, abs(i - head) < 2.5 or T.mb and i % 2 == int(self.anim * 6) % 2,
                       rainbow[i % 7])
        # ランプ入口の矢印（3回でマルチボール。マルチボール中はジャックポット点滅）
        for i in range(3):
            on = (T.ramp_count % 3) > i if not T.mb else int(self.anim * 8 + i) % 3 == 0
            self.chevron(p, th, 184 + i * 2, 566 + i * 20, on, (60, 255, 140))
        # 穴への矢印
        for i in range(2):
            on = T.scoop["ball"] is not None or int(self.anim * 3 + i) % 4 == 0
            self.light(p, th, 412 + i * 10, 372 + i * 24, 5, on, (120, 230, 255))
        # コンボのランプ（フリッパーの上）
        for i in range(5):
            on = T.time - T.last_major < 3.0 and T.combo > i
            self.light(p, th, 197 + i * 20, 880, 5, on, (255, 120, 220))
        n = 12
        phase = int(self.anim * 9) % n
        for i in range(n):
            a = 2 * math.pi * i / n
            on = (i - phase) % n < 3
            self.light(p, th, 237 + 135 * math.cos(a), 640 + 135 * math.sin(a), 6, on)
        for r in T.rollovers:
            on = r[1] or (r[2] > 0 and int(self.anim * 20) % 2)
            self.light(p, th, r[0], 232, 8, on)
        for d in T.drops:
            self.light(p, th, 436, (d[1] + d[2]) / 2, 6, d[3])
        sc = T.saucer
        held = sc["ball"] is not None and int(self.anim * 10) % 2 == 0
        self.light(p, th, sc["x"], sc["y"] + 32, 7, held)
        spin_on = abs(T.spinner["omega"]) > 4
        tri = QPainterPath()
        tri.moveTo(22, 640)
        tri.lineTo(12, 662)
        tri.lineTo(32, 662)
        tri.closeSubpath()
        p.setPen(Qt.NoPen)
        p.fillPath(tri, C(th["lit"]) if spin_on else C(th["deco"], 160))

    # ---- キー操作 ----
    def keyPressEvent(self, e):
        k = e.key()
        if self.child and self.arcade is not None:
            self.arcade.keyPressEvent(e)
            return
        if k == Qt.Key_A and not self.watch:
            open_arcade(self)
            return
        if k == Qt.Key_K:
            self.season_mode = next_season(self.season_mode)
            self.flakes = []
            self.say("季節: " + SEASON_NAMES[self.season_mode])
            self.save()
            return
        if self.watch:
            # 眺めモード中は Esc / W / Q で抜ける。他のキーは無視
            if k in (Qt.Key_Escape, Qt.Key_W, Qt.Key_Q):
                self.leave_watch()
            return
        self.help_time = 4.0
        self.unsetCursor()
        if self.replay and k not in (Qt.Key_C, Qt.Key_M, Qt.Key_G):
            self.stop_replay()                          # キーを押したらリプレイをやめる
        if k == Qt.Key_C:
            order = ["full", "follow", "auto"]
            self.cam_mode = order[(order.index(self.cam_mode) + 1) % 3]
            self.say("カメラ: " + {"full": "台全体", "follow": "ボールを追いかける",
                                    "auto": "自動で切り替え"}[self.cam_mode])
        elif k == Qt.Key_Y:
            self.replay_on = not self.replay_on
            self.say("リプレイ あり" if self.replay_on else "リプレイ なし")
        elif k == Qt.Key_M:
            self.map_mode = (self.map_mode + 1) % 3
            self.say(["通り道の地図: なし", "通り道の地図: 台に重ねる",
                      "通り道の地図: 地図だけ"][self.map_mode])
        elif k == Qt.Key_G:
            self.save_map()
        elif k == Qt.Key_H:                               # 時代をかえる
            self.era = (self.era + 1) % 4
            self.table = self.make_table()
            if not self.era:
                self.table.launch()
            self.snaps, self.replay_queue = [], None
            self.map_img.fill(0)
            self.map_time = 0.0
            self.say("時代: " + ERA_NAMES[self.era])
        elif k == Qt.Key_N:                               # 次の台
            self.era = 0
            self.layout_idx = (self.layout_idx + 1) % len(LAYOUTS)
            self.table = Table(self.layout_idx)
            self.table.launch()
            self.snaps, self.replay_queue = [], None
            self.table.say(f"No.{self.layout_idx + 1} {LAYOUTS[self.layout_idx]['name']}", 3.0)
        elif k == Qt.Key_B:                               # ボールの雨
            if len(self.table.balls) < 12:
                self.table.rain(30)
        elif k == Qt.Key_Space:
            if len(self.table.balls) < 8:
                self.table.launch()
        elif k == Qt.Key_T:
            self.trail = not self.trail
        elif k in (Qt.Key_Plus, Qt.Key_Equal, Qt.Key_Up):
            self.speed = min(3.0, self.speed + 0.25)
        elif k in (Qt.Key_Minus, Qt.Key_Down):
            self.speed = max(0.25, self.speed - 0.25)
        elif k == Qt.Key_P:
            self.paused = not self.paused
        elif k == Qt.Key_R:
            self.table = self.make_table()
            if not self.era:
                self.table.launch()
            self.snaps, self.replay_queue = [], None
        elif k == Qt.Key_D:
            i = THEME_ORDER.index(self.theme_key)
            self.theme_key = THEME_ORDER[(i + 1) % len(THEME_ORDER)]
            self.say(f"デザイン: {THEMES[self.theme_key]['name']}")
        elif k == Qt.Key_S:
            self.sound_on = not self.sound_on
            if not self.sound.ok:
                self.say("音を出す部品（QtMultimedia）がありません")
            else:
                self.say("音 あり" if self.sound_on else "音 なし")
        elif k == Qt.Key_W:
            self.enter_watch()
        elif k in (Qt.Key_F11, Qt.Key_F):
            if self.isFullScreen():
                self.showNormal()
            else:
                self.showFullScreen()
        elif k == Qt.Key_Escape:
            if self.isFullScreen():
                self.showNormal()
            else:
                self.close()
        self.save()

    def mouseDoubleClickEvent(self, e):
        if self.child and self.arcade is not None:
            self.arcade.open_single(self.era, self.layout_idx)

    def mousePressEvent(self, e):
        if self.watch:
            self.leave_watch()

    def mouseMoveEvent(self, e):
        if self.watch:
            return
        self.help_time = 3.0
        self.unsetCursor()

    def closeEvent(self, e):
        self.save()
        super().closeEvent(e)


SEASON_NAMES = {"auto": "日付で自動", "winter": "冬（雪）", "spring": "春（桜）",
                "summer": "夏（ほたる・花火）", "autumn": "秋（もみじ）", "none": "なし"}
SEASON_ORDER = ["auto", "winter", "spring", "summer", "autumn", "none"]


def next_season(cur):
    return SEASON_ORDER[(SEASON_ORDER.index(cur) + 1) % len(SEASON_ORDER)] \
        if cur in SEASON_ORDER else "auto"


# ======================================================================
#  ゲームセンター：台を横にずらりと並べる
# ======================================================================
class ArcadeWindow(QWidget):
    def __init__(self, single, n=4):
        super().__init__()
        self.single = single
        self.setWindowTitle(f"眺めるピンボール ゲームセンター v{VERSION}")
        self.n = max(2, min(6, n))
        self.views = []
        from PySide6.QtWidgets import QHBoxLayout
        self.box = QHBoxLayout(self)
        self.box.setContentsMargins(18, 14, 18, 14)
        self.box.setSpacing(16)
        self.setFocusPolicy(Qt.StrongFocus)
        self.music = QTimer(self)
        self.music.timeout.connect(self.tick_music)
        self.music.start(200)
        self.build()

    def lineup(self):
        today = single_layout = self.single.layout_idx
        hist = [(1, 0), (2, 0), (3, 0), (0, today)]
        if self.n <= 4:
            return hist[4 - self.n:]
        return hist + [(0, (today + k) % len(LAYOUTS)) for k in range(1, self.n - 3)]

    def build(self):
        for v in self.views:
            v.timer.stop()
            self.box.removeWidget(v)
            v.deleteLater()
        self.views = []
        for era, lay in self.lineup():
            v = PinballView(child=True, era=era, layout=lay, arcade=self, sound=self.single.sound)
            v.sound_on = self.single.sound_on
            v.season_mode = self.single.season_mode
            v.theme_key = self.single.theme_key
            v.trail = self.single.trail
            self.box.addWidget(v, 1)
            self.views.append(v)

    def tick_music(self):
        on = self.single.sound_on and any(v.table.mb and not v.paused for v in self.views)
        self.single.sound.loop("mbmusic", on)

    def paintEvent(self, ev):
        p = QPainter(self)
        g = QRadialGradient(self.width() / 2, self.height() * 0.3, self.width())
        g.setColorAt(0.0, QColor(40, 14, 50))
        g.setColorAt(1.0, QColor(6, 4, 12))
        p.fillRect(self.rect(), QBrush(g))
        p.setPen(QPen(QColor(255, 60, 160, 60), 2))       # 床のもよう
        for k in range(0, self.width() + self.height(), 40):
            p.drawLine(QPointF(k, self.height()), QPointF(k - self.height() * 0.4, 0))
        p.end()

    def open_single(self, era, layout):
        s = self.single
        s.era, s.layout_idx = era, layout
        s.table = s.make_table()
        if not era:
            s.table.launch()
        s.snaps, s.replay_queue = [], None
        self.close()

    def closeEvent(self, e):
        for v in self.views:
            v.timer.stop()
        self.music.stop()
        self.single.sound.loop("mbmusic", False)
        self.single.timer.start(16)
        self.single.clock.restart()
        if self.isFullScreen():
            self.single.showFullScreen()
        else:
            self.single.show()
        super().closeEvent(e)

    def keyPressEvent(self, e):
        k = e.key()
        if k in (Qt.Key_Plus, Qt.Key_Equal, Qt.Key_Up) and self.n < 6:
            self.n += 1
            self.build()
        elif k in (Qt.Key_Minus, Qt.Key_Down) and self.n > 2:
            self.n -= 1
            self.build()
        elif k == Qt.Key_A or (k == Qt.Key_Escape and not self.isFullScreen()):
            self.close()
        elif k == Qt.Key_Escape:
            self.showNormal()
            self.unsetCursor()
        elif k in (Qt.Key_F11, Qt.Key_F, Qt.Key_W):
            if self.isFullScreen():
                self.showNormal()
                self.unsetCursor()
            else:
                self.showFullScreen()
                if k == Qt.Key_W:
                    self.setCursor(Qt.BlankCursor)
        elif k == Qt.Key_S:
            self.single.sound_on = not self.single.sound_on
            for v in self.views:
                v.sound_on = self.single.sound_on
            self.single.save()
        elif k == Qt.Key_B:
            for v in self.views:
                if len(v.table.balls) < 12:
                    v.table.rain(24)
        elif k == Qt.Key_K:
            self.single.season_mode = next_season(self.single.season_mode)
            self.single.save()
            for v in self.views:
                v.season_mode = self.single.season_mode
                v.flakes = []
        elif k == Qt.Key_P:
            for v in self.views:
                v.paused = not v.paused
        elif k == Qt.Key_T:
            for v in self.views:
                v.trail = not v.trail


def open_arcade(single, n=4):
    single.timer.stop()                                    # 1台の画面は休ませる
    single.hide()
    a = ArcadeWindow(single, n)
    single._arcade = a
    screen = single.screen().availableGeometry() if single.screen() else None
    if screen is not None:
        a.resize(int(screen.width() * 0.9), int(screen.height() * 0.85))
    else:
        a.resize(1600, 950)
    a.show()
    a.activateWindow()
    return a


def main():
    app = QApplication(sys.argv)
    app.setApplicationName("pinball-watch")
    full = "--fullscreen" in sys.argv or "-f" in sys.argv
    watch = "--watch" in sys.argv or "-w" in sys.argv
    arcade = "--arcade" in sys.argv
    w = PinballView(fullscreen=full and not arcade, watch=watch and not arcade)
    if arcade:
        a = open_arcade(w)
        if full or watch:
            a.showFullScreen()
    elif not (full or watch):
        w.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
