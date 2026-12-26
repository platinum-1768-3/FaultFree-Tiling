#!/usr/bin/env python3
"""Construction.lean の二つの族 (作品の図三十八・四十と、補題 11〜14 の差し込み) を、小さい値で総当たりに確かめる。
証明ではなく、Lean に書いた領域の一覧が意図どおりかの突き合わせ。

G1(a, b, k, s, t): (ab+a+b+sa+tb) × (3ab+k·ab)   (図三十八、四十二、四十三)
G2(a, b, s, t):    (2ab+a+sa) × (2ab+b+tb)       (図四十、四十四、四十五)
領域は (向き, 行, 列, 縦の枚数, 横の枚数)。向き True は縦置き (縦 b・横 a)。
"""
import sys
from math import gcd
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする

def need(c, m):          # assert は python3 -O で消えるので使わない
    if not c: raise SystemExit(f'失敗: {m}')

def G1(a, b, k, s, t):
    c, d, K = a * b, s * a + t * b, 2 + k
    return [(True, 0, 0, 1, b), (False, 0, c, 1, K * a),
            (False, b, 0, s, a), (True, b + s * a, 0, t, b),
            (False, a, c, s, K * a), (True, a + s * a, c, t, K * b),
            (False, b + d, 0, 1, a), (True, a + b + d, 0, a, 1), (False, a + b + d, a, 1, a),
            (True, a + d, c, 1, 1), (False, a + d, c + a, 1, (K - 1) * a),
            (True, 2 * a + d, c + a, 1, (K - 1) * b), (False, 2 * a + b + d, a, b - 1, K * a),
            (True, a + d, K * c + a, a + 1, b - 1)], (c + a + b + d, (3 + k) * c)

def G2(a, b, s, t):
    c, g = a * b, s * a
    return [(True, 0, 0, 1, b), (False, 0, c, 1, a + 1 + t),
            (False, b, 0, s, a), (False, a, c, s, a + 1 + t),
            (False, b + g, 0, 1, a), (True, a + b + g, 0, 2 * a - 1, 1), (False, a + b + g, a, 1, a),
            (True, a + g, c, 1, 1), (False, a + g, c + a, 1, 1),
            (True, 2 * a + b + g, a, a - 1, b), (False, 2 * a + g, c + a, b, 1),
            (False, 2 * a + c + g, a, b - 1, a + 1), (False, a + g, c + a + b, 2 * b, t),
            (True, a + g, c + a + b + t * b, 2 * a, b - 1)], (2 * c + a + g, 2 * c + b + t * b)

def bricks(R, a, b):
    out = []
    for rot, y, x, p, q in R:
        h, w = (b, a) if rot else (a, b)
        out += [(y + h * i, x + w * j, h, w) for i in range(p) for j in range(q)]
    return out

def ok(R, size, a, b):
    m, n = size
    g = [[0] * n for _ in range(m)]
    B = bricks(R, a, b)
    for y, x, h, w in B:
        if y + h > m or x + w > n: return False
        for i in range(y, y + h):
            for j in range(x, x + w): g[i][j] += 1
    if any(v != 1 for r in g for v in r): return False
    if any(not any(x < k < x + w for y, x, h, w in B) for k in range(1, n)): return False
    return all(any(y < k < y + h for y, x, h, w in B) for k in range(1, m))

n1 = n2 = n3 = 0
for a in range(1, 6):
    for b in range(a + 1, 9):
        if gcd(a, b) != 1: continue
        for k in range(3):
            need(ok(*G1(a, b, k, 0, 0), a, b), ("G1", a, b, k)); n1 += 1   # a = 1 も可 (図二十三)
        if a < 2: continue
        for k in range(3):
            for s in range(4):
                for t in range(3):
                    need(ok(*G1(a, b, k, s, t), a, b), ("G1", a, b, k, s, t)); n2 += 1
        for s in range(4):
            for t in range(4):
                need(ok(*G2(a, b, s, t), a, b), ("G2", a, b, s, t)); n3 += 1
print(f"G1 (s = t = 0, a >= 1): {n1} 通り、G1 (a >= 2): {n2} 通り、G2 (a >= 2): {n3} 通り。すべて貫通線のない敷き詰め。")
