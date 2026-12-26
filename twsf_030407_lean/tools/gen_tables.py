#!/usr/bin/env python3
"""日本語訳の原稿にあった tilings.json (このフォルダの tools/tilings.json に写してある) と、訳の図のプログラム figs.py に書かれた配置から、
Twsf030407/Tables.lean を作る。

使い方: python3 tools/gen_tables.py tools/tilings.json | diff - Twsf030407/Tables.lean   (今の Tables.lean と同じものができることを確かめる)
書き出し直すときは、いったん別のファイルに書いてから置き換える (失敗したときに Tables.lean を壊さないため)。

* 表三〜表六: tilings.json (訳の作成時に、原本の画像からブロックの配置を読み取ったもの)。
* 図六・図八 (5×6) と図七 (6×8): figs.py の T6, T7 と同じ文字列。
* 図三十八〜四十五 (a=4, b=9): figs.py の領域の一覧 (R38, R40 と、差し込んだあとの一覧) と同じ数値。
"""
import json, sys
sys.stdout.reconfigure(encoding='utf-8', newline='\n'); sys.stderr.reconfigure(encoding='utf-8')   # 出力は、端末によらず UTF-8 で、改行は LF にする (Tables.lean と比べるため)

if len(sys.argv) != 2: sys.exit('使い方: python3 tools/gen_tables.py tools/tilings.json')

def need(c, m):          # assert は python3 -O で消えるので使わない
    if not c: sys.exit(f'失敗: {m}')

def brick(i, j, rot): return f"⟨{i}, {j}, {'true' if rot else 'false'}⟩"

def fmt_list(bs):
    out, line = [], "  ["
    for k, s in enumerate(bs):
        piece = s + (", " if k + 1 < len(bs) else "]")
        if len(line) + len(piece) > 98:
            out.append(line.rstrip()); line = "    "
        line += piece
    out.append(line)
    return "\n".join(out)

def check(a, b, m, n, bricks):
    g = [[0] * n for _ in range(m)]
    for i, j, rot in bricks:
        h, w = (b, a) if rot else (a, b)
        need(i + h <= m and j + w <= n, (m, n, i, j, rot))
        for y in range(i, i + h):
            for x in range(j, j + w): g[y][x] += 1
    need(all(v == 1 for r in g for v in r), (a, b, m, n))
    for k in range(1, n):
        need(any(j < k < j + (a if rot else b) for i, j, rot in bricks), ("V", a, b, m, n, k))
    for k in range(1, m):
        need(any(i < k < i + (b if rot else a) for i, j, rot in bricks), ("H", a, b, m, n, k))

out = []
def emit(name, doc, a, b, m, n, bricks):
    bricks = sorted(bricks)
    check(a, b, m, n, bricks)
    out.append(f"/-- {doc} -/\ndef {name} : List Brick :=\n" + fmt_list([brick(*q) for q in bricks]) + "\n")
    out.append(f"theorem {name}_ok : IsTiling {a} {b} {m} {n} {name}.toFinset ∧ "
               f"FaultFree {a} {b} {m} {n} {name}.toFinset :=\n"
               f"  check_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)\n")

def from_P(s):  # figs.py の P と tiles: 'H' は横置き、'V' は縦置き、続く2文字が行と列
    return [(int(q[1]), int(q[2]), q[0] == 'V') for q in s.split()]

def from_regions(R, a, b):  # (x, y, w, h, 種類): 種類 'V' は縦置き (横 a・縦 b)、'H' は横置き
    bs = []
    for x, y, w, h, k in R:
        bw, bh = (a, b) if k == 'V' else (b, a)
        need(w % bw == 0 and h % bh == 0, (x, y, w, h, k))
        for i in range(h // bh):
            for j in range(w // bw): bs.append((y + i * bh, x + j * bw, k == 'V'))
    return bs

print("""import Twsf030407.Check

/-!
# 図と表に描かれた敷き詰めの検査

このファイルは `tools/gen_tables.py` が書き出したもので、手では直さない。

* 表三 (1×2)、表四 (1×3)、表五 (1×4)、表六 (2×3) の敷き詰めは、日本語訳を作るときに原本の画像から
  ブロックの配置を読み取ったもの (`tools/tilings.json`)。
* 図六・図八 (5×6)、図七 (6×8) は、日本語訳の図のプログラムに書かれた配置。
* 図三十九・図四十一と、図四十二〜四十五の差し込んだあとの配置は、`a = 4`, `b = 9` で描いた日本語訳の図の配置。

どれも、ブロックの一覧が敷き詰めであり、貫通線がないことを、`Check.lean` の検査関数で確かめる。
ブロックは `⟨行, 列, 向き⟩` で、向きが `true` なら縦置き (縦 `b`・横 `a`)、`false` なら横置き。
-/

namespace Twsf

open BrickFaultFree
""")

# 図六〜八
T6 = from_P('H00 V02 H03 V05 V10 V11 H13 H22 V24 V25 V30 H31 V33 H41 H44')
T7 = from_P('H00 V02 H03 V05 H06 V10 V11 H13 H16 H22 H24 V26 V27 V30 H31 V33 H34 H41 V44 H45 V47 H50 H52 H55')
emit("fig8", "図六・図八: `1×2` ブロックによる `5×6` の貫通線のない長方形。", 1, 2, 5, 6, T6)
emit("fig7", "図七: `1×2` ブロックによる `6×8` の貫通線のない長方形。", 1, 2, 6, 8, T7)

# 表三〜六
T = json.load(open(sys.argv[1], encoding='utf-8'))
need({t: sum(len(row) for row in rows) for t, rows in T.items()} == {'3': 38, '4': 30, '5': 30, '6': 27}, '表ごとの個数が違う')
blocks = {"3": (1, 2), "4": (1, 3), "5": (1, 4), "6": (2, 3)}
kanji = {"3": "三", "4": "四", "5": "五", "6": "六"}
for t, rows in T.items():
    a, b = blocks[t]
    names = []
    for row in rows:
        for name, bl in row:
            m, n = map(int, name.split('x'))
            bs = []
            for i, j, h, w in bl:
                need((h, w) in ((b, a), (a, b)), (t, name, i, j, h, w))
                bs.append((i, j, (h, w) == (b, a)))
            nm = f"t{t}_{m}x{n}"
            emit(nm, f"表{kanji[t]}の `{m}×{n}` (`{a}×{b}` ブロック)。", a, b, m, n, bs)
            names.append((m, n, nm))
    out.append(f"/-- 表{kanji[t]}に描かれた敷き詰めの一覧 (縦, 横, 配置)。全部で {len(names)} 個。 -/\n"
               f"def table{t} : List (ℕ × ℕ × List Brick) :=\n" +
               fmt_list([f"({m}, {n}, {nm})" for m, n, nm in names]) + "\n")
    out.append(f"/-- 表{kanji[t]}の敷き詰めは、どれも `{a}×{b}` ブロックによる貫通線のない長方形である。 -/\n"
               f"theorem table{t}_ok : ∀ e ∈ table{t}, IsTiling {a} {b} e.1 e.2.1 e.2.2.toFinset ∧ "
               f"FaultFree {a} {b} e.1 e.2.1 e.2.2.toFinset := by\n"
               f"  have h : (table{t}.all fun e => checkTiling {a} {b} e.1 e.2.1 e.2.2 && "
               f"checkFF {a} {b} e.1 e.2.1 e.2.2) = true := by\n    decide +kernel\n"
               f"  intro e he\n  have h' := List.all_eq_true.mp h e he\n"
               f"  rw [Bool.and_eq_true] at h'\n"
               f"  exact check_sound (by decide) (by decide) h'.1 h'.2\n")
    out.append(f"theorem table{t}_length : table{t}.length = {len(names)} := by decide\n")
    out.append(f"/-- 表{kanji[t]}に載っている大きさ。 -/\n"
               f"theorem table{t}_sizes : table{t}.map (fun e => (e.1, e.2.1)) =\n" +
               fmt_list([f"({m}, {n})" for m, n, nm in names]) + " := by\n  decide +kernel\n")

# 図三十八〜四十五 (a = 4, b = 9)
a, b = 4, 9
R38=[(0,0,36,9,'V'),(36,0,72,4,'H'),(0,9,36,4,'H'),(0,13,4,36,'V'),(4,13,36,4,'H'),(36,4,4,9,'V'),(40,4,36,4,'H'),(40,8,36,9,'V'),(4,17,72,32,'H'),(76,4,32,45,'V')]
R40=[(0,0,36,9,'V'),(36,0,45,4,'H'),(0,9,36,4,'H'),(0,13,4,63,'V'),(4,13,36,4,'H'),(36,4,4,9,'V'),(40,4,9,4,'H'),(4,17,36,27,'V'),(40,8,9,36,'H'),(4,44,45,32,'H'),(49,4,32,72,'V')]
def shift(R,dx,dy): return [(x+dx,y+dy,w,h,k) for x,y,w,h,k in R]
def sp(R,at,cut):
    x,y,w,h,k=R[at];return R[:at]+[(x,y,cut-x,h,k),(cut,y,x+w-cut,h,k)]+R[at+1:]
S38=sp(sp(R38,8,40),1,72)
ins=[(72,0,36,4,'H'),(76,4,36,4,'H'),(76,8,36,9,'V'),(76,17,36,32,'H')]
R42=R38[:1]+[(36,0,36,4,'H'),(108,0,36,4,'H')]+R38[2:9]+ins+[(112,4,32,45,'V')]
top=[(0,0,36,9,'V'),(36,0,36,4,'H'),(72,0,36,4,'H')]
insv=[(0,9,36,4,'H'),(0,13,36,9,'V'),(36,4,72,4,'H'),(36,8,72,9,'V')]
rest=[q for q in S38 if q not in top]
R43=top+insv+shift(rest,0,13)
R44=[(0,0,36,9,'V'),(36,0,9,4,'H'),(45,0,9,4,'H'),(54,0,36,4,'H')]+R40[2:10]+[(49,4,9,72,'H'),(58,4,32,72,'V')]
S40=[(0,0,36,9,'V'),(36,0,45,4,'H')]+R40[2:]
R45=S40[:2]+[(0,9,36,4,'H'),(36,4,45,4,'H')]+shift(R40[2:],0,4)
emit("fig39", "図三十八・図三十九 (`a = 4`, `b = 9`): `(ab+a+b) × 3ab = 49×108`。", a, b, 49, 108, from_regions(R38, a, b))
emit("fig41", "図四十・図四十一 (`a = 4`, `b = 9`): `(2ab+a) × (2ab+b) = 76×81`。", a, b, 76, 81, from_regions(R40, a, b))
emit("fig42", "図四十二の下の図 (`a = 4`, `b = 9`): 図三十八を横に `ab` 広げた `49×144`。", a, b, 49, 144, from_regions(R42, a, b))
emit("fig43", "図四十三の下の図 (`a = 4`, `b = 9`): 図三十八を縦に `a + b` 広げた `62×108`。", a, b, 62, 108, from_regions(R43, a, b))
emit("fig44", "図四十四の右の図 (`a = 4`, `b = 9`): 図四十を横に `b` 広げた `76×90`。", a, b, 76, 90, from_regions(R44, a, b))
emit("fig45", "図四十五の右の図 (`a = 4`, `b = 9`): 図四十を縦に `a` 広げた `80×81`。", a, b, 80, 81, from_regions(R45, a, b))

print("\n".join(out))
print("end Twsf")
