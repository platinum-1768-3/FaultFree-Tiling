"""図 8 (手順 5) の図に、build 4 6 48 32 の出力 (logs/eval_example.log) の各項を重ねた図を作る。

実行例 (このフォルダの中で):
    python3 fig8_overlay.py ../brick_faultfree_lean/logs/eval_example.log figs/ex5.tex
    lualatex fig8_overlay.tex

同じ図を、論文の図 9 (付録 C) として入れるためのファイル figs/overlay.tex にも書く (論文の版面に合わせた大きさ)。
手順 4 で新しく置いた 14 枚には斜線をつけ、取り除いた柱の跡は赤い太枠で囲む (論文の図 8 の手順 4 と同じ印)。

長方形は論文の図のファイル figs/ex5.tex から読む (図は 2×3 の単位で描いてあるので 2 倍にする)。
重ねる文字は Lean の出力の記録から読む。二つが一枚ずつ対応しなければ、エラーで終わる。
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))   # 書き出す先は、実行したフォルダによらない

sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
if len(sys.argv) != 3: sys.exit('使い方: python3 fig8_overlay.py ../brick_faultfree_lean/logs/eval_example.log figs/ex5.tex')

log = open(sys.argv[1], encoding='utf-8').read()
fig = open(sys.argv[2], encoding='utf-8').read()
first = log.split('\nsome (')[0]                      # 一つ目の #eval の出力
items = [(int(r), int(c), o == 'true') for r, c, o in re.findall(r'\((\d+), (\d+), (true|false)\)', first)]
cost = int(re.search(r'\],\s*(\d+)\)\s*$', first).group(1))
A, B, M, N = 4, 6, 48, 32

# 図の長方形: (x0, y0) が左上、x が列、y が行。2 倍すると、もとの長さになる。
rects = {}
for col, x0, y0, x1, y1 in re.findall(r'\\filldraw\[brick,fill=(col[AB])\] \((\d+),(\d+)\) rectangle \((\d+),(\d+)\);', fig):
    x0, y0, x1, y1 = (2 * int(v) for v in (x0, y0, x1, y1))
    rects[(y0, x0)] = (y1 - y0, x1 - x0, col)
if len(rects) != len(re.findall(r'\\filldraw', fig)):
    sys.exit('図のファイルに、読めない長方形がある')

# 照合: 出力の一項ごとに、同じ左上のマス、同じ大きさ、同じ色の長方形が図にあること。余りがないこと。
bad = []
for r, c, o in items:
    h, w = (B, A) if o else (A, B)
    if rects.get((r, c)) != (h, w, 'colA' if o else 'colB'):
        bad.append((r, c, o))
if bad or len(items) != len(rects) or len(set(items)) != len(items):
    sys.exit('図と出力が対応しない: %s (出力 %d 項、図 %d 枚)' % (bad[:5], len(items), len(rects)))
cover = [[0] * N for _ in range(M)]
for r, c, o in items:
    h, w = (B, A) if o else (A, B)
    for i in range(r, r + h):
        for j in range(c, c + w):
            cover[i][j] += 1
if any(v != 1 for row in cover for v in row):
    sys.exit('出力の長方形が盤面をちょうど覆っていない')
nA = sum(o for _, _, o in items)

# 取り替えた柱 (手順 4)。もとの長さで数える。手順 3 の基本形は 48×26、柱は右端の列 22〜25 にある A 型 2 枚。
num = {t: k for k, t in enumerate(items, 1)}
NB = 26                                             # 基本形の横の長さ


def faultfree(S, m, n):
    g = [[0] * n for _ in range(m)]
    for r, c, o in S:
        h, w = (B, A) if o else (A, B)
        if r + h > m or c + w > n:
            return False
        for i in range(r, r + h):
            for j in range(c, c + w):
                g[i][j] += 1
    if any(v != 1 for row in g for v in row):
        return False
    return all(any(r < k < r + (B if o else A) for r, c, o in S) for k in range(1, m)) and \
        all(any(c < k < c + (A if o else B) for r, c, o in S) for k in range(1, n))


def widen(S, m, n, r):                              # 補題 4.1: 行 r から 12 行の柱を取り替えて、横に 6 広げる
    U = [(r, n - A, True), (r + B, n - A, True)]
    if not all(u in S for u in U) or r % A or (m - r - 2 * B) % A:
        return None
    inplace = [(r + A * i, n - A, False) for i in range(3)]
    moved = [(r, n - A + B, True), (r + B, n - A + B, True)]
    above = [(A * i, n, False) for i in range(r // A)]
    below = [(r + 2 * B + A * i, n, False) for i in range((m - r - 2 * B) // A)]
    return [t for t in S if t not in U] + inplace + moved + above + below, inplace, moved, above, below


R0 = 36                                             # build が取り替える柱 (いちばん下) の上端の行
newset = {t for t in items if t[1] >= NB or (t[1] == NB - A and not t[2] and t[0] >= R0)}
base = [t for t in items if t not in newset] + [(R0, NB - A, True), (R0 + B, NB - A, True)]
if not faultfree(base, M, NB):
    sys.exit('基本形が切れ目のない敷き詰めになっていない')
W = widen(base, M, NB, R0)
if W is None or sorted(W[0]) != sorted(items) or len(base) + len(newset) != cost:
    sys.exit('いちばん下の柱を取り替えても、出力と同じにならない')
ok_rows = [r for r in range(0, M, 2) if widen(base, M, NB, r) is not None]
colA_rows = sorted(t[0] for t in base if t[2] and t[1] == NB - A)
pair_rows = [r for r in colA_rows if r + B in colA_rows]          # A 型 2 枚が縦に続く所の上端の行
if pair_rows != [18, 24, 30, 36] or [r for r in pair_rows if r % A == 0] != ok_rows:
    sys.exit('柱の上端の行が違う: %s' % pair_rows)
if ok_rows != [24, 36]:
    sys.exit('条件を満たす柱が、行 24 と行 36 の二つでない: %s' % ok_rows)
V = widen(base, M, NB, 24)
if not faultfree(V[0], M, N) or len(V[0]) != len(items) or sorted(V[0]) == sorted(items):
    sys.exit('行 24 の柱を取り替えた配置が、切れ目のない 64 枚の別の配置になっていない')
costV = len(base) + sum(len(x) for x in V[1:])
nums = lambda L: '・'.join(str(num[t]) for t in sorted(L))
alt = [(24, NB - A, True), (30, NB - A, True)]      # 別の柱。出力の一覧にもそのまま残っている
if not all(t in num for t in alt):
    sys.exit('別の柱のブロックが出力にない')

U = 0.47     # 一マスの長さ (cm)
o = []
o.append(r'''\documentclass[a4paper,10pt]{ltjsarticle}
\usepackage[haranoaji]{luatexja-preset}
\usepackage{geometry}\geometry{top=14mm,bottom=12mm,left=16mm,right=16mm}
\usepackage{tikz,multicol}\usetikzlibrary{patterns}
\usepackage[unicode,hidelinks]{hyperref}
\hypersetup{pdftitle={図8（手順5）と build 4 6 48 32 の出力の対応}}
\definecolor{colA}{RGB}{143,181,219}
\definecolor{colB}{RGB}{250,222,176}
\tikzset{brick/.style={draw=black!70,line width=.6pt}}
\newcommand{\code}[1]{\texttt{\detokenize{#1}}}
\pagestyle{empty}\parindent=0pt
\begin{document}
{\large\bfseries\sffamily 図8（手順5）と \code{build 4 6 48 32} の出力の対応}\par\medskip
{\small 論文の図9と同じ図である。図8の手順5の図（$4\times6$ ブロック %d 枚による $48\times32$ の盤面）の一枚一枚に、Lean の出力
（\code{logs/eval_example.log}）の項を重ねた。太字の番号は、出力の一覧での順番（1〜%d）である。
その下が項 \code{(row, col, rot)} で、濃く塗ったマスが、その項の示す左上のマス（行 \code{row}、列 \code{col}）である。
行は上から、列は左から、$0$ から数える。青が \code{rot = true}（$\mathsf{A}$ 型、縦 $6$・横 $4$、%d 枚）、
橙が \code{rot = false}（$\mathsf{B}$ 型、縦 $4$・横 $6$、%d 枚）。出力の、置いた回数は %d。
斜線は、手順4で新しく置いた %d 枚である。赤い太枠は、手順4で取り除いた柱の跡（列 %d〜%d、行 %d〜%d）である。\par}
\medskip
\centering
\begin{tikzpicture}[x=%.3fcm,y=-%.3fcm]''' % (len(items), len(items), nA, len(items) - nA, cost, len(newset), NB - A, NB - 1, R0, M - 1, U, U))
for (r, c), (h, w, col) in sorted(rects.items()):
    o.append(r'\fill[%s] (%d,%d) rectangle (%d,%d);' % (col, c, r, c + w, r + h))
# 手順 4 で新しく置いたブロックに斜線
for r, c, rot in sorted(newset):
    h, w = (B, A) if rot else (A, B)
    o.append(r'\fill[pattern=north east lines,pattern color=black!38] (%d,%d) rectangle (%d,%d);' % (c, r, c + w, r + h))
# マス目
for j in range(N + 1):
    o.append(r'\draw[black!22,line width=.15pt] (%d,0)--(%d,%d);' % (j, j, M))
for i in range(M + 1):
    o.append(r'\draw[black!22,line width=.15pt] (0,%d)--(%d,%d);' % (i, N, i))
for r, c, rot in items:                             # ブロックの輪郭
    h, w = (B, A) if rot else (A, B)
    o.append(r'\draw[draw=black!70,line width=.6pt] (%d,%d) rectangle (%d,%d);' % (c, r, c + w, r + h))
o.append(r'\draw[red!80!black,line width=2pt] (%d,%d) rectangle (%d,%d);' % (NB - A, R0, NB, M))     # 取り除いた柱の跡 (文字より下に描く。枠の辺にかかる項は、白地の上に書く)
for k, (r, c, rot) in enumerate(items, 1):
    h, w = (B, A) if rot else (A, B)
    o.append(r'\fill[black!45] (%d,%d) rectangle (%d,%d);' % (c, r, c + 1, r + 1))
    t = 'true' if rot else 'false'
    if rot:
        lab = r'{\bfseries\sffamily\small %d}\\[-1pt]\texttt{(%d, %d,}\\[-2pt]\texttt{%s)}' % (k, r, c, t)
    else:
        lab = r'{\bfseries\sffamily\small %d}\\[-1pt]\texttt{(%d, %d, %s)}' % (k, r, c, t)
    over = r >= R0 and c < NB < c + w               # 赤い枠の右の辺が項の文字を横切るブロック
    opt = 'fill=white,fill opacity=.88,text opacity=1,inner sep=1.2pt' if over else 'inner sep=0pt'
    o.append(r'\node[align=center,font=\scriptsize,%s] at (%.1f,%.1f) {%s};' % (opt, c + w / 2, r + h / 2 + 0.15, lab))
o.append(r'\draw[line width=1.1pt] (0,0) rectangle (%d,%d);' % (N, M))
for j in range(N):
    o.append(r'\node[font=\tiny,anchor=south,inner sep=1pt] at (%.1f,0) {%d};' % (j + .5, j))
for i in range(M):
    o.append(r'\node[font=\tiny,anchor=east,inner sep=1.5pt] at (0,%.1f) {%d};' % (i + .5, i))
o.append(r'\node[font=\scriptsize,anchor=south] at (%.1f,-1.1) {列 \texttt{col}（$0$〜$%d$）};' % (N / 2, N - 1))
o.append(r'\node[font=\scriptsize,anchor=south,rotate=90] at (-1.5,%.1f) {行 \texttt{row}（$0$〜$%d$）};' % (M / 2, M - 1))
o.append(r'\end{tikzpicture}')
o.append(r'''
\newpage\raggedright
{\large\bfseries\sffamily 出力の一覧（番号は前のページの図の太字の番号）}\par\medskip
{\small \texttt{\#eval (build 4 6 48 32).map fun S => (listing 48 32 S.1, S.2)} の出力
（\code{brick_faultfree_lean/EvalExample.lean}、記録は \code{logs/eval_example.log}）を、項ごとに番号をつけて並べた。
順番は出力のとおりで、盤面の行、列の順である。\par}
\medskip
\begin{multicols}{4}\small''')
for k, (r, c, rot) in enumerate(items, 1):
    o.append(r'\makebox[1.6em][r]{\bfseries\sffamily %d}\quad\texttt{(%d, %d, %s)}\par' % (k, r, c, 'true' if rot else 'false'))
o.append(r'''\end{multicols}
\medskip
{\small 一覧のあとに返る回数は %d である。\par}
\bigskip
{\large\bfseries\sffamily 置いた回数と枚数の差の 2 枚について}\par\medskip
{\small 論文の注意8.2と付録Cの内容を、この図の番号で述べる。行と列は、もとの長さで数える（注意8.2は、その半分の長さで書いてある）。
$\mathsf{A}$ 型は縦 $6$・横 $4$、$\mathsf{B}$ 型は縦 $4$・横 $6$ の置き方である。\par\medskip
\textbf{取り替えた柱（%s 番）。}
置いた回数 %d と枚数 %d の差 %d は、手順4（補題4.1）で取り替えた柱の枚数である。手順3で置く基本形は、$48\times%d$ の盤面の %d 枚からなり、
右端の列 %d〜%d、行 %d〜%d に $\mathsf{A}$ 型 2 枚の柱をもつ（図の赤い太枠）。手順4は、この柱を取り除き、新しく %d 枚を置く（図の斜線）。
内訳は、柱の跡から右へ幅 $6$ を埋める $\mathsf{B}$ 型 3 枚（%s 番）、新しい右端に置き直す $\mathsf{A}$ 型 2 枚（%s 番）、
柱より上の行 $0$〜$%d$ で列 %d〜%d を埋める $\mathsf{B}$ 型 %d 枚（%s 番）である。
したがって、枚数は $%d-2+%d=%d$、置いた回数は $%d+%d=%d$ となる。取り除いた 2 枚は、置き直した %s 番に当たる。\par\medskip
\textbf{別の柱（%s 番）を取り替えた場合。}
取り替える柱の選び方は、一通りとは限らない。補題4.1が使えるのは、右端にある $\mathsf{A}$ 型の柱（$\mathsf{A}$ 型 2 枚が縦に続く所）で、
上端の行が $a$ の倍数（もとの長さでは $4$ の倍数）であるものである。基本形の右端の列（列 %d〜%d）にある $\mathsf{A}$ 型は、上端が行 %s の %d 枚である。
上端が行 0 の一枚は、下に $\mathsf{A}$ 型が続かないので、柱にならない。2 枚が縦に続く所は、上端が行 %s の四つで、
そのうち上端の行が $4$ の倍数であるのは、行 24（%s 番）と行 %d（上で取り替えたもの）の二つである。
%s 番の柱を取り替えると、この 2 枚は列 %d〜%d へ移り、柱の跡から右へ $\mathsf{B}$ 型 3 枚、上の行 0〜23 に $\mathsf{B}$ 型 %d 枚、
下の行 36〜47 に $\mathsf{B}$ 型 %d 枚が新しく入る（新しく置くのは合わせて %d 枚）。
この場合も、%d 枚による切れ目のない敷き詰めが得られ、置いた回数は同じ %d である。ただし、得られる配置は図8の配置とは異なる。
論文の手順（表6）と \code{build} は、基本形 $D$ から広げるときは、一番下の柱を使う。\par\medskip
以上は、この図を作るプログラムが計算で確かめた。枚数、内訳、柱の上端の行、別の柱の場合の結果は、Lean の定理としても証明してある
（\code{brick_faultfree_lean/BrickFaultFree/PillarChoice.lean}）。\par\medskip
\textbf{この図の作り方。}
この図を作るプログラム（\code{fig8_overlay.py}）は、長方形を論文の図のファイル \code{figs/ex5.tex} から、
重ねる文字を Lean の出力の記録から読む。出力の %d 項のそれぞれに、左上のマス、大きさ、色が同じ長方形が図にちょうど一枚あること、
図に余る長方形がないこと、%d 枚が盤面の $48\times32=%d$ マスを重なりなくちょうど覆うことを確かめてから、図を書き出す。
図8の図は、$2\times3$ の単位で描いたものを $2$ 倍に読む（図の「$16\to32$」「$24\to48$」）。この図では、もとの長さで描いた。\par}
\end{document}''' % (cost,
    nums(W[2]), cost, len(items), cost - len(items), NB, len(base),
    NB - A, NB - 1, R0, M - 1, len(newset),
    nums(W[1]), nums(W[2]), R0 - 1, NB, N - 1, len(W[3]), nums(W[3]),
    len(base), len(newset), len(items), len(base), len(newset), cost, nums(W[2]),
    nums(alt), NB - A, NB - 1, '、'.join(str(r) for r in colA_rows), len(colA_rows),
    '、'.join(str(r) for r in pair_rows), nums(alt), R0,
    nums(alt), N - A, N - 1, len(V[3]), len(V[4]), sum(len(x) for x in V[1:]),
    len(V[0]), costV,
    len(items), len(items), M * N))
doc = '\n'.join(o) + '\n'
open(os.path.join(HERE, 'fig8_overlay.tex'), 'w', encoding='utf-8').write(doc)
# 論文に入れる図 (図 9): 同じ図を、論文の版面に合わせた大きさで figs/overlay.tex に書く
UP = 0.43
pic = doc[doc.index(r'\begin{tikzpicture}'):doc.index(r'\end{tikzpicture}') + len(r'\end{tikzpicture}')]
head = r'\begin{tikzpicture}[x=%.3fcm,y=-%.3fcm]' % (U, U)
if not pic.startswith(head):
    sys.exit('図の書き出しの形が変わった')
pic = r'\begin{tikzpicture}[x=%.3fcm,y=-%.3fcm]' % (UP, UP) + pic[len(head):]
open(os.path.join(HERE, 'figs', 'overlay.tex'), 'w', encoding='utf-8').write('%% fig8_overlay.py が書いたファイル。手で直さない。\n' + pic + '\n')
print('図と出力の対応: %d 項すべて一致 (A 型 %d 枚、B 型 %d 枚、回数 %d)。fig8_overlay.tex と figs/overlay.tex を書いた' % (len(items), nA, len(items) - nA, cost))
