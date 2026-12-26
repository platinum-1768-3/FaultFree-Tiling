#!/usr/bin/env python3
"""英語版 (faultfree_tiling_paper_en.tex) と日本語版 (faultfree_tiling_paper.tex) の照合。

英語版の本文は、日本語版の本文と一行ずつ対応している (日本語版の第1節の初めの行から
\\end{document} の前の行までと、英語版の %%EN-BODY-BEGIN と %%EN-BODY-END の間)。
要旨も同じ (日本語版の abstract の初めの9行と、英語版の %%EN-ABSTRACT-BEGIN と
%%EN-ABSTRACT-END の間)。この対応を使って、次のことを確かめる。

 1. 行の数が同じで、空行の位置が同じ。
 2. 各行で、式 ($...$)、\\label \\ref \\eqref \\cite \\bibitem \\input の鍵、\\code{...}、\\url{...} が
    同じものを同じ回数だけ含む (英語版の鍵の前置き en: と、定理の環境の名前の前置き EN、
    英語の図のフォルダ figs_en は、取り除いてから比べる)。
 3. lean, leanout の枠の中と、tikzpicture の中、日本語を含まない行は、文字どおり同じ
    (tikzpicture の中で訳した行は下の TIKZ_EN の表、表の幅を英語に合わせた行は下の
    LAYOUT_EN の表のとおりであること)。
 4. 英語版の本文に、かな・漢字・全角の記号が残っていない (参考文献の中国語と日本語の
    書名・人名を除く)。
 5. figs_en/ の三つの図が、figs/ の図から下の FIG_EN の表で作り直したものと同じ。
 6. 各行で、式の外の数字 (節や定理の番号は鍵で比べるので、ページ、年、個数など) が同じものを
    同じ回数だけ含む (英語版で one, two, second などの語に直した10以下の数は、その語があればよい)。
    条件の名前 \\Gone, \\Gtwo, \\Gthree の回数も同じ。
 7. 参考文献の各項目で、確かめ方の印 (〔原文〕〔抽出〕〔未見〕と [original] [extract] [not seen]) が同じ。
 8. 英語版の \\ref などの鍵が、すべて en: で始まる (日本語版の番号を指していない)。
 9. 英語版で、\\Gone などのすぐあとに空白と英字が続かない (空白が消えて「(G1)holds」になる)。
10. 英語版の表題のページの日付が、日本語版の \\date と同じ日。

このプログラムが比べないもの: 文の意味、文の脱落、否定の向き、語の選び方、一行の中での式や番号の順序、
語で書いた数 (「二つ」と two など)。式も数字も鍵も
含まない所の誤りは見つからない。訳した文を直したときは、訳し戻すか、二つの版を並べて
読んで確かめること。英語版でわざと日本語版と変えた所は、下の ADAPT_EN の表にある。

使い方:  python3 en_check.py [--write-figs]
   --write-figs を付けると、figs_en/ の三つの図を figs/ から作り直して書き出す。
食い違いがあれば、終了コード 1。
"""
import collections, os, re, sys
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする

HERE = os.path.dirname(os.path.abspath(__file__))
JA = os.path.join(HERE, 'faultfree_tiling_paper.tex')
EN = os.path.join(HERE, 'faultfree_tiling_paper_en.tex')

# 図の中の日本語と、その訳。figs/ のファイルのこの文字列を置き換えて figs_en/ を作る。
FIG_EN = {
 'dep.tex': [
  ('% 図 2 (依存グラフ)。矢印は dep_check.py が証明中の参照と照合する。節点の名前は \\label の : を - に替えたもの。',
   '% Figure 2 (dependency graph), English version. Made from figs/dep.tex by en_check.py --write-figs. Do not edit by hand.'),
  ('{補題\\ref{lem:band}\\\\上端の二つの幅}', '{Lemma~\\ref{en:lem:band}\\\\top-edge widths}'),
  ('{命題\\ref{prop:G1}\\\\\\Gone の必要性}', '{Proposition~\\ref{en:prop:G1}\\\\necessity of \\Gone}'),
  ('{命題\\ref{prop:G2}\\\\\\Gtwo の必要性}', '{Proposition~\\ref{en:prop:G2}\\\\necessity of \\Gtwo}'),
  ('{命題\\ref{prop:G3}\\\\\\Gthree の必要性}', '{Proposition~\\ref{en:prop:G3}\\\\necessity of \\Gthree}'),
  ('{補題\\ref{lem:D}\\\\基本形 $D$}', '{Lemma~\\ref{en:lem:D}\\\\base tiling $D$}'),
  ('{補題\\ref{lem:Eb}\\\\横幅を $b$ 広げる}', '{Lemma~\\ref{en:lem:Eb}\\\\enlarging the width\\\\by $b$}'),
  ('{補題\\ref{lem:E}\\\\基本形 $E$}', '{Lemma~\\ref{en:lem:E}\\\\base tiling $E$}'),
  ('{補題\\ref{lem:grow}\\\\$a=1$ で縦横に広げる}', '{Lemma~\\ref{en:lem:grow}\\\\enlarging ($a=1$)}'),
  ('{補題\\ref{lem:F}\\\\基本形 $F_1$, $F_2$}', '{Lemma~\\ref{en:lem:F}\\\\base tilings $F_1$, $F_2$}'),
  ('{命題\\ref{prop:I}\\\\$a\\ge2$, $ab\\mid m$}', '{Proposition~\\ref{en:prop:I}\\\\$a\\ge2$, $ab\\mid m$}'),
  ('{命題\\ref{prop:II}\\\\$a\\ge2$, $a\\mid m$, $b\\mid n$}', '{Proposition~\\ref{en:prop:II}\\\\$a\\ge2$, $a\\mid m$, $b\\mid n$}'),
  ('{命題\\ref{prop:one}\\\\$a=1$, $b\\ge3$}', '{Proposition~\\ref{en:prop:one}\\\\$a=1$, $b\\ge3$}'),
  ('{命題\\ref{prop:domino}\\\\$a=1$, $b=2$}', '{Proposition~\\ref{en:prop:domino}\\\\$a=1$, $b=2$}'),
  ('\\gtfamily,above] at (N.north) {必要性};', '\\gtfamily,above] at (N.north) {Necessity};'),
  ('\\gtfamily,above] at (S.north) {十分性};', '\\gtfamily,above] at (S.north) {Sufficiency};'),
  ('{定理\\ref{thm:main}\\\\主定理}', '{Theorem~\\ref{en:thm:main}\\\\main theorem}'),
  ('{系\\ref{cor:nontrivial}\\\\二枚以上の場合}', '{Corollary~\\ref{en:cor:nontrivial}\\\\at least two bricks}'),
  ('{命題\\ref{prop:gcd}\\\\最大公約数で割る}', '{Proposition~\\ref{en:prop:gcd}\\\\dividing by the gcd}'),
  ('{補題\\ref{lem:one}\\\\$1\\times1$ の場合}', '{Lemma~\\ref{en:lem:one}\\\\the $1\\times1$ case}'),
  ('{定理\\ref{thm:general}\\\\すべての $a,b$}', '{Theorem~\\ref{en:thm:general}\\\\all $a,b$}'),
  ('{補題\\ref{lem:bound}\\\\盤面の大きさの下限}', '{Lemma~\\ref{en:lem:bound}\\\\lower bounds on\\\\the board size}'),
  ('{補題\\ref{lem:rep}\\\\解が二組以上の条件}', '{Lemma~\\ref{en:lem:rep}\\\\condition for two\\\\or more solutions}'),
  ('{系\\ref{cor:minimal}\\\\面積が最小の盤面}', '{Corollary~\\ref{en:cor:minimal}\\\\boards of minimum area}'),
 ],
 'ex2.tex': [
  ('{(G1)--(G3) が\\\\成り立つので\\\\存在する\\\\[4pt] （外の棒は (G2)）}',
   '{(G1)--(G3) hold,\\\\so a fault-free\\\\tiling exists\\\\[4pt] (the bars outside\\\\show (G2))}'),
 ],
 'overlay.tex': [
  ('%% fig8_overlay.py が書いたファイル。手で直さない。',
   '%% English version of figs/overlay.tex. Made by en_check.py --write-figs. Do not edit by hand.'),
  ('{列 \\texttt{col}（$0$〜$31$）}', '{column \\texttt{col} ($0$--$31$)}'),
  ('{行 \\texttt{row}（$0$〜$47$）}', '{row \\texttt{row} ($0$--$47$)}'),
 ],
}

# 本文の tikzpicture の中で訳した行 (日本語版の文字列, 英語版の文字列)。
TIKZ_EN = [
 ('{$C_{\\A}$（幅 $ax_0\\le ab$）}', '{\\footnotesize $C_{\\A}$ (width $ax_0\\le ab$)}'),
 ('{$C_{\\B}$（幅 $by_0\\le ab$）}', '{\\footnotesize $C_{\\B}$ (width $by_0\\le ab$)}'),
]

# 表の幅やページの割り付けを英語に合わせるために変えた行 (日本語版の行 -> 英語版で許す行)。
RR = '>{\\raggedright\\arraybackslash}'
LAYOUT_EN = {
 '\\begin{tabular}{@{}lll@{}}': [
  '\\begin{tabular}{@{}' + RR + 'p{0.21\\textwidth}' + RR + 'p{0.52\\textwidth}' + RR + 'p{0.21\\textwidth}@{}}',
  '\\begin{tabular}{@{}ll' + RR + 'p{0.5\\textwidth}@{}}'],
 '\\centering\\small': ['\\centering\\footnotesize'],
 '\\input{figs/overlay.tex}': ['\\scalebox{0.95}{\\input{figs/overlay.tex}}'],
 '{\\small': ['{\\footnotesize'],
 '\\begin{longtable}{@{}l@{\\hspace{8pt}}l@{\\hspace{8pt}}l@{}}': [
  '\\begin{longtable}{@{}' + RR + 'p{0.29\\textwidth}@{\\hspace{8pt}}l@{\\hspace{8pt}}l@{}}'],
}

# 英語版で、内容を英語の読者に合わせて変えた行 (日本語版の行の目印, 英語版にだけない鍵と数字)。
# ここに挙げた分だけ、鍵と数字の食い違いを許す。
ADAPT_EN = [
 # 第1.1節: 訳書の訳語の括弧は、英語版では外した
 ('訳書~\\cite{Gardner}では「断層線なし」', {'cite:Gardner': 1}, []),
 # 文献: 訳書の書誌は、英語版では外した
 ('\\bibitem{Gardner}', {}, ['2016', '13']),
 ('\\bibitem{Golomb2}', {}, ['2014']),
]
MONTHS = {m: str(i + 1) for i, m in enumerate(
    'January February March April May June July August September October November December'.split())}
WORDS = {'1': ['one', 'first', 'single'], '2': ['two', 'second'], '3': ['three', 'third'], '4': ['four', 'fourth'],
         '5': ['five', 'fifth'], '6': ['six', 'sixth'], '7': ['seven'], '8': ['eight'], '9': ['nine'], '10': ['ten']}
MARKS = [('〔原文〕', '[original]'), ('〔抽出〕', '[extract]'), ('〔未見〕', '[not seen]')]

JACH = re.compile(r'[\u3000-\u30ff\u3400-\u9fff\uff00-\uffef]')
ENVS = 'theorem|lemma|proposition|corollary|definition|remark|example'
BAD = []


def bad(msg):
    BAD.append(msg)
    print('食い違い:', msg)


def make_fig(name):
    s = open(os.path.join(HERE, 'figs', name), encoding='utf-8').read()
    for a, b in FIG_EN[name]:
        if s.count(a) != 1:
            bad(f'figs/{name}: 置き換える文字列がちょうど一つではない: {a[:40]}')
        s = s.replace(a, b)
    if JACH.search(s):
        bad(f'figs_en/{name}: 日本語が残る: ' + ''.join(JACH.findall(s))[:30])
    return s


def between(lines, a, b, what):
    try:
        i = lines.index(a)
        j = lines.index(b)
    except ValueError:
        bad(f'英語版に目印 {a} か {b} がない'); sys.exit(1)
    return lines[i + 1:j], i + 2


def strip_en(s):
    """英語版の行から、組み込みのための前置きを取り除く。"""
    s = re.sub(r'\\(label|ref|eqref|pageref|bibitem)\{en:', r'\\\1{', s)
    def cite(m):
        keys = ','.join(k.strip()[3:] if k.strip().startswith('en:') else k.strip() for k in m.group(2).split(','))
        return '\\cite' + (m.group(1) or '') + '{' + keys + '}'
    s = re.sub(r'\\cite(\[[^\]]*\])?\{([^}]*)\}', cite, s)
    s = re.sub(r'\\(begin|end)\{EN(' + ENVS + r')\}', r'\\\1{\2}', s)
    s = re.sub(r'\\input\{figs_en/(dep|ex2|overlay)\.tex\}', r'\\input{figs/\1.tex}', s)
    return s


def segs(s):
    out = re.findall(r'\$[^$]*\$', s)
    for m in re.finditer(r'\\(label|ref|eqref|pageref|bibitem|input)\{([^}]*)\}', s):
        out.append(m.group(1) + ':' + m.group(2))
    for m in re.finditer(r'\\cite(?:\[[^\]]*\])?\{([^}]*)\}', s):
        out.append('cite:' + m.group(1))
    out += re.findall(r'\\code\{[^}]*\}', s)
    out += re.findall(r'\\url\{[^}]*\}', s)
    out += re.findall(r'\\(?:begin|end)\{[^}]*\}', s)
    # 英語版の nonnegative は、日本語版の「$0$ 以上」に当たる
    out += ['$0$'] * len(re.findall(r'\bnonnegative\b', s))
    out += re.findall(r'\\G(?:one|two|three)(?![A-Za-z])', s)
    return collections.Counter(out)


def nums(s):
    """式、鍵、コード、URL の外にある数字。月の名前は数字に直す。"""
    s = re.sub(r'\$[^$]*\$', ' ', s)
    s = re.sub(r'\\gist\[\d+\]', ' ', s)   # 概略の前に確保する行数 (組版の都合で版ごとに違ってよい)
    s = re.sub(r'\\(label|ref|eqref|pageref|bibitem|input|code|url|texttt)\{[^}]*\}', ' ', s)
    s = re.sub(r'\\cite(\[[^\]]*\])?\{[^}]*\}', lambda m: ' ' + (m.group(1) or '') + ' ', s)
    s = re.sub(r'\\(begin|end)\{[^}]*\}(\[[^\]]*\])?(\{[^}]*\})?', ' ', s)
    s = re.sub(r'\b(' + '|'.join(MONTHS) + r')\b', lambda m: ' ' + MONTHS[m.group(1)] + ' ', s)
    s = re.sub(r'(\d)(st|nd|rd|th)\b', r'\1', s)
    s = s.translate(str.maketrans('０１２３４５６７８９', '0123456789'))
    return collections.Counter(re.findall(r'\d+', s))


def compare(ja, en, en_first, name):
    if len(ja) != len(en):
        bad(f'{name}: 行の数が違う (日本語 {len(ja)}、英語 {len(en)})'); return 0
    mode = None
    n = 0
    for k, (x, y0) in enumerate(zip(ja, en)):
        where = f'{name} 英語版の {en_first + k} 行目'
        y = strip_en(y0)
        if (x == '') != (y == ''):
            bad(where + ': 空行の位置が違う')
        m = re.search(r'\\begin\{(lean|leanout|tikzpicture)\}', x)
        if m and mode is None:
            mode = m.group(1)
        if mode:
            x2 = x
            if mode == 'tikzpicture':
                for a, b in TIKZ_EN:
                    x2 = x2.replace(a, b)
            if x2 != y:
                bad(where + f': {mode} の中が違う')
            if re.search(r'\\end\{' + mode + r'\}', x):
                mode = None
            continue
        if not JACH.search(x):
            # 日本語を含まない行は、(G1) のあとの空白の保護を除いて同じ
            if x != y and x != re.sub(r'\\(Gone|Gtwo|Gthree)(\{\}|\\ )', r'\\\1', y) and y not in LAYOUT_EN.get(x, []):
                bad(where + ': 日本語を含まない行が違う')
            continue
        n += 1
        allow_seg, allow_num = collections.Counter(), collections.Counter()
        for mark, a_seg, a_num in ADAPT_EN:
            if mark in x:
                allow_seg.update(a_seg); allow_num.update(a_num)
        d1 = segs(x) - segs(y); d2 = segs(y) - segs(x)
        if d1 - allow_seg or d2:
            bad(where + f': 式か鍵が違う。日本語だけ {dict(d1)}、英語だけ {dict(d2)}')
        e1 = nums(x) - nums(y); e2 = nums(y) - nums(x)
        # 英語で語に直した小さい数 (「2ページ」と two pages、「第2版」と second edition)
        for d in list(e1):
            if any(re.search(r'\b' + w + r'\b', y, re.I) for w in WORDS.get(d, [])):
                del e1[d]
        if e1 - allow_num or e2:
            bad(where + f': 式の外の数字が違う。日本語だけ {dict(e1)}、英語だけ {dict(e2)}')
        for a, b in MARKS:
            if x.startswith('\\bibitem{') and x.count(a) != y.count(b):
                bad(where + f': 文献の印 {a} と {b} の回数が違う')
        if JACH.search(y) and not y.startswith('\\bibitem{'):
            bad(where + ': 日本語が残る: ' + ''.join(JACH.findall(y))[:30])
    return n


def short_abstract(ja, en_abs):
    """日本語版の表題のページにある短い英語の要旨 (\\textbf{Abstract.} の行)。終わりの文と式が、英語版の要旨にもあることを比べる。"""
    rows = [l for l in ja if l.startswith('\\textbf{Abstract.}')]
    if len(rows) != 1:
        return bad('日本語版の表題のページの短い英語の要旨 (\\textbf{Abstract.} の行) が一つでない')
    full = ' '.join(en_abs)
    last = rows[0].rstrip().rsplit('. ', 1)[-1]
    if not last.endswith('.') or last not in full:
        bad('短い英語の要旨の終わりの文が、英語版の要旨にない: ' + last[:60])
    for f in re.findall(r'\$[^$]*\$', rows[0]):
        if f not in full:
            bad('短い英語の要旨の式 %s が、英語版の要旨にない' % f)


def main():
    if set(sys.argv[1:]) - {'--write-figs'}:
        sys.exit('使い方: python3 en_check.py [--write-figs]')
    write = '--write-figs' in sys.argv
    for name in FIG_EN:
        s = make_fig(name)
        p = os.path.join(HERE, 'figs_en', name)
        if write:
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, 'w', encoding='utf-8').write(s)
        elif not os.path.exists(p) or open(p, encoding='utf-8').read() != s:
            bad(f'figs_en/{name} が、figs/{name} から作り直したものと違う')
    ja = open(JA, encoding='utf-8').read().split('\n')
    en = open(EN, encoding='utf-8').read().split('\n')
    b0 = next(i for i, l in enumerate(ja) if l.startswith('\\section{'))
    b1 = next(i for i, l in enumerate(ja) if l.startswith('\\end{document}'))
    a0 = ja.index('\\begin{abstract}') + 1
    en_abs, f1 = between(en, '%%EN-ABSTRACT-BEGIN', '%%EN-ABSTRACT-END', 'abstract')
    en_body, f2 = between(en, '%%EN-BODY-BEGIN', '%%EN-BODY-END', 'body')
    n1 = compare(ja[a0:a0 + len(en_abs)], en_abs, f1, '要旨')
    short_abstract(ja, en_abs)
    n2 = compare(ja[b0:b1], en_body, f2, '本文')
    # 英語版の鍵は、すべて en: で始まる (日本語版の鍵と重ならない)
    for i, l in enumerate(en):
        for m in re.finditer(r'\\(label|bibitem)\{([^}]*)\}', l):
            if not (m.group(2).startswith('en:') or m.group(2).startswith('ja:')):
                bad(f'英語版の {i + 1} 行目: 鍵 {m.group(2)} が en: で始まらない')
    for i, l in enumerate(en):
        for m in re.finditer(r'\\(ref|eqref|pageref)\{([^}]*)\}', l):
            if not (m.group(2).startswith('en:') or m.group(2) == 'ja:start'):
                bad(f'英語版の {i + 1} 行目: 参照の鍵 {m.group(2)} が en: で始まらない (日本語版の番号を指す)')
        for m in re.finditer(r'\\cite(?:\[[^\]]*\])?\{([^}]*)\}', l):
            for k in m.group(1).split(','):
                if not k.strip().startswith('en:'):
                    bad(f'英語版の {i + 1} 行目: 文献の鍵 {k.strip()} が en: で始まらない')
        if re.search(r'\\G(one|two|three) [A-Za-z(]', l):
            bad(f'英語版の {i + 1} 行目: \\Gone などのあとの空白が消える ({{}} を付ける)')
    # 表題のページの日付
    mj = re.search(r'\\date\{(\d+)年(\d+)月(\d+)日\}', '\n'.join(ja))
    me = re.search(r'\{\\large (' + '|'.join(MONTHS) + r') (\d+), (\d+)\\par\}', '\n'.join(en))
    if not (mj and me and (mj.group(1), mj.group(2), mj.group(3)) == (me.group(3), MONTHS[me.group(1)], me.group(2))):
        bad('表題のページの日付が、二つの版で違う')
    print(f'照合した行: 要旨 {len(en_abs)}、本文 {len(en_body)} (うち訳のある行 {n1 + n2})')
    print(f'図: {len(FIG_EN)} 個')
    print(f'食い違い: {len(BAD)}')
    sys.exit(1 if BAD else 0)


if __name__ == '__main__':
    main()
