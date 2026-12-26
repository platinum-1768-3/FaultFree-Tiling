# 論文「長方形ブロックによる切れ目のない敷き詰め」の付属ファイル

**In English.** The paper is `faultfree_tiling_paper.pdf` (94 pages; pages 1–51 are the English translation, pages 52–94 the
Japanese original). This folder also contains its LaTeX source, the figures, and Python programs that compare the paper
with the Lean source and with exhaustive searches on small boards; these programs are not part of the proof. To run
them, use `python3 run_checks.py` in the folder one level up (`table6_check.py`, which also needs Lean, runs with `--lean`). The rest of this document is in Japanese.

論文の本体は `faultfree_tiling_paper.pdf` (94 ページ。1〜51 ページが英語版、52〜94 ページが日本語版)、原稿は `faultfree_tiling_paper.tex` と、
それが読み込む英語版の原稿 `faultfree_tiling_paper_en.tex`。組版は、このフォルダの中で `lualatex faultfree_tiling_paper.tex` を 3 回実行する。
要るものは、TeX Live の LuaTeX-ja (`luatexja`、文書クラス `ltjsarticle`)、原ノ味フォント (`haranoaji`)、DejaVu Sans Mono、`needspace`、`fancyvrb`、`longtable`、`booktabs`、`enumitem`、`caption`、TikZ である (TeX Live 2023、LuaHBTeX 1.17.0 で確かめた)。
組み直した PDF は、本文は同じでも、作成日時と ID のバイトが変わる。
ここにあるプログラムは、定理の文面や構成に書き誤りがないかを確かめるためのもので、証明の一部ではない。
証明と同じ AI アシスタントが書いた。人による査読は受けていない。

英語版は、日本語版の訳である。日本語から英語へ訳し、もとの日本語を見ない読み手が英語から日本語へ訳し戻し、それをもとの日本語と一行ずつ比べて、食い違いを直した (どれも AI アシスタントが行った)。訳し戻した文と比較の記録は、このリポジトリには入れていない。
英語版の本文は、日本語版の本文と一行ずつ対応させてあり、`en_check.py` が、式、参照の鍵、引用したコード、枠の中身、式の外の数字、条件の名前、文献の確かめ方の印、表題の日付が二つの版で同じであることを照合する。
この照合は、文の意味、文の脱落、否定の向き、語の選び方、一行の中での式や番号の順序、語で書いた数 (「二つ」と two など) は比べない。
英語版でわざと日本語版と変えた所 (第 1.1 節の訳書の訳語の括弧と、文献 [14] [17] の訳書の書誌を外したこと) は、`en_check.py` の `ADAPT_EN` の表にある。ほかに、第 2 節の終わりの、文献での用語の説明の一文を英語の読み手に合わせて変え、第 10.3 節に、付属の文書が日本語で書かれていることを断る一文を足してある (どちらも式や番号のない文なので、照合の対象にならない)。
図は二つの版で共通で、日本語を含む三つ (図 2、図 8 の手順 2、図 9) だけ、英語にしたものが `figs_en/` にある。

## ファイル

| ファイル | 内容 |
|---|---|
| `faultfree_tiling_paper_en.tex` | 英語版の原稿。`faultfree_tiling_paper.tex` が `\begin{document}` の直後に読み込む (単独では組版しない)。鍵には `en:` を付けてある |
| `figs_en/` | 日本語を含む三つの図 (`dep.tex`, `ex2.tex`, `overlay.tex`) を英語にしたもの。`python3 en_check.py --write-figs` が `figs/` から作る |
| `en_check.py` | 英語版と日本語版の照合 (行の対応、式、参照の鍵、引用したコード、枠の中身、式の外の数字、条件の名前、文献の印、表題の日付、`figs_en/` の図)。文の意味は比べない。日本語版の表題のページにある短い英語の要旨は、終わりの文と式が英語版の要旨にもあることだけを比べる |
| `figs/` | 図。`dep.tex` (図 2) と `overlay.tex` (図 9。`fig8_overlay.py` が書き出す) のほかは `gen.py` が書き出す |
| `gen.py` | 基本形、敷き詰めを作る手順 (第 8 節)、図 |
| `minimal_check.py` | 系 1.5 (面積が最小の盤面) と総当たりの比較 |
| `noncoprime_check.py` | 命題 7.1 と定理 1.4 (互いに素でない場合) と総当たりの比較 |
| `unnumbered_claims.md` | 番号のない主張、式、図と Lean の定理の対応 |
| `lean_check.py` | 論文に引用したコード、表 9 と `unnumbered_claims.md` の定理名、件数と、Lean のソースの文字の上での照合。台湾の科学展の作品の形式化 (`twsf_030407_lean`) の README.md にある「本研究の論文との対応」の定理名と、そのソースの照合 |
| `lean_geom_check.py` | 基本形の表と図と、Lean の定義の照合 |
| `table6_check.py` | 表 6 (手順の表) の式と、Lean の関数の出力の照合 |
| `dep_check.py` | 図 2 の矢印と、証明の中の参照の照合。Lean の定理どうしの依存関係 (`../brick_faultfree_lean/logs/dep_graph.log`) との照合 |
| `*.log` | 上のプログラムの出力 |
| `fig8_overlay.py` | 図 9 (`figs/overlay.tex`) を書き出す。`figs/ex5.tex` の長方形と `../brick_faultfree_lean/logs/eval_example.log` の項が一枚ずつ対応することを確かめてから書く。別刷りの原稿 `fig8_overlay.tex` も書き出す (`lualatex fig8_overlay.tex` で組版できる) |

## 動かし方

全部をまとめて走らせて記録と比べるには、いちばん上で `python3 run_checks.py` を実行する (Lean を使う `table6_check.py` だけは `--lean` を付けたときに走る)。一つずつ走らせるときは、次のとおり。

Python 3 だけで動く (3.13 で確認。追加のライブラリは使わない)。`table6_check.py` だけは Lean も使う。`brick_faultfree_lean`, `twsf_030407_lean` と、このフォルダ
(`faultfree_tiling_paper`) を並べて置き、このフォルダの中で実行する。時間は目安。

| 調べること | コマンド | 時間 |
|---|---|---|
| 条件と総当たりの比較 (表 8) | `python3 ../brick_faultfree_lean/scripts/crosscheck.py 2 3 20 20` | 5 秒 |
| 構成の検査 | `python3 ../brick_faultfree_lean/scripts/construct.py 2 3 60` | 1 秒 |
| 基本形、手順、図 | `python3 gen.py` (図のファイルを書き直す) | 5 秒 |
| 互いに素でない場合 | `python3 noncoprime_check.py ../brick_faultfree_lean/scripts` | 15 秒 |
| 面積が最小の盤面 | `python3 minimal_check.py 2 3` (記録 `minimal.log` は、ブロックを `1 2`, `1 3`, `1 4`, `1 5`, `2 3` と替えて五回走らせた出力を、順につないだもの) | 1 秒 |
| 論文と Lean の照合 | `python3 lean_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean` (記録 `lean_check.log` は組版のあとの出力。組版の前に走らせると、組版の記録 `.aux` がないので、「しおりの例の番号」の一行だけが違う) | 1 秒 |
| 基本形・図と Lean の照合 | `python3 lean_geom_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean figs` | 1 秒 |
| 表 6 と Lean の照合 | `python3 table6_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean` (先に `brick_faultfree_lean` で `lake build` を済ませる) | 10 秒 |
| 依存グラフの照合 | `python3 dep_check.py faultfree_tiling_paper.tex figs ../brick_faultfree_lean` | 1 秒 |
| 英語版と日本語版の照合 | `python3 en_check.py` (`figs/` の図を作り直したあとは、先に `python3 en_check.py --write-figs`) | 1 秒 |

範囲を大きくすると長くかかる。`crosscheck.py` の 1×3 (一辺 16 まで) は 1 分を超えることがある。
Lean の証明の検査のしかたは `../brick_faultfree_lean/README.md` にある。台湾の作品の形式化の検査のしかたは `../twsf_030407_lean/README.md` にある。

## 調べた範囲

* **総当たりとの比較** (`crosscheck.py`)。`m ≤ n ≤ L` のすべての盤面。`L` は 1×2 が 12、1×3 が 16、2×3 が 20、1×4 が 14、
  3×4 が 22、2×5 が 21、1×1 が 4。一行ずつ埋め、下にはみ出したブロックの形と、それまでにまたがれた縦線の集合を状態として
  すべて試す。`a ≠ b` では食い違いなし。1×1 では 3×3, 3×4, 4×4 の三つが食い違う (定理の仮定の外)。
  3×4 と 2×5 では、範囲に存在する盤面がない。
* **構成** (`construct.py`)。一辺が `L` 以下で条件を満たすすべての盤面 (`m × n` と `n × m` は別に数える) を組み立てて検査。

  | (a, b) | (2,3) | (3,4) | (2,5) | (3,5) | (4,5) | (2,7) | (3,7) | (1,3) | (1,4) | (1,5) |
  |---|---|---|---|---|---|---|---|---|---|---|
  | L | 60 | 70 | 70 | 80 | 90 | 90 | 100 | 40 | 40 | 45 |
  | 盤面の数 | 976 | 477 | 695 | 497 | 380 | 720 | 456 | 627 | 448 | 441 |

* **基本形と手順** (`gen.py`)。基本形 D は `q = 3, 4, 5`、`s = 0, …, 3`、E は `s = 0, …, 3` を、`b ≤ 11` の 31 組の (a, b) で、
  F1, F2 は `b ≤ 13` で調べた。証明で「どの線をどの長方形がまたぐか」と述べた部分も確かめる。各命題の証明のとおりに
  組み立てた 454 個の盤面にも切れ目はない。第 8 節の手順は、14 組の (a, b) で動かした。一辺の上限は、(1,1) が 6、(2,2) が 8、
  (1,2), (2,1) が 16、(1,3) が 18、(1,4) が 20、(2,3), (3,2) が 30、(2,4), (4,2) が 28、(3,4) が 45、(2,5) が 40、(3,5) が 50、
  (4,6) が 60。1242 個の盤面で敷き詰めを出し、13187 個で「存在しない」と答え、定理 1.4 の条件と一致した。
  ブロックを置いた回数は、どの盤面でも枚数の 3/2 倍より少ない (この範囲での最大は 1.14 倍。基本形 E から横だけに広げていくと
  大きくなり、2×3 ブロックの 14×93 で 1.24 倍、9×10 ブロックの 189×1190 で 1.36 倍)。
  手順の正しさと 3/2 倍の見積もりは、Lean でもすべての場合について証明した (`BrickFaultFree/Algorithm.lean` の `build_isSome_iff`, `build_spec`。論文の細かい見積もり `N(1+a/(2b+1))` は `build_cost`)。
  `gen.py` のプログラムは、それとは別に書いたものである。
* **表 6 と Lean** (`table6_check.py`)。表 6 の四つの場合は、(1,2), (1,3), (1,4), (2,3), (2,5), (3,4), (3,5) のブロックで、一辺が
  それぞれ 16, 18, 20, 30, 36, 42, 48 以下の、あてはまるすべての盤面 (360 個、場合との組で 388 通り)。文章の手順のとおりに書いた `gen.py` の
  `algo` と Lean の `build` の比較は、互いに素でない組を含む 9 組の (a, b) の 610 個の盤面 (敷き詰めのない盤面は 7 個に 1 個に間引いた)。
  `algo` は、場合の選び方も `build` と同じ順 (論文の手順 3 に書いた順) にしてある。
  敷き詰めがあるかどうかの答えは 610 個すべてで一致し、敷き詰めのある 326 個のすべてで、敷き詰めと回数まで一致した (一つでも違えば、プログラムが食い違いとして報告する)。
  この段落の個数は、論文には書かず、ここだけにある。`table6_check.py` は、ここの個数を数え直した値と比べ、
  論文の第 10.3 節が「調べたすべての盤面で一致した」と書いていることを確かめる。
* **台湾の科学展の作品** (論文の第 9.4 節)。作品の主張の形式化は、別のフォルダ `twsf_030407_lean` にある (対応表、文面どおりには
  成り立たない箇所と反例、検査の記録は、そのフォルダの README.md)。論文の第 9.4 節は比較の要点だけを述べ、主張ごとの Lean の定理名、
  図の検査の個数、配置の重なりの個数は、その README.md の「本研究の論文との対応」の節にある。`lean_check.py` は、その節に挙げた
  23 個の定理名がそのソースと公理の検査の記録にあること、節の中の数 (27 個、多くて 8 個・14 個・6 個、合わせて 6 か所とかかわるのは 3 か所) と、論文の
  第 9.4 節の「六つ」「一つは定理6」という文面が書き換わっていないことを調べる。数そのものは Lean の定理 (`table6_eq_figG1`,
  `fig38_vs_baseD` など) が確かめている。記述は作品の日本語訳 (非公式訳。公開していない) に基づく。訳を作ったあとに中国語の原本と照合したのは、文面どおりには成り立たない六か所の文面だけである (結果は `../twsf_030407_lean/README.md`)。
* **参考文献の確かめ方**。文献表の印は、〔原文〕が、原本の写しか原文の画面を直接見たもの (Graham、Robinson の冒頭 2 ページ、
  Bower と Michael の第 3 節の 3 件)、〔抽出〕が、取得ツールで取り出した本文、その要約、または AI による訳で確かめたもの、〔未見〕が、題や書誌を、ほかの文献や索引で確かめただけのものである。
  例 1.3 のうち Graham の挙げた例がどこまでかは、原論文の p. 126 の画像で確かめた (11×18、14×15、12×12 の三つ)。
* **Lean の検査の件数** (論文では第 10.3 節。件数は論文には書かず、ここに書く)。全体のビルドは、Mathlib の必要な部分を含めて 2239 ジョブで成功。
  公理を調べた宣言は 1400 個。記録は `../brick_faultfree_lean/logs/`、手順は `../brick_faultfree_lean/README.md`。
* **互いに素でない場合** (`noncoprime_check.py`)。命題 7.1 は、2×2, 3×3, 2×4, 2×6, 3×6 のブロックで、一辺がそれぞれ
  8, 9, 14, 15, 15 以下のすべての盤面 (`m ≤ n`)。二枚以上の切れ目のない敷き詰めがあるのは 2×4 だけで、ほかは「存在しない」側
  だけの確認。定理 1.4 は、(1,1), (2,2), (3,3), (1,2), (2,4), (4,2), (3,6), (2,6), (1,3), (2,3) で、一辺がそれぞれ
  6, 8, 9, 12, 14, 14, 18, 18, 14, 18 以下の、合わせて 1008 個の盤面。
* **面積が最小の盤面** (`minimal_check.py`)。1×2, 1×3, 1×4, 1×5, 2×3 のブロックで、面積が `3ab(ab + a + b)` 以下の
  すべての盤面 (`m ≤ n`、合わせて 1458 個)。このうち 966 個は、面積が `ab` の倍数でないか、ちょうど `ab` なので除かれ、
  残りの 492 個を総当たりで調べた。

## この照合が見ないもの

* `lean_check.py` は文字の照合なので、Lean の `variable` などに隠れた仮定は見つけられない。それは `../brick_faultfree_lean/StatementCheck.lean` で、Lean 自身に確かめさせる。
* 論文の文章 (日本語版も英語版も) と、表 9 と `unnumbered_claims.md` の定理の中身が論文の主張と同じ意味かどうかは、どのプログラムも照合しない。
* 図の中の番号、斜線、目盛り、色のついた線は、`lean_geom_check.py` の対象ではない (比べるのは長方形の位置だけ)。これらは、`gen.py`、`fig8_overlay.py`、
  `en_check.py --write-figs` で図を作り直し、`figs/` と `figs_en/` のファイルと同じになることで確かめる (`run_checks.py` が一時フォルダの中で行う)。
  手で描いた図 2 (`figs/dep.tex`) の矢印は `dep_check.py` が照合する。照合の相手は二つある。一つは、論文の証明の中の番号の参照 (参照の有無だけを見る。参照した主張を実際に使っていること、番号を書かずに使っている主張がないことは、2026 年 12 月に証明を読んで確かめた)。もう一つは、Lean の定理どうしの実際の依存関係 (`../brick_faultfree_lean/DepGraph.lean` の出力) である。論文と Lean は組み立てが三か所で違うので、図の矢印をそのとおりに読みかえてから比べる (読みかえの規則は `dep_check.py` の中と、`../brick_faultfree_lean/README.md` の「論文の主張との対応」に書いた)。論文の原稿の中に直接描いた図 (図 3 など) の飾りは、二つの版を比べるだけで、Lean とは照合しない。
* `gen.py`, `noncoprime_check.py`, `minimal_check.py`, `dep_check.py`, `table6_check.py` には、わざと誤らせた入力を退けることの確認 (陰性対照) が
  入っている。`lean_check.py` と `lean_geom_check.py` は、写しの上で論文、図、Lean の片方だけを書き換えると食い違いを報告することを、`run_checks.py` が毎回確かめる。
* この README の「調べた範囲」の個数のうち、`construct.py` の表、`gen.py` の 454 個・1242 個・13187 個・1.14 倍、`noncoprime_check.py` の 1008 個、`minimal_check.py` の 1458 個は、`run_checks.py` が記録の数と比べる。
  組版の記録 (`.aux`) があるときは、二つの README のページ数 (94) も比べる。ページの範囲 (1〜51、52〜94)、966 個と 492 個、一辺の上限などの、そのほかの数は比べない。
* `crosscheck.py` は、定理の仮定から外れる 1×1 で、予想どおりの三つの食い違いを報告する。これは失敗には数えない。それ以外の食い違いがあれば、終了コード 1 で終わる (ブロック一枚の盤面が総当たりで見つからないときも、食い違いに数える)。

論文や Lean のソースを直すときの手順は、いちばん上の `MAINTAINING.md` にある。
