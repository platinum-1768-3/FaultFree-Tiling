# 論文や Lean のソースを直すときの手順

**In English.** Notes for changing the paper or the Lean source while keeping the two versions of the paper, the copies of the
Lean library and the logs consistent. Readers who only want to verify the result do not need this document.

直し終えたら、`python3 run_checks.py` と `python3 run_checks.py --lean` で、どちらも食い違いがないことを確かめる。出力が変わるはずの変更をしたときは、
出力の違いを読んで確かめてから、`--write` を付けて記録を書き直す (`logs/build.log` は書き直さないので、`lake build` の出力で差し替える)。
Lean を直したときは、`--lean` を先に走らせる (`lean_check.py` と図 9 が、Lean の側の記録を読むため)。
GitHub へ送ると、`.github/workflows/ci.yml` が同じビルドと検査を走らせる。ビルドのジョブの数や宣言の個数が変わる変更をしたときは、記録と説明書の数を直してから送る。`brick_faultfree_lean/README.md` の数は、直していないとそこで失敗する。
いちばん上と `twsf_030407_lean/` の `README.md` の数 (ジョブの数、宣言の個数) は機械では比べないので、忘れずに手で直す。

## 論文を直すとき

1. 日本語版を直したら、英語版の同じ行 (英語版の `%%EN-BODY-BEGIN` から数えて、日本語版の第 1 節の初めの行から数えたのと同じ番目の行) も直し、`en_check.py` を走らせる。
   要旨を直したら、日本語版の表題のページにある短い英語の要旨 (`faultfree_tiling_paper.tex` の `\textbf{Abstract.}` の行) も直す。`en_check.py` は、この行の終わりの文と式が英語版の要旨にもあることだけを比べる。
   行を足したり消したりするときは、二つの版で同じ位置にする。`en_check.py` は文の意味を比べないので、訳した文を直したときは、訳し戻すか、二つの版を並べて読んで確かめる。
2. 図を直すときは、図のファイルではなく、書き出すプログラム (`gen.py`, `fig8_overlay.py`) を直して書き出し、そのあと `python3 en_check.py --write-figs` で `figs_en/` を作り直す。
   例外は、手で描いた図 2 (`figs/dep.tex`) と、原稿の中に直接描いた図 (図 3、図 4 など) で、これらはそのファイルを直す。
   いちばん上の `README.md` の図 `images/fault_example.svg` は、図 1 の (a) と (c) (`figs/d65.tex` と `figs/d66.tex`) を単独で組版し、できた PDF を SVG に変換したものである (文字は輪郭になっている)。
   書き出すプログラムはなく、`run_checks.py` も見ない。図 1 の (a) か (c) を変えたときは、手で作り直す (たとえば、二つの図を並べた原稿を `lualatex` で組版し、`pdftocairo -svg` で変換する)。
3. lualatex で 3 回組版し、ページ数と、はみ出し (Overfull) がないことを確かめる。1 ページ目、英語版の第 10.3 節から付録まで、日本語版の表題のページは、一行増えるだけで切れ目が動く。
   ページ数やページの範囲が変わったら、いちばん上の `README.md` と `faultfree_tiling_paper/README.md` の数字 (付記のページも) も直す。ページ数だけは、組版のあとの `run_checks.py` が比べる。
4. 節、図、式の番号が変わったら、`unnumbered_claims.md`、三つのフォルダの `README.md`、Lean のソースの注釈 (`Algorithm.lean`, `Figures.lean`, `Paper.lean`, `Related.lean`,
   `AxiomCheck.lean`, `StatementCheck.lean`)、`table6_check.py` と `lean_check.py` の注釈にある番号も直す。
5. 引用したコードを変えたら、`StatementCheck.lean` も同じ文面に直す。
6. 付録 C の `build 4 6 48 32` の出力の枠は `logs/eval_example.log` の写し、注意 8.2 の数字は `BrickFaultFree/PillarChoice.lean` の六つの定理、命題 6.4 の証明の 24 枚は `CaseTwo.lean` の `fig68` に対応する。
   どれも `lean_check.py` が比べる。付録 C の見出しのしおり用に手で書いた「例8.1」は、組版した後の `.aux` があるときだけ照合する。

## Lean のソースを直すとき

1. 直すのは `brick_faultfree_lean/` の側である。注釈だけの変更でも、同じファイルを `twsf_030407_lean/BrickFaultFree/` に写し、`twsf_030407_lean/tools/check_vendor.py` で一致を確かめる。
2. 二つのフォルダで `lake build` をやり直し、`logs/build.log` を取り直す。検査用のファイル (`AxiomCheck.lean`, `StatementCheck.lean`, `EvalExample.lean`) もビルドの対象なので、これらが通らなければビルドが失敗する。
3. 宣言を足したり消したりすると、二つの `AxiomCheck.lean` に書いた宣言の個数と合わなくなり、エラーになる。増減が意図したものであることを確かめてから、個数と `README.md` の数字を直す。
4. `lake update` は使わない (`lake-manifest.json` に固定した版が変わる)。
   論文の図 2 (`figs/dep.tex`)、表 9、またはそこに挙げた定理の名前や使い方を変えたら、`brick_faultfree_lean/DepGraph.lean` の中の表を直し、`run_checks.py --lean --write` で `logs/dep_graph.log` を取り直す (`dep_check.py` が、図、表 9、この記録の三つを比べる)。
5. 作品の表の配置 (`Tables.lean`) を書き出し直すときは、`gen_tables.py` の出力をいったん別のファイルに書き、失敗がないことを確かめてから置き換える。
