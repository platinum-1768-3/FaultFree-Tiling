# Fault-free tilings of rectangles by a×b bricks: a paper and a Lean 4 proof of Graham's theorem

[日本語の説明は下にあります](#日本語)

A tiling of a rectangular board is *fault-free* if no straight line cuts the board from edge to edge without crossing a brick.

![Left: a fault-free tiling of the 6×5 board by 1×2 bricks. Right: a tiling of the 6×6 board with a fault, shown as a red line.](images/fault_example.svg)

**Theorem (R. L. Graham, 1981).** Let `a`, `b` be coprime positive integers with `a ≠ b`, and let `m, n ≥ 1`. The `m × n` board has a fault-free tiling by `a × b` bricks (rotations by 90° allowed) if and only if either the board is a single brick, or all of the following hold.

1. Each of `a` and `b` divides `m` or `n`.
2. Each of the equations `a x + b y = m` and `a x + b y = n` has at least two solutions in positive integers `(x, y)`.
3. If the brick is 1×2, the board is not 6×6.

This repository contains

- a paper with a self-contained proof (English translation and Japanese original), and
- a formal proof in Lean 4 with Mathlib, without `sorry` and using only the three standard axioms.

The formal proof also covers all positive integers `a`, `b` (coprime or not), the boards of minimum area that have a fault-free tiling with at least two bricks, for coprime `a ≠ b` (`3ab × (ab + a + b)` and its transpose), and a verified procedure that constructs a tiling.

The theorem and the minimum area are known results; no novelty is claimed. The proofs, the Lean code, the checking programs, the text and the English translation were produced by an AI assistant (named in the Notes of the paper) and have not been peer reviewed by humans. What the machine checked is the Lean theorems; the text of the paper, and whether the claims of the paper mean the same as the Lean theorems, were not checked by machine. What was checked and what was not is stated in the Notes at the end of each version of the paper (pages 44–45 and 88–89). The English translation was checked by back-translation and by a line-by-line comparison of the two versions; both were done by the AI assistant.

Author: platinum-1768-3 (a pen name, the same as the GitHub account name). The author is responsible for the content.

## Where to look

| File | What it is |
|---|---|
| [`faultfree_tiling_paper.pdf`](faultfree_tiling_paper/faultfree_tiling_paper.pdf) | The paper, 94 pages. Pages 1–51: English translation. Pages 52–94: Japanese original. Where the two differ, the Japanese version takes precedence. |
| [`BrickFaultFree/Defs.lean`](brick_faultfree_lean/BrickFaultFree/Defs.lean) | All definitions needed to read the statement. |
| [`BrickFaultFree/Main.lean`](brick_faultfree_lean/BrickFaultFree/Main.lean) | The main theorem, `hasFaultFreeTiling_iff`. |
| [`BrickFaultFree/General.lean`](brick_faultfree_lean/BrickFaultFree/General.lean) | The criterion for all positive integers, `hasFaultFreeTiling_iff_all`. |
| [`StatementCheck.lean`](brick_faultfree_lean/StatementCheck.lean) | The definitions and theorems as quoted in the paper, checked by Lean against the library. |
| [`twsf_030407_lean/`](twsf_030407_lean/) | A formalization of the claims of a Taiwanese science-fair project (2014) that the paper compares itself with (Section 9.4). |

Except for this page and the English half of the paper, the documents, logs and code comments are in Japanese, with a short English summary at the top of each `README.md` and a short English description of the main declarations in `Defs.lean`, `Main.lean`, `General.lean` and `Minimal.lean`.

The folder `twsf_030407_lean/BrickFaultFree/` is a copy of `brick_faultfree_lean/BrickFaultFree/`; changes are made on the `brick_faultfree_lean/` side and copied. The works in the bibliography and the Japanese translation of the science-fair project [33] are not included. What `twsf_030407_lean/` contains is the claims of the project restated in Lean and the tiling arrangements read from its tables and figures (lists of numbers); it contains no copy or translation of the text of the project and none of its figures, apart from paraphrases of the claims and a few short quoted phrases.

## How to verify

You need [elan](https://github.com/leanprover/elan) (it installs Lean 4.37.0 automatically; Mathlib is fixed at v4.37.0), git, a network connection and several GB of disk space for each of the two Lean folders (each folder downloads its own copy of Mathlib).

```
cd brick_faultfree_lean
lake exe cache get                    # download the compiled Mathlib (skip it if the server cannot be reached)
lake build                            # ends with "Build completed successfully (2239 jobs)."
lake env lean AxiomCheck.lean         # every declaration depends only on the three standard axioms
lake env lean StatementCheck.lean     # prints nothing if it succeeds
lake env lean EvalExample.lean        # the output shown in Appendix C of the paper
lake env leanchecker BrickFaultFree   # re-checks the compiled proofs with the Lean kernel; prints nothing if it succeeds
```

In `twsf_030407_lean/`, `lake exe cache get` and `lake build` are the same (2254 jobs). The checks there are `lake env lean AxiomCheck.lean` and `lake env leanchecker Twsf030407 BrickFaultFree`; that folder has no `StatementCheck.lean`. The first line of the output of `AxiomCheck.lean` is in Japanese and says how many declarations were examined and that none depends on a non-standard axiom.

`lake build` also compiles the three check files (`AxiomCheck.lean`, `StatementCheck.lean`, `EvalExample.lean`), so it fails if an axiom, the number of declarations or a quoted statement is wrong, and each run of `lake build` prints the result of the axiom check and the output of Example 8.1. The three `lake env lean` commands run the same files one at a time, for comparison with the logs.

The Python programs compare the paper, the figures and the logs with the Lean source, and compare the theorem with exhaustive searches on small boards. They are not part of the proof. Without options, `run_checks.py` needs only Python 3. Keep the three folders side by side under their present names, because the programs read the neighboring folders. Run it in the top folder of the repository.

```
python3 run_checks.py                 # about two minutes; compares the output with the committed logs
python3 run_checks.py --lean          # the Lean checks, after `lake build` in both Lean folders
```

Each line of the output begins with `一致` (match) or `食い違い` (mismatch). A run has succeeded if its last line reads `食い違い 0` (no mismatch) and the exit status is 0. Without `--lean`, the logs of the Lean checks are not compared, and the program says so in its last lines. The programs were run on Linux with Python 3.13 in a UTF-8 locale.

`run_checks.py` also runs negative controls: it alters a copy on purpose and confirms that the checks then fail. Without `--lean`, it weakens the condition of an exhaustive search and alters one formula or one quoted line in a copy of the paper, a figure or the Lean source. With `--lean`, it adds an axiom and a `sorry` to a copy of the library, and a hidden hypothesis to a quoted theorem, and confirms that `AxiomCheck.lean` and `StatementCheck.lean` end with an error.

With `--lean`, `run_checks.py` also runs `brick_faultfree_lean/DepGraph.lean`, which lists which of the Lean theorems corresponding to the numbered claims use which; the run without options compares that list with Figure 2 of the paper (the dependency graph).

[`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs all of the above on GitHub Actions for every push: `lake build` in both Lean folders, then `run_checks.py --lean` and `run_checks.py`. It does not typeset the paper.

To typeset the paper, run `lualatex faultfree_tiling_paper.tex` three times in `faultfree_tiling_paper/`. This needs TeX Live with LuaTeX-ja (`luatexja`, `ltjsarticle`), the Harano Aji fonts and DejaVu Sans Mono (TeX Live 2023 was used). A rebuilt PDF has the same text, but its bytes differ in the creation date and the document ID.

## How to cite, and reporting errors

platinum-1768-3, *Fault-Free Tilings of Rectangles by Rectangular Bricks* (paper and Lean 4 formalization), version 1.0.0 (tag `v1.0.0`), 2026. <https://github.com/platinum-1768-3/FaultFree-Tiling>

Reports of errors are welcome in the Issues of this repository. No other contact is provided.

## License

Copyright 2026 platinum-1768-3.

- Programs and configuration files (`.lean`, `.py`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore`, `.github/workflows/ci.yml`): Apache License 2.0 ([`LICENSE`](LICENSE)).
- The paper and the documents (`.tex`, `.pdf`, `.svg`, figures, `.md`, `.log`): CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/> ([`LICENSE-CC-BY-4.0.txt`](LICENSE-CC-BY-4.0.txt)).
- Not covered by these licenses: tiling arrangements that were read from other works. They are the arrangements from the tables and figures of the science-fair project (reference [33] of the paper) in `twsf_030407_lean/tools/tilings.json`, `twsf_030407_lean/tools/gen_tables.py` and `twsf_030407_lean/Twsf030407/Tables.lean`, and the arrangement of Figure 1 of Robinson's paper (reference [27]), `robinsonFig1` in `BrickFaultFree/Figures.lean` (in both Lean folders). The general formulas in `twsf_030407_lean/Twsf030407/Construction.lean` and `twsf_030407_lean/tools/check_construction.py`, written for this repository to express such arrangements for all `a`, `b`, are covered by the Apache License. The excluded data record, as lists of numbers, the arrangements drawn in those works. The author claims no rights in them; the rights in the original works remain with their respective holders.

The individual files carry no license notice; this section states which license applies.

---

## 日本語

盤面を端から端までまっすぐ切る線が一本もない敷き詰めを、「切れ目のない敷き詰め」という（上の図の左。右は、赤い線が切れ目）。

**定理（R. L. Graham、1981）。** `a`, `b` を互いに素な正の整数で `a ≠ b` とし、`m, n ≥ 1` とする。`m × n` の盤面に `a × b` のブロック（90度の回転も可）による切れ目のない敷き詰めがあるのは、盤面がブロック一枚そのものであるか、次の三つがすべて成り立つとき、かつそのときに限る。

1. `a` も `b` も、`m` か `n` の少なくとも一方を割り切る。
2. `a x + b y = m` も `a x + b y = n` も、正の整数の解 `(x, y)` を二組以上もつ。
3. ブロックが 1×2 のとき、盤面は 6×6 ではない。

このリポジトリは、この定理の自己完結した証明を書いた論文と、その Lean 4 による形式化、検査のプログラムと記録をまとめたものである。形式化は、互いに素でない場合も含むすべての正の整数 `a`, `b` での判定、互いに素で `a ≠ b` のときに、二枚以上のブロックを使う切れ目のない敷き詰めをもつ盤面のうち面積が最小のもの（`3ab × (ab + a + b)` とその転置）、敷き詰めを作る手順の正しさも含む。`sorry` はなく、使っている公理は標準の三つだけである。

- 著者: platinum-1768-3（筆名。GitHub のアカウント名と同じ）。内容の責任は著者にある。
- 定理と最小の面積は既知の結果であり、新しさは主張しない。
- 証明の組み立て、Lean のコード、検査のプログラム、本文、英語訳は、AI アシスタント（名前は論文の付記にある）が作成した。人による査読は受けていない。機械が検査したのは Lean の定理であり、論文の文章と、論文の主張が Lean の定理と同じ意味であるかどうかは、機械による検査の対象ではない。確かめた範囲と限界は、論文の付記（英語版 44〜45 ページ、日本語版 88〜89 ページ）に書いてある。
- 英語訳は、訳し戻し（英語から日本語へ訳し直して原文と比べること）と、二つの版を一行ずつ並べた比較で確かめた。どちらも AI アシスタントが行った。二つの版が食い違うときは、日本語版を正とする。

### 中身

| 場所 | 中身 |
|---|---|
| [`faultfree_tiling_paper/`](faultfree_tiling_paper/) | 論文（`faultfree_tiling_paper.pdf`、94ページ。1〜51ページが英語版、52〜94ページが日本語版）、図、論文と Lean を照合するプログラムとその記録 |
| [`brick_faultfree_lean/`](brick_faultfree_lean/) | 論文の定理の形式化。定理の文面を読むには、[`Defs.lean`](brick_faultfree_lean/BrickFaultFree/Defs.lean)（定義）と [`Main.lean`](brick_faultfree_lean/BrickFaultFree/Main.lean) の `hasFaultFreeTiling_iff`（主定理）を見る |
| [`twsf_030407_lean/`](twsf_030407_lean/) | 台湾の科学展の作品（論文の参考文献 [33]）の主張の形式化（論文の第9.4節）。中の `BrickFaultFree/` は `brick_faultfree_lean/` の写しで、直すときは `brick_faultfree_lean/` の側を直して写す |
| [`run_checks.py`](run_checks.py) | 検査をまとめて走らせ、記録と比べるプログラム |
| [`MAINTAINING.md`](MAINTAINING.md) | 論文や Lean のソースを直すときの手順 |
| [`.github/workflows/ci.yml`](.github/workflows/ci.yml) | 更新のたびに GitHub の上でビルドと検査を走らせる設定 |

三つのフォルダは、この名前のまま並べて置く。検査のプログラムが、隣のフォルダを相対パスで読むためである。

参考文献そのものと、作品 [33] の日本語訳は入っていない。`twsf_030407_lean/` にあるのは、作品の主張を Lean で書き直したものと、作品の表と図から読み取った敷き詰めの配置（数の並び）で、作品の文章の写しや訳文、図は入っていない（主張の言い換えと、短い語句の引用はある）。

### 検証のしかた

コマンドは、上の How to verify のとおりである。`elan`（Lean 4.37.0 が自動で入る。Mathlib は v4.37.0 に固定してある）、`git`、ネットワークへの接続と、二つの Lean のフォルダのそれぞれに数 GB の空き容量が要る（Mathlib は、フォルダごとに取得される）。

- `lake build` は、`brick_faultfree_lean` では 2239 ジョブ、`twsf_030407_lean` では 2254 ジョブで成功する。検査用のファイル（`AxiomCheck.lean`、`StatementCheck.lean`、`EvalExample.lean`）もビルドの対象なので、公理や引用した文面が合わなければ `lake build` が失敗し、ビルドのたびに公理の検査の結果と例8.1 の出力が表示される。`twsf_030407_lean` には `StatementCheck.lean` がなく、`leanchecker` の引数は `Twsf030407 BrickFaultFree` である（コマンドは、そのフォルダの `README.md` の終わりにある）。
- `AxiomCheck.lean` は、すべての宣言が標準の三つの公理だけに依存することを調べる。`StatementCheck.lean` は、論文に引用した定義と定理が Lean のものと一致することを調べる。`leanchecker` は、コンパイル済みの証明を Lean の核に改めて検査させる。後の二つは、成功すると何も表示しない。
- `python3 run_checks.py` は、いちばん上のフォルダで実行する。論文、図、記録と Lean のソースの照合と、小さい盤面での総当たりとの比較をまとめて走らせる（2分ほど）。Python 3 だけで動く。これは証明の一部ではない。`--lean` を付けると、Lean の側の検査を走らせて記録と比べる。表示の各行は「一致」か「食い違い」で始まり、最後の行が「食い違い 0」で終了コードが 0 なら成功である。`--lean` を付けないときは、Lean の側の記録は比べない（そのことを終わりに表示する）。確かめた環境は、Linux、Python 3.13、UTF-8 のロケールである。
- `run_checks.py` は、陰性対照も走らせる。写しをわざと書き換え、検査が失敗することを確かめるものである。`--lean` を付けないときは、総当たりの条件を弱めたものと、論文、図、Lean のソースの写しの式や引用を一つ書き換えたものを試す。`--lean` を付けたときは、ライブラリの写しに公理と `sorry` を足したものと、引用した定理に隠れた仮定を足したものを試し、`AxiomCheck.lean` と `StatementCheck.lean` がエラーで終わることを確かめる。
- `--lean` を付けたときは、`brick_faultfree_lean/DepGraph.lean` も走らせる。論文の番号つきの主張に当たる Lean の定理が、互いにどれを使っているかを表示するもので、`--lean` を付けない検査が、その記録を論文の図 2（依存グラフ）と比べる。
- [`.github/workflows/ci.yml`](.github/workflows/ci.yml) は、更新のたびに、上の検査を GitHub Actions で走らせる設定である（二つの Lean のフォルダの `lake build`、`run_checks.py --lean`、`run_checks.py`）。論文の組版はしない。
- 論文を組み直すには、`faultfree_tiling_paper/` の中で `lualatex faultfree_tiling_paper.tex` を 3 回実行する。TeX Live の LuaTeX-ja（`luatexja`、`ltjsarticle`）、原ノ味フォント、DejaVu Sans Mono が要る（TeX Live 2023 で確かめた）。組み直した PDF は、本文は同じでも、作成日時と ID のバイトが変わる。

それぞれの検査が何を確かめ、何を確かめないかは、各フォルダの `README.md` に書いてある。

### 引用のしかたと、誤りの指摘

引用するときは、著者名（platinum-1768-3）、表題、版（1.0.0。タグは `v1.0.0`）、年（2026）、このリポジトリの URL（<https://github.com/platinum-1768-3/FaultFree-Tiling>）を示す。

誤りの指摘は、このリポジトリの Issues で受け付ける。ほかの問い合わせ先は設けていない。

### ライセンス

Copyright 2026 platinum-1768-3

- プログラムと設定のファイル（`.lean`、`.py`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`、`.gitignore`、`.github/workflows/ci.yml`）: Apache License 2.0（[`LICENSE`](LICENSE)）。
- 論文と文書（`.tex`、`.pdf`、`.svg`、図、`.md`、検査の記録 `.log`）: クリエイティブ・コモンズ 表示 4.0 国際（CC BY 4.0、<https://creativecommons.org/licenses/by/4.0/>。[`LICENSE-CC-BY-4.0.txt`](LICENSE-CC-BY-4.0.txt)）。
- 次の配置は、ほかの著作物から読み取ったもので、上のライセンスの対象に含めない。参考文献 [33] の作品の表と図の配置（`twsf_030407_lean/` の `tools/tilings.json`、`tools/gen_tables.py`、`Twsf030407/Tables.lean`）と、参考文献 [27] の Robinson の論文の図1の配置（二つの Lean のフォルダの `BrickFaultFree/Figures.lean` の `robinsonFig1`）。配置を一般の `a`, `b` の式に書き直した `twsf_030407_lean/` の `Twsf030407/Construction.lean` と `tools/check_construction.py` は、このリポジトリのために書いたものなので、Apache License の対象に含める。対象に含めない配置は、もとの著作物に描かれた配置を、数の並びとして書き取ったものである。著者は、これらについて権利を主張しない。もとの著作物の権利は、それぞれの権利者にある。
- ファイルの一つ一つには、ライセンスの表示を入れていない。区分は、この節のとおりである。
