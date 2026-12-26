# a×b ブロックの切れ目のない敷き詰め — Graham の定理 (Lean 4 による証明)

**In English.** This folder is a Lean 4 (4.37.0, Mathlib v4.37.0) proof of Graham's theorem on fault-free tilings.
The main theorem is `hasFaultFreeTiling_iff` in `BrickFaultFree/Main.lean`; the criterion for all positive integers is
`hasFaultFreeTiling_iff_all` in `BrickFaultFree/General.lean`; the definitions are in `BrickFaultFree/Defs.lean`.
`StatementCheck.lean` restates the definitions and theorems quoted in Section 10 of the paper. How to build and check it is written in the
`README.md` one level up. The rest of this document is in Japanese.

Lean 4.37.0 と Mathlib v4.37.0。このフォルダだけで動く (Mathlib のほかに依存はない)。

**要約**。すべての正の整数 `a`, `b`, `m`, `n` について、`m × n` の盤面に `a×b` ブロック (90 度の回転可) の
切れ目のない敷き詰めがあるための必要十分条件 (`hasFaultFreeTiling_iff_all`) を証明する。`a`, `b` が互いに素で
`a ≠ b` の場合が Graham の定理 (`hasFaultFreeTiling_iff`) である。`a`, `b` が互いに素で `a ≠ b` の場合には、
2 枚以上のブロックを使う切れ目のない敷き詰めをもつ盤面のうち、面積が最小のものも決定する (`minimal_area`)。敷き詰めを実際に作る関数 `build` と、その正しさの証明もある。再現の手順は末尾にある。

証明の組み立て、Lean のコード、この文書は AI アシスタントが作成した。人による査読は受けていない。

## 証明した定理

`BrickFaultFree/Main.lean` の `hasFaultFreeTiling_iff`:

```lean
theorem hasFaultFreeTiling_iff (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b)
    (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨ GrahamCondition a b m n
```

`a`, `b` は互いに素な正の整数で `a ≠ b` (つまり `a = b = 1` ではない) とする。
縦 `m`・横 `n` (`m, n ≥ 1`) の盤面に、`a×b` ブロック (90 度回して置いてもよい) の
切れ目のない敷き詰めが存在するのは、次のいずれかのとき、かつそのときに限る。

* 盤面が `a × b` または `b × a` そのもの (ブロック 1 枚)。
* Graham の条件 `GrahamCondition a b m n`:
  1. `a` も `b` も、`m` か `n` の少なくとも一方を割り切る。
  2. `a x + b y = m` も `a x + b y = n` も、正の整数解 `(x, y)` を 2 組以上もつ。
  3. ブロックが 1×2 のとき、盤面は 6×6 ではない。

### すべての正の整数 `a`, `b` についての判定 (`BrickFaultFree/General.lean`)

```lean
theorem hasFaultFreeTiling_iff_all (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨ (a ≠ b ∧ GeneralCondition a b m n)
```

互いに素であることも `a ≠ b` も仮定しない。`GeneralCondition` は、上の条件 1, 2 と、条件 3 を
「`b = 2a` なら盤面は `6a × 6a` でなく、`a = 2b` なら `6b × 6b` でない」に書き換えたもの (`Defs.lean`)。

| 定理 | 内容 |
|---|---|
| `hasFaultFreeTiling_iff_div_gcd` (`Scale.lean`) | 最大公約数 `d` での帰着: 存在 ⇔ `d` が `m`, `n` を割り切り、全体を `d` で割った盤面とブロックで存在 |
| `hasFaultFreeTiling_self_iff` | `a = b` の場合: 存在 ⇔ `m = n = a` |
| `hasFaultFreeTiling_iff_general` | `a ≠ b` の場合 (互いに素でなくてよい) |
| `exists_nontrivial_faultFree_iff_all` | 2 枚以上使う敷き詰めの形 (`m`, `n` が正であることは仮定しない) |
| `dvd_of_isTiling` | 敷き詰め (切れ目があってもよい) があれば、`a` も `b` も `m` か `n` を割り切る。互いに素であることは仮定しない (de Bruijn 1969 の定理 1 の二次元の場合) |
| `hasFaultFreeTiling_zero_iff` | `m = 0` または `n = 0` の退化した盤面: 定義どおりに読むと、存在 ⇔ `m ≤ 1` かつ `n ≤ 1` (空の敷き詰め) |

### 面積が最小の盤面 (`BrickFaultFree/Minimal.lean`)

`a`, `b` が互いに素で `a ≠ b` のとき、ブロックを 2 枚以上使う切れ目のない敷き詰めをもつ盤面で
面積が最小なのは `3ab × (ab + a + b)` とその転置だけである (論文の系 1.5)。

| 定理 | 内容 |
|---|---|
| `lemma_2_3` (`Bounds.lean`) | 盤面の大きさの下限 (論文の補題 2.3) |
| `exists_minimal` | `3ab × (ab + a + b)` の盤面に、2 枚以上使う切れ目のない敷き詰めがある |
| `exists_minimal_transpose` | 転置した `(ab + a + b) × 3ab` の盤面にもある |
| `minimal_board_iff` | 上の主張を一つの文にまとめた形 (論文の第 10.1 節に引用) |
| `minimal_area` | そのような敷き詰めをもつ盤面の面積は `3ab(ab + a + b)` 以上で、等号はこの盤面と転置だけ |

### 論文の主張との対応 (`BrickFaultFree/Paper.lean`)

論文 (`../faultfree_tiling_paper/`) の定理・命題・補題・系は、すべて Lean の定理に対応する。例と注意は、おもな主張を証明した
(対応表は論文の表 9 と、論文のフォルダの `unnumbered_claims.md`)。`Paper.lean` には、論文の文面に合わせた形のもの (`lemma_4_1`, `proposition_6_3`, `proposition_6_4`) と、
例の盤面についての定理、敷き詰めを作る手順 (論文の第 8 節) で条件 2 を判定する式 (論文の第 2 節の式 (1)。`twoPosReps_iff_least`) を置いた。
論文の基本形 D の `q` はここでは `k`、基本形 F1 の `e` はここでは `c` と書く。

**証明の組み立ての違いと、論文の図 2。** 論文の図 2 (主張の依存関係) の矢印は、Lean の定理どうしの実際の依存関係と、次の三か所を除いて一致する
(`DepGraph.lean` が依存関係を取り出し、論文のフォルダの `dep_check.py` が図と比べる)。

* 論文の表 9 で命題 6.3 の行にある `sufficiency_of_lt` は、命題 6.3 だけの定理ではなく、`a < b` の十分性をまとめた定理である
  (命題 5.2, 5.4, 6.3, 6.4 に当たる `suff_I`, `suff_II`, `hasFaultFreeTiling_one`, `hasFaultFreeTiling_two` を合わせる)。命題 6.3 の証明のうち、
  (G1) と (G2) から基本形の形 (`b ∣ m`, `m ≥ 3b`, `n ≥ 2b + 1`) を出す部分はこの定理の中にあり、論文の形の `proposition_6_3` はこの定理から導く。
  そのため、図 2 の「補題 2.3 → 命題 6.3」は、Lean では補題 2.3 → `sufficiency_of_lt` → `proposition_6_3` になる。
* 図 2 の破線の枠 (必要性、十分性) から主定理への矢印は、Lean では、まとめの定理 `necessity` と `sufficiency` を通る。
* 系 1.2 (`exists_nontrivial_faultFree_iff`) は、主定理を経由せず、`necessity` と `sufficiency` から直接導く (論文の第 10.2 節に書いた違い)。

論文の一つの補題を、Lean では使う形ごとに分けて証明した所がある。後ろの証明は、表 9 に名前のある定理ではなく、同じ内容の別の形を使うことがある。
補題 4.1 (`lemma_4_1`, `extend_b_full`) は、くり返した形の `widenTimes_spec` (もとは `surgery` と `widen_spec`)。
補題 2.3 (`lemma_2_3`) は、(2) だけの `three_mul_le_of_dvd`、(3) の `mul_le_of_dvd_left`、(G1)–(G3) を仮定した形の `GrahamCondition.le`。
補題 2.4 (`one_one_has_fault`) は、`hasFaultFreeTiling_one_one_iff`。また、主定理へ至る道筋では、`b = 2` の場合に (G2) から `m, n ≥ 5` を出すのに
補題 2.3 の (1) を使い、補題 2.2 を使う論文の形は `proposition_6_4` として別に証明してある。

### 敷き詰めを作る手順 (`BrickFaultFree/Algorithm.lean`)

論文の第 8 節の手順 1〜5 を、計算できる関数 `build` として書いた。答えは、敷き詰めと「ブロックを置いた回数 (置き直しを含む)」の組で、
敷き詰めがなければ `none`。回数は、基本形の枚数 (`place`) に、広げるたびに新しく置く枚数 (`widenL`) を足したものとして定義した。
転置と拡大は数えない。文章で書いた手順と `build` が同じ手順であることは、Lean では保証されない (論文のフォルダの `table6_check.py` が、多くの盤面で一致を確かめる)。

| 定理 | 内容 |
|---|---|
| `build_isSome_iff` | `build` が答えを返す ⇔ 切れ目のない敷き詰めがある (`a`, `b`, `m`, `n` は任意の正の整数) |
| `build_spec` | 返した答えは切れ目のない敷き詰めで、置いた回数は枚数以上、枚数の 3/2 倍未満 |
| `build_cost` | 回数のより細かい見積もり: 最大公約数で割ったあとの短い辺を `a'`、長い辺を `b'` とすると、枚数の `1 + a'/(2b'+1)` 倍未満 |
| `card_widen` | 一回広げると、`a` 枚を取り除き、`m/a + a` 枚を置き、枚数は `m/a` 増える |
| `good_caseD`, `good_caseE`, `good_caseF`, `good_caseTwo` | 論文の表 6 の四つの場合のそれぞれの正しさ (二つ以上の場合にあてはまるときも、どれを使ってもよい) |
| `xi_spec`, `grahamTest_iff` | 条件の判定に使う `ξ(l)` と、条件 (G1)〜(G3) の判定の正しさ |
| `widen_spec` (`Surgery.lean`) | 右端の柱を取り替えて横幅を `b` 広げる操作 `widen` の正しさ |

### 図の配置と表 8 (`BrickFaultFree/Figures.lean`)

論文の図 1 (c), 3, 4, 8 の配置を一覧として書き、図の説明文の主張を証明した (`fig66_spec`, `fig3_spec`, `fig4_spec`, `fig8_step2`〜`fig8_step4`)。
`build 4 6 48 32` の値が図 8 の配置と 66 回になること (`build_four_six_48_32`)、Robinson の図 1 と基本形 D の比較
(`robinsonFig1_spec`。図は目で読み取った)、付録 A の表 8 の「存在」の個数 (`table8`, `table8_one_one`) も証明した。

### 先行研究と関係する主張 (`BrickFaultFree/Related.lean`)

| 定理 | 内容 |
|---|---|
| `isGreatest_not_twoPosReps` | `a x + b y = n` が正の整数解を 2 組以上もたない最大の `n` は `2ab` |
| `exists_isTiling_iff` | 切れ目を許す場合の判定 (Klarner の系) |
| `exists_fault_of_two_le_card` | 2 枚以上で敷き詰められる盤面には、切れ目のある敷き詰めが必ずある |
| `dvd_of_rect_partition` (`Weight.lean`) | 盤面を、どれも少なくとも一辺が `d` の倍数である長方形に分けられれば、盤面の少なくとも一辺も `d` の倍数 (条件 1 の証明に使う) |
| `hasFaultFreeTiling_iff_of_two_mul_lt` | 両辺が `2ab` より大きい盤面では、条件 1 と 3 だけで判定できる (論文の注意 2.6) |
| `robinson_lemma_2`, `robinson_lemma_3`, `dvd_of_robinson_lemma_3` | Robinson の Lemma 2, 3 と、Lemma 3 から条件 1 が出ること。証明は条件 1, 2 からで、Robinson の証明とは違う |
| `graham_original` | 原論文の定理の形 (`m n > a b` を仮定) |
| `minimal_baseD`, `minimal_baseF1` | 面積が最小の盤面は、基本形 D か F1 の盤面 |
| `area_lt_scherer` | `a ≥ 2` では、最小の盤面は Scherer が予想した長方形より小さい (予想の内容は Robinson の論文の p. 372 による) |

### 互いに素な場合の言い換えと系 (`Main.lean`)

| 定理 | 内容 |
|---|---|
| `exists_nontrivial_faultFree_iff` | ブロックを 2 枚以上使う切れ目のない敷き詰めがある ⇔ Graham の条件 (「自明でない敷き詰め」の形) |
| `hasFaultFreeTiling_iff_graham` | 盤面がブロック 1 枚ぶんでないとき: 存在 ⇔ Graham の条件 |
| `necessity` | 存在し、盤面がブロック 1 枚ぶんでなければ Graham の条件 (`a ≠ b` の仮定は不要) |
| `sufficiency` (`Sufficiency.lean`) | Graham の条件を満たせば存在 |
| `twoPosReps_iff` (`Necessity.lean`) | 条件 2 の言い換え: 正の解が 2 組 ⇔ `n = a x + b y + a b` (`x, y ≥ 1`) と書ける |
| `one_one_counterexample` | `a = b = 1` では文面が成り立たないこと (3×3 が反例) |
| `not_hasFaultFreeTiling_two_three_twelve` | 例: 2×3 ブロックでは 12×12 に切れ目のない敷き詰めはない |
| `hasFaultFreeTiling_one_two`, `grahamCondition_one_two_iff` | 1×2 の場合の書き直し: 面積が偶数・両辺 5 以上・6×6 でない |

## 定義 (`BrickFaultFree/Defs.lean`)

* マスは `(行, 列)` の自然数の対。盤面 `board m n` は行 < m、列 < n のマスの集合。
* ブロック `Brick` は `(row, col, rot)`。左上のマスが `(row, col)`。
  `rot = false` なら縦 `a`・横 `b`、`rot = true` なら 90 度回して縦 `b`・横 `a` に置く。
* `IsTiling a b m n T`: ブロックの有限集合 `T` について、どのブロックも盤面からはみ出さず、
  盤面のどのマスもちょうど 1 枚のブロックに覆われる。
* `FaultFree a b m n T`: 内部の縦線 (0 < k < n) も横線 (0 < k < m) も、少なくとも 1 枚のブロックに
  またがれている。ブロックが縦線 `k` をまたぐとは `col < k < col + 横の長さ`。
* `HasFaultFreeTiling a b m n`: `IsTiling` かつ `FaultFree` である `T` が存在する。
* `TwoPosReps a b n`: `a x + b y = n` の正の整数解が 2 組以上ある (解の組が異なることまで定義に書いてある)。
* `GrahamCondition a b m n`: 互いに素で `a ≠ b` のときの、上の条件 1〜3。条件 3 は `(a, b) = (1, 2)` と `(2, 1)` の両方で 6×6 を除く。
* `GeneralCondition a b m n`: 互いに素とは限らない `a ≠ b` のための条件。条件 1, 2 は同じで、条件 3 を
  「`b = 2a` なら `6a × 6a` でなく、`a = 2b` なら `6b × 6b` でない」とする。互いに素なら `GrahamCondition` と同値
  (`generalCondition_iff_of_coprime`)。

定義は `a = 0` や `b = 0` でも書けるが、そのときは面積 0 のブロックが線をまたぐことになり、意味をなさない。
主な定理はどれも `0 < a`, `0 < b` を仮定する。`a = b` のときは、`rot` だけが違う同じ置き方を別の要素として区別する。
敷き詰めの有無には影響しないが、個数を数えるときには注意が要る。

## 出典と、引用した文面との違い

* 定理は R. L. Graham, "Fault-Free Tilings of Rectangles", *The Mathematical Gardner* (1981), pp. 120–126 の
  p. 125 の定理による。形式化は MathWorld の「Fault-Free Rectangle」の項目の要約をもとに行い、
  あとで原論文と照合して、条件 1〜3 が一致することを確かめた。
* 原論文は、一般の場合の証明を読者に委ねている (p. 125)。ここでの証明は、この形式化のときに組み立て、あとで短くしたものである。
  そのうち条件 2 の必要性の証明は、Robinson の論文の冒頭 2 ページを参照したあとで、同じ考え方のものに差し替えた。
  先行研究と独立に得た証明だとは主張しない (論文の第 9 節と付記)。
  * 条件 1 が必要なことは、N. G. de Bruijn, "Filling boxes with bricks", *Amer. Math. Monthly* 76 (1969), pp. 37–40 の
    定理 1 の二次元の場合にあたる。ここでの証明は、マスに重みをつけて和をとるもの (de Bruijn の証明も、マスごとに 1 の累乗根を割り当てて和をとる)。
  * 条件 2 の必要性 (`exists_wide_band`) は、P. J. Robinson (1982) の Lemma 1 と同じ考え方による。
  * 6×6 の除外は Golomb と Jewett の議論 (原論文 p. 123) と同じ。1×2 の場合の判定は、S. W. Golomb, *Polyominoes*
    第 2 版 (1994) の第 2 章にもある (原本では未確認。論文の参考文献を参照)。
* `a`, `b` が互いに素で `a, b ≥ 2` の場合の完全な判定と、最小の面積 `3ab(ab + a + b)` は、P. J. Robinson (1982),
  "Fault-free rectangles tiled with rectangular polyominoes", pp. 372–377 でも得られている
  (`1×b` の最小の面積は K. Scherer による、と同論文にある)。参照できたのは冒頭の 2 ページだけで、証明全体は比べていない。
* 一般の `a × b` (`2 ≤ a < b`、互いに素) の場合に証明を与えたとする先例に、台湾の第 54 回中小学科学展覧会 (2014 年) の中学生の作品
  (作品 030407「矩形中無貫穿線之研究與探討」。論文の参考文献 [33]) がある。この形式化ができたあとの文献検索で見つけた。そのあとで全文の日本語訳 (非公式、AI が作成) を読み、番号つきの主張を
  Lean で確かめた (別のフォルダ twsf_030407_lean。論文の第 9.4 節)。訳を作ったあとに中国語の原本と照合したのは、文面どおりには成り立たない六か所の文面だけである。
* 定理の文に対して、定義を明確にするために加えたこと:
  * 「自明でない」は「ブロック 1 枚だけではない」と解釈した。主定理ではブロック 1 枚の盤面
    (`a × b`, `b × a`) を別の選択肢として書き、`exists_nontrivial_faultFree_iff` では
    「2 枚以上」として書いた。
  * `a = b = 1` は除いた (`a ≠ b` の仮定)。原論文も本文 (p. 124) で除いている。この場合は条件 1〜3 だけでは十分でない
    (`one_one_counterexample`: 1×1 のブロックはどの線もまたがない)。
  * 主定理は `m, n ≥ 1` を仮定する (「2 枚以上」の形では、どちらの側からも出るので仮定しない)。`m = 0` または `n = 0` の場合は `hasFaultFreeTiling_zero_iff` に分けた。
* Python の総当たり (`scripts/crosscheck.py`) で、`a`, `b` が互いに素な場合の小さい盤面について「切れ目のない敷き詰めの有無」と
  「条件 1〜3」が一致することを確かめた (`logs/crosscheck.log`)。食い違いは `a = b = 1` だけ。
  ただし 3×4 と 2×5 では、調べた範囲に 2 枚以上で存在する盤面がなく、「存在しない」側だけの確認になっている。
  これは証明ではなく、定理の文面が意図どおりかの突き合わせ。

## 証明の筋

以下、`A` = 回したブロック (横 `a`・縦 `b`)、`B` = 回していないブロック (横 `b`・縦 `a`)。

### 必要性 (`Weight.lean`, `Necessity.lean`)

1. **行の式** (`row_eq`)。行 `r` にかかる `A` が `x` 枚、`B` が `y` 枚なら `a x + b y = n`。
2. **条件 1** (`dvd_of_rect_partition`, `Weight.lean`)。`b = 1` なら明らかなので、`b ≥ 2` とする。整数 `i` の重みを、`b` で割った余りが `0` なら `1`、`b - 1` なら `-1`、ほかは `0` とし、
   マス `(i, j)` に重みの積をつける。どのブロックも一辺が `b` なので重みの和は `0` で、盤面全体の和も `0` になる。`b ∤ m` かつ `b ∤ n` なら
   全体の和は `1` なので矛盾する。`a` についても同様。互いに素であることは使わない。
3. **帯の補題** (`exists_wide_band`)。切れ目がなく、盤面がブロック 1 枚ぶんでなければ、行 0 には両方の向きがかかり
   (`single_of_one_key`)、どちらかの向きの幅の和は `a b` より大きい。どちらも `a b` 以下なら、行 0 で `A` が占める列と
   `B` が占める列は、どの行でもそれぞれ一種類 (向きと上端の行の組) のブロックだけで埋まり、境目の縦線が切れ目になる。
4. **条件 2** (`twoPosReps_width`)。3 から `n = a x + b y + a b` (`x, y ≥ 1`) と書けるので、正の解が 2 組とれる
   (`twoPosReps_iff`)。縦の長さ `m` については転置して同じ議論 (`twoPosReps_height`)。
5. **条件 3** (`not_hasFaultFreeTiling_one_two_six_six`, `CaseTwo.lean`)。1×2 の 6×6 では、どの行でも縦置きの枚数が偶数なので、
   横線をまたぐ縦置きのブロックは、どの線でも偶数枚である。切れ目がなければ縦置きは 10 枚以上、転置して横置きも
   10 枚以上となり、18 枚に反する。

### 十分性 (`Tiles.lean`, `Surgery.lean`, `BaseD.lean`, `CaseI.lean`, `CaseII.lean`, `CaseOne.lean`, `Sufficiency.lean`)

道具:

* `fill a b ρ y x p q`: 同じ向きのブロックを縦 `p` 枚・横 `q` 枚の格子に並べたもの。長方形をちょうど敷き詰め
  (`tiles_fill`)、格子の継ぎ目でない線はまたがれる (`fill_crossesV`, `fill_crossesH`)。
* **右端の手術** (`surgery`)。切れ目のない敷き詰めの右端の「柱」を取り除き、横に広げた長方形を別の埋め方で
  埋め直し、上下に帯を足す。
  * `widen`: 右端の `A` `a` 枚の柱を「`B` `b` 枚の柱 + `A` `a` 枚の柱」に替えて、横を `b` 広げる (`a < b`)。
  * `a = 1` の場合に縦を伸ばすときは、転置して同じ補題を使う。

`a < b` として (逆の場合は `a` と `b` を入れ替える)、場合分けは次のとおり。`c = a b`。

* **場合 I** (`a ≥ 2`, `ab ∣ m`; `CaseI.lean`)。基本形 D = `k c × (c + a + b + a s)` (`k ≥ 3`, `s ≥ 0`) を 11 個の長方形に分けて
  格子で埋めたもの (`BaseD.lean` の冒頭に一覧)。`widenTimes` で横を `b` ずつ `t` 回伸ばし、`k c × (c + a + b + a s + b t)` を得る。
* **場合 II** (`a ≥ 2`, `a ∣ m`, `b ∣ n`; `CaseII.lean`)。基本形 E = `(2c + a + a s) × (2c + b)`: `B` の格子のうち 4 か所の
  `c × c` の正方形を `A` で埋め直した形 (風車形) を、縦に `a s` 伸ばしたもの (11 個の長方形)。`widenTimes` で横を `b` ずつ伸ばす。
* **`a = 1`, `b ≥ 3`** (`CaseOne.lean`)。基本形 F1 = `3b × (2b + e)` (`1 ≤ e ≤ b - 1`, 11 個の長方形) と
  F2 = `3b × 3b` (13 個)。どちらも 180 度回しても変わらない形なので、線は前半だけ調べればよい (`faultFree_of_rot180`)。`widenTimes` で横も縦も `b` ずつ伸ばす。
* **`a = 1`, `b = 2`** (`CaseTwo.lean`)。基本形 F1 (`b = 2`, `e = 1` で 6×5) と、論文の図 1 (b) の 6×8 の
  敷き詰めから、`grow` (補題 6.1) で縦横を 2 ずつ伸ばす。
* 残りの場合 (`ab ∣ n`、`b ∣ m` かつ `a ∣ n`) は転置。

### 互いに素でない場合と `a = b` の場合 (`Scale.lean`, `General.lean`)

* `d` を最大公約数とする。どの敷き詰めでもブロックの左上の行と列、`m`, `n` は `d` の倍数なので、
  全体を `d` で割った敷き詰めに移せる。切れ目の有無は変わらない (`hasFaultFreeTiling_iff_div_gcd`)。
* `a ≠ b` なら、割った後の互いに素な組に主定理を使う (`hasFaultFreeTiling_iff_general`)。
* `a = b` なら、割った後は 1×1 で、どの線もまたげないので盤面はブロック 1 枚に限る (`hasFaultFreeTiling_self_iff`)。

## 検査の結果

記録は `logs/` にある。いちばん上の `python3 run_checks.py --lean` で、下の Lean の検査をまとめて走らせ、記録と比べられる。

* `lake build`: 成功 (2239 ジョブ、`logs/build.log`)。対象は、ライブラリ (`BrickFaultFree/` の 22 個のファイル) と、検査用の三つのファイル
  (`AxiomCheck.lean`, `StatementCheck.lean`, `EvalExample.lean`) である。検査用のファイルも対象なので、公理か宣言の個数が違うとき、論文に引用した文面が
  ライブラリと合わないときは、`lake build` が失敗する。また、`lake build` のたびに、公理の検査の結果と例 8.1 の出力が表示される。
  `lakefile.toml` の `allowNonModules = true` は、Mathlib の import についての定型の警告 (`module` を付けるよう勧めるもの) を出さないための設定である。
* `lake env lean AxiomCheck.lean` (`logs/axioms.log`): ライブラリのファイルに含まれるすべての宣言
  (`private` のものも含む 1400 個。ソースに書いた定理は 285 個で、残りは定義と、Lean が自動で作るもの) を調べ、`propext`, `Classical.choice`,
  `Quot.sound` 以外の公理に依存するものがあるか、宣言の個数が 1400 と違えばエラーになる。主定理と、論文の表 9 と `unnumbered_claims.md` に挙げた定理のすべてを含む 137 個に
  ついては、依存する公理を表示する (注意 8.2 の根拠の `PillarChoice.lean` の六つも含む)。`sorry`・追加の公理・`native_decide` は使っていない。
  陰性対照: いちばん上の `run_checks.py --lean` が、このフォルダの写しの上で、`Related.lean` の末尾に公理 `negControlAx : (0 : Nat) = 1` とそれを使う定理、
  `sorry` で証明を省いた定理を加えてビルドし、この検査が「標準以外の公理に依存する宣言」のエラーで終わり、その中に二つの定理の名前があることを、毎回確かめる。
* `lake env leanchecker BrickFaultFree` (`logs/leanchecker.log`): このライブラリのコンパイル済みの宣言を Lean の核に
  改めて検査させ、問題がないことを確かめた。Lean に付属の道具で、核の検査を飛ばして登録された誤った宣言を検出する
  (`AxiomCheck.lean` では見つからない)。独自の公理は検出しないので、`AxiomCheck.lean` と合わせて使う。
  Mathlib と Lean 本体の宣言は検査し直さない。
* `lake env lean EvalExample.lean` (`logs/eval_example.log`): `build 4 6 48 32` の値を表示する。ブロック 64 枚 (`rot = true` が 22 枚、
  `false` が 42 枚) の一覧と回数 66 が返る。値は有限集合なので、表示のための関数 `listing` で行と列の順に並べている (`listing` は証明には使っていない)。
  二つ目の出力 `some (64, 64)` は集合の枚数と一覧の長さ、三つ目の `some true` は `scaleT 2 fig8` と等しいことを示す
  (同じことは定理 `build_four_six_48_32` として証明してある)。このファイルはライブラリの外にあるが、全体のビルドの対象である (定理を含まないので、公理の検査と `leanchecker` の対象ではない)。
* `lake env lean DepGraph.lean` (`logs/dep_graph.log`): 論文の番号つきの定理・補題・命題・系 (21 個) に当たる定理と、必要性と十分性をまとめる定理について、
  それぞれが (補助の定理や定義を通して) ほかのどれを使っているかを、Lean の中で取り出して表示する。論文のフォルダの `dep_check.py` が、これを論文の図 2 の
  矢印と比べる (上の「証明の組み立ての違いと、論文の図 2」の三か所を読みかえたうえで、36 本が一致する)。主張と定理の対応は、このファイルの中の表に書いてあり、
  論文の表 9 と合っていることも `dep_check.py` が確かめる。このファイルは定理を含まず、全体のビルドの対象ではない。
* `BrickFaultFree/PillarChoice.lean`: 例 8.1 を 2 で割った大きさ (2×3 ブロック、基本形 D は 24×13 で 52 枚) についての六つの定理。
  論文の注意 8.2 の根拠で、論文の表 9 に載せてある。ライブラリの一部なので、全体のビルド、`AxiomCheck.lean`、`leanchecker` の対象である。
  `pillar_bottom`: `build` が使ういちばん下の柱 (上端が行 18) を取り替えると、新しく 14 枚を置いて `fig8` (64 枚) になる。
  `pillar_bottom_new`: その 14 枚の内訳 (`B` 型 3 枚、`A` 型 2 枚、`B` 型 9 枚)。
  `right_column_A`: 右端の列の `A` 型は、上端が行 0, 9, 12, 15, 18, 21 の 6 枚である。
  `pillar_rows`: `A` 型 2 枚が縦に続く所 (柱) の上端の行は 9, 12, 15, 18 の四つで、そのうち 2 の倍数は 12 と 18 の二つである。
  `pillar_upper`: 上端が行 12 の柱も補題 4.1 (`widen_spec`) の条件を満たし、取り替えると、24×16 の切れ目のない敷き詰め (64 枚、
  新しく置くのは同じ 14 枚) になるが、`fig8` とは違う配置である。この柱について定理が述べるのは、基本形が 52 枚であること (`pillar_bottom` の側) と、
  新しく置くのが 14 枚であることまでで、論文の注意 8.2 の「置いた回数も 66」は、その和である。
  `other_case`: 手順 3 で表 6 の一番上の場合 (`caseD`) を選ぶと `fig8` で置いた回数は 66、`m`, `n` を入れ替えて二番目の場合 (`caseE`) を選ぶと、
  64 枚による切れ目のない別の配置で、置いた回数は 70 になる。
* `lake env lean StatementCheck.lean` (`logs/statement_check.log`): 論文の第 10 節に引用した定義と定理を同じ文面で書き直したファイル (`Brick` は項目だけを確かめる)。定義はライブラリのものと
  一致すること (`rfl`)、定理は見えている仮定だけからライブラリの定理で導けることを Lean に確かめさせる。何も表示せずに終われば成功。
  陰性対照: `run_checks.py --lean` が、このフォルダの写しの上で、定理 `minimal_board_iff` に隠れた仮定 (`[Fact False]`) を足してビルドし、この検査がエラーで終わることを、毎回確かめる
  (隠れた仮定は、`AxiomCheck.lean` では見つからない)。定義に条件を足す、`Brick` に項目を足す、という書き換えでもエラーになることは、一度だけ手で確かめた (記録は残していない)。
* Lean とは別の突き合わせ (証明ではない):
  * `scripts/crosscheck.py a b P Q`: `P` 行 `Q` 列までの盤面のうち、行数が列数以下のものの総当たりと条件 1〜3 の比較
    (`logs/crosscheck.log`)。残りは転置で同じことになる。
    例: `python3 scripts/crosscheck.py 2 3 20 20`。
  * `scripts/construct.py a b L`: 十分性の構成を、一辺 `L` までの盤面について Python で実際に組み立てて検査。
    互いに素で `a < b` の組だけに使える。1×2 は 6×8 の敷き詰めも使うので対象外とし、
    論文のフォルダの `gen.py` で確かめた。
    例: `python3 scripts/construct.py 2 3 60`。
    (2,3), (3,4), (2,5), (3,5), (1,3), (1,4), (1,5), (4,5), (2,7), (3,7) について、条件を満たす
    一辺 40〜100 までの全盤面で通過 (`logs/construct.log`)。

## ファイル

| ファイル | 内容 |
|---|---|
| `BrickFaultFree/Defs.lean` | 定義 |
| `BrickFaultFree/Basic.lean` | 基本補題、転置、180 度の回転、`a` と `b` の入れ替え |
| `BrickFaultFree/Weight.lean` | 必要性 (条件 1): マスの重み |
| `BrickFaultFree/Necessity.lean` | 必要性 (条件 2)、枚数と面積 |
| `BrickFaultFree/Bounds.lean` | 条件の対称性、盤面の大きさの下限 (論文の補題 2.3) |
| `BrickFaultFree/Tiles.lean` | 領域の敷き詰め、格子埋め |
| `BrickFaultFree/Surgery.lean` | 右端の手術 |
| `BrickFaultFree/BaseD.lean`, `CaseI.lean` | 基本形 D と場合 I |
| `BrickFaultFree/CaseII.lean` | 基本形 E と場合 II |
| `BrickFaultFree/CaseOne.lean` | 基本形 F1, F2 と `a = 1` の場合、縦横を広げる補題 6.1 |
| `BrickFaultFree/CaseTwo.lean` | 1×2 の場合: 十分性と 6×6 の除外 |
| `BrickFaultFree/Sufficiency.lean` | 十分性の場合分け |
| `BrickFaultFree/Main.lean` | 主定理、系、1×2 の場合の書き直し |
| `BrickFaultFree/Scale.lean` | 拡大と、最大公約数での帰着 |
| `BrickFaultFree/General.lean` | `a = b` の場合、条件 1 の必要性のまとめ、すべての正の整数についての判定 |
| `BrickFaultFree/Paper.lean` | 論文に書いた形の補題・例・注意、第 2 節の判定式 |
| `BrickFaultFree/Minimal.lean` | 面積が最小の盤面 |
| `BrickFaultFree/Algorithm.lean` | 敷き詰めを作る手順 (計算できる関数) と、その正しさ |
| `BrickFaultFree/Figures.lean` | 図の配置、Robinson の図 1 との比較、表 8 の個数 |
| `BrickFaultFree/Related.lean` | 先行研究と関係する主張 |
| `BrickFaultFree/PillarChoice.lean` | 例 8.1 の置いた回数、取り替える柱の選び方、手順 3 の場合の選び方についての六つの定理 (論文の注意 8.2) |
| `StatementCheck.lean` | 論文の文面の検査。**何が証明されたかを知るには、このファイルを読めばよい** |
| `AxiomCheck.lean` | 公理の検査 |
| `DepGraph.lean` | 論文の番号つきの主張に当たる定理が、互いにどれを使っているかを表示する (論文の図 2 との照合のため。記録は `logs/dep_graph.log`)。定理を含まず、ビルドの対象ではない |
| `EvalExample.lean` | 論文の例 8.1 について `build 4 6 48 32` を計算し、返った値を表示する (論文の付録 C に載せた出力。記録は `logs/eval_example.log`) |
| `scripts/` | Python での突き合わせ (`crosscheck.py`, `construct.py`) |
| `logs/` | 検査の記録 |

## 再現の手順

用意するもの: Lean の版を管理する `elan` (`lean-toolchain` に書いた版が自動で入る)、`git`、ネットワークへの接続、
数 GB の空き容量。以下を、このフォルダ (`brick_faultfree_lean`) の中で実行する。

```
lake exe cache get              # ビルド済みの Mathlib を取得
lake build                      # 全体をビルド
lake env lean AxiomCheck.lean   # 公理の検査
lake env lean StatementCheck.lean   # 論文の文面との一致の検査
lake env lean EvalExample.lean   # 例 8.1 の出力 (論文の付録 C)
lake env leanchecker BrickFaultFree   # コンパイル済みの証明を、Lean の核に改めて検査させる (20 秒ほど)
```

成功すると、2 行目は、公理の検査の結果と例 8.1 の出力に続けて、終わりに `Build completed successfully (2239 jobs).` と表示する。3 行目は「1400 個の宣言を調べ、標準以外の公理への
依存はなかった」に続けて定理ごとの公理を表示し、4 行目と 6 行目は何も表示せずに終わる。5 行目は `build 4 6 48 32` の値 (一覧と回数) を表示する。
3 行目から 5 行目は、2 行目のビルドでも走る。ここでは、出力を記録 (`logs/`) と比べるために、一つずつ走らせる。
論文の図 2 との照合に使う `lake env lean DepGraph.lean` は、ビルドの対象ではないので、別に走らせる (いちばん上の `run_checks.py --lean` が走らせて、記録と比べる)。Python での検査の一覧と動かし方は、論文のフォルダの `README.md` にある。

版は `lean-toolchain` と `lake-manifest.json` で固定してある。`lake update` は版を書き換えることがあるので使わない。
ビルド済みの Mathlib の配布元に届かないときは、1 行目を省いて 2 行目から実行すればよい。必要な部分だけがソースからビルドされる。
作成時の環境がそうで、4 コアで 15〜20 分かかった。

## 範囲に入っていないもの

* 敷き詰めの個数や、切れ目のない敷き詰めの分類。
* 二種類以上のブロック、三次元以上への拡張。
* 互いに素でない `a`, `b` について、面積が最小の盤面。
