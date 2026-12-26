# 「貫通線のない長方形の研究」(台湾 第54回科学展 030407) の内容の Lean 4 による証明

**In English.** This folder formalizes, in Lean 4, the claims of a Taiwanese science-fair project on fault-free rectangles
(54th fair, 2014, project 030407; reference [33] of the paper). Its central result, the criterion for coprime `2 ≤ a < b`
(Theorem 10 and Conclusion 12), holds as stated and is proved here (`thm10`, `concl12`). Six other places do not hold as
written: a condition or an exception is missing, or `m` and `n` must be allowed to be interchanged. For each of them there is a
counterexample and a corrected statement. The formalization is based on an unofficial Japanese translation made by an AI,
not on the Chinese original; the wording of the six places was afterwards compared with the Chinese original and agrees with it.
"Holds as stated" is under the reading in which a fault-free rectangle uses at least two bricks and `N` is the set of positive integers.
The rest of this document is in Japanese.

Lean 4.37.0 と Mathlib v4.37.0。このフォルダだけで動く (Mathlib のほかに依存はない)。

対象は、作品 030407「矩形中無貫穿線之研究與探討」(中華民國第54屆中小學科學展覽會、國中組數學科。論文の参考文献 [33]。原本は国立台湾科学教育館の公開資料) の
日本語訳 (AI による非公式訳。訳そのものは公開していない)。この作品の定義、定理 1〜10、補題 1〜14、結論 一〜十二、表一〜表六、
図に書かれた数値、摘要・文献の分析表・討論の主張を、Lean の定理に対応させて証明した。
原文どおりでは成り立たない主張は、反例を Lean で示し、成り立つ形に直した文面も証明した。

証明の組み立て、Lean のコード、この文書は AI アシスタントが作成した。人による査読は受けていない。
訳は AI アシスタントが中国語の原本から作った。作品の主張と Lean の定理の対応づけは、日本語訳の本文を読んで行った。
訳を作ったあとに原本と照合したのは、原文どおりでは成り立たない六か所の文面だけである (下の「原本との突き合わせ」)。

## 結果の要約

* 作品の中心の結論 (定理 10、結論十二: `2 ≤ a < b` で互いに素なときの判定) は、原文どおりに成り立つ (貫通線のない長方形をブロック 2 個以上のものと読み、`N` を正の整数と読む。下の「読み方の対応」の節)。
* 番号つきの主張 (定理 10 個、補題 14 個、結論 12 項) は、すべて Lean の定理に対応させて証明した。
* 原文どおりでは成り立たないものが、番号つきの主張と、まとめの文・表・摘要を合わせて 6 か所ある (下の表)。このうち番号つきの主張に
  かかわるのは 3 か所 (結論四、定理 6 と結論七、結論八) である。どれも前提を補うか `m` と `n` の入れ替えを含めれば成り立つ。
* 表三〜表六に描かれた敷き詰め 125 個と、図六〜八、図三十八〜四十五 (`a = 4`, `b = 9`) の配置 8 個は、
  どれも貫通線のない敷き詰めであることを Lean の核の計算で確かめた。
* 作品の構成そのもの (図二十三、図三十八、図四十の配置と、補題 11〜14 の「階段形の線に沿った差し込み」) を、
  一般の `a`, `b` と拡大の回数についての族として書き、貫通線のない敷き詰めであることを証明した
  (`Construction.lean`)。定理 10 は、この構成だけからも導ける (`thm10_by_figures`)。
* 表六の 27 個は、すべてこの二つの族に値を入れたもの (5 個は上下に裏返して転置) と一致する (`Compare.lean`)。作品の図三十八・図四十の配置は、
  同じ大きさの `BrickFaultFree` の基本形 D, E とも、Robinson の論文の図 1 とも、回転や裏返しを含めて一致しない
  (`fig38_vs_baseD`, `fig38_vs_robinson`, `fig40_vs_baseE`)。
* 定理 8 は二つの場合ごとに両辺の最小値を述べるだけで、面積は比べていない。面積が最小の長方形が
  `(ab + a + b) × 3ab` とその縦横の入れ替えだけであることは、定理 8 の文面と約数の条件だけから出る
  (`minimal_of_thm8_abstract`, `minimal_of_thm8`)。
* 「敷き詰められない」側 (補題 3、補題 5 とそこから出る補題 6, 7, 9) は、作品の図による議論ではなく、
  `BrickFaultFree` の定理 (Graham の条件の必要性) から導いた。作品の議論そのものは形式化していない。

## 読み方の対応

| 作品の用語 | Lean |
|---|---|
| `m × n` の長方形 (幅 `m`、長さ `n`) | `board m n` (縦 `m` 行・横 `n` 列) |
| `a × b` のブロックの縦置き (縦 `b`・横 `a`) / 横置き | `Brick` の `rot = true` / `rot = false` |
| 長方形を完全に覆う | `IsTiling a b m n T`、`Covers a b m n` |
| 貫通線がない | `FaultFree a b m n T` |
| 貫通線のない長方形を敷き詰められる (定義どおり) | `HasFaultFreeTiling a b m n` |
| 同じ (ブロック 2 個以上) | `HasNontrivialTiling a b m n` |
| `N` | 正の整数 |
| 「`ab + sa + tb`」の形で表せる (`s, t ∈ N`) | `OfForm a b n` (`TwoPosReps a b n` と同値: `ofForm_iff`) |
| `P_i`, `P'_i`, `Q_j`, `Q'_j` | `P T i`, `P' T i`, `Q T j`, `Q' T j` (線は作品と同じく 1 から数える) |
| 左端の横置き・縦置きのブロックの数 | `leftH T`, `leftV T` |

作品の定義では、ブロック 1 個だけの長方形も「貫通線のない長方形」になるが、議論はそれを暗黙に除いている。
ここでは、主張を「ブロック 2 個以上」(`HasNontrivialTiling`) の形で証明し、定義どおりに読むと反例になることも示した。
`N` は、定理 9 が「`N` または `0`」と書き分けているので正の整数と読んだ。`0` を含めると定理 10 は成り立たない
(`thm10_zero_counterexample`)。

## 原文どおりでは成り立たない主張と、直した形

| 箇所 | 原文 | 反例 (Lean) | 直した形 (Lean) |
|---|---|---|---|
| 第三節 (四)、表一の注、(五) の結論 2、結論四 | `5×6` と `6×8` から 2 ずつ増やすと「ちょうどすべて尽くせる」。偶偶型は `2x × 2y` (`x ≥ 3`, `y ≥ 4`) | `8×6` は貫通線のない長方形だが、この形でない (`sec3_4_literal_counterexample`, `concl4_literal_counterexample`) | `m` と `n` を入れ替えたものを含める (`sec3_4_fixed`, `sec3_5_even`, `concl4_fixed`) |
| 定理 6、結論七 | `b ∣ n` なら `(m+1) × n` も貫通線のない長方形 | `b = 2`: `5×6` から `6×6` は作れない (`thm6_counterexample`) | `b ≥ 3` (`thm6`)。`b = 2` では `5×6` のときだけ不可 (`thm6_two`) |
| 第四節 (五)、結論八 | `1×b`: 敷き詰められる ⇔ `m × kb` (`k ≥ 3`, `m ≥ 2b+1`) | `b = 2` の `6×6` (`concl8_literal_counterexample_two`)。`b = 3` の `9×7` は敷き詰められるが `7` は `3` の倍数でない (`concl8_literal_counterexample_swap`) | `b ≥ 3` で、`m` と `n` を入れ替えたものを含める (`concl8_fixed`) |
| 文献の分析表の「本稿」(作品自身のこと) の行 (`1×b`) | `b ∣ n` のとき `m > 2b` であれば敷き詰められる | `b = 3`, `7×3` (`litreview_oneB_counterexample`) | `b ≥ 3` とし、`n ≥ 3b` を加える (`litreview_oneB_fixed`)。`b = 2` では、さらに `6×6` を除く必要がある |
| 第五節 (五) の最初の文 | `m`, `n` が「`ab + sa + tb`」の形でありさえすれば敷き詰められる | `2×3` の `11×11` (`sec5_5_counterexample`) | `a`, `b` が `m` または `n` の約数であることを加える (定理 10 = `thm10`) |
| 摘要 | 条件は「`a`, `b` が `m` または `n` の約数、`m`, `n` が `ab + sa + tb` の形」(`1×2`, `1×b`, `a×b` の三種類) | `1×2` の `6×6` (`abstract_counterexample`) | `1×2` の `6×6` を除く (`abstract_fixed`) |

**原本との突き合わせ。** この六か所は、2026 年 12 月に、公開されている中国語の原本 (論文の参考文献 [33] の PDF) の文面と突き合わせた。六か所とも、訳は原本と同じ内容で
(条件、不等号、数、「かつ」と「または」、`m` と `n` の役割)、上の表に挙げた条件や例外は、原本のその箇所にも書かれていない。訳で落ちたものはなかった。
原本のほかの所には、関係する記述がある。定理 2 は偶偶型の最小を「`m = 8`, `n = 6` (または `m = 6`, `n = 8`)」と書き、表三と表四には `8×6` と `9×7` の図が載っている。
第五節 (五) の文の直後の定理 10 には、約数の条件がある。6×6 が敷き詰められないことは、摘要の下の研究動機に書かれている。つまり、抜けているのは、まとめの文、表、摘要の側である。
突き合わせは AI アシスタントが行った。原本の PDF から自動で取り出した文面と、PDF の画面の表示を読んだもので、原本の全文を訳と比べたのではない。記録は、このリポジトリには入れていない。

日本語訳の訳注 (訳は公開していないので、読み手は確かめられない) が指摘していたのは、このうち定理 6 と結論七・八の `b = 2`、文献の分析表の行、(五) の文、摘要の `6×6`、
表一の注の `8×6`。結論八が `b ≥ 3` でも `m` と `n` の入れ替えを要すること (`9×7`) は、この形式化で見つけた。

ほかに、定義どおり (ブロック 1 個も数える) に読むと反例になるもの: 定理 3 (`thm3_literal_counterexample`)、
補題 3 (`lemma3_literal_counterexample`)、定理 6 (`thm6_literal_counterexample`)。

## 作品の主張と Lean の定理の対応

「筋」の欄: ○ = 作品の証明と同じ考え方を形式化した。△ = 結論は同じだが、証明は `BrickFaultFree` の定理から導いた
(作品の議論とは違う)。計 = Lean の核の計算で確かめた。

### 第三節: `1×2` のブロック (`Domino.lean`)

| 作品 | Lean | 筋 | 補足 |
|---|---|---|---|
| 定理 1 | `thm1`, `thm1_area` | ○ | |
| 定理 2 の証明の式 `n = P_i + 2P'_i + P_{i-1}` など | `row_equation`, `col_equation` | ○ | |
| 補題 1 | `lemma1` | ○ | |
| 補題 2 | `lemma2` | ○ | |
| `ΣP_i + ΣQ_j = mn/2` | `card_eq_sum`, `two_mul_card` | ○ | |
| 定理 2 (1) の不等式 `(m-4)(n-4) ≥ 8` | `thm2_even_sum`, `thm2_even_ineq` | ○ | |
| 定理 2 (2) の不等式 `(m-3)(n-4) ≥ 4` | `thm2_odd_sum`, `thm2_odd_ineq` | ○ | |
| 定理 2 (1) (偶偶型の最小は `6×8`, `8×6`) | `thm2_even` | ○ | 「最小」は、`m, n ≥ 6` と、面積が最小 (48) なのはこの二つだけ、という形 |
| 定理 2 (2) (奇偶型の最小は `5×6`, `6×5`) | `thm2_odd` | ○ | `m ≥ 5`, `n ≥ 6` (縦横とも最小) |
| 図六の数値 | `fig6_values` | 計 | |
| 図七 (`6×8`)、`P_i = Q_j = 2` | `fig7_ok`, `fig7_values` | 計 | |
| 図八 (`5×6`) と数値 | `fig8_ok`, `fig8_values` | 計 | |
| 定理 3 | `thm3` (`exists_right_vertical`, `thm3_right`) | ○ | 図九の操作は `BrickFaultFree` の補題 4.1 (`lemma_4_1`) |
| (四) 「ちょうどすべて尽くせる」 | `sec3_4_fixed` (`Reach`, `reach_iff`, `reach_sound`) | ○ | 原文どおりは不成立 (上の表) |
| 表一、表二 | `table1`, `table2` | ○ | |
| 表三 (38 個) | `table3_ok`, `table3_sizes` | 計 | |
| (五) の結論 1、2 | `sec3_5_odd`, `sec3_5_even` | ○ | 2 は原文どおりは不成立 |
| 結論一〜四 | `thm1`, `thm2_even`・`thm2_odd`, `thm3`, `concl4_fixed` | | 判定の形は `domino_iff` |
| 文献表: `2×n`, `3×n`, `4×n` は不可 | `no_small_width` | ○ | |
| 文献表: `6×6` は不可、分割線ごとに 2 個以上 | `not_six_six`, `six_six_count` | ○ | 定理 2 の不等式から出る |
| 文献表・動機: `(m+4) × (n+4)` | `graham_plus_four` | ○ | |

### 第四節: `1×b` のブロック (`OneB.lean`)

| 作品 | Lean | 筋 | 補足 |
|---|---|---|---|
| 定理 4 | `thm4` | △ | 作品はマスに番号をつけて数える。ここではマスに重みをつけて和をとる (`dvd_of_isTiling`) |
| 補題 3 | `lemma3`, `lemma3_cases` | △ | 作品の場合分け (図十四〜二十一) は形式化していない |
| 定理 5 (存在) | `thm5_exists`、図二十三の配置は `fig23_spec` | ○ | `fig23_spec` は `b ≥ 2` の一般の `b` |
| 定理 5 (最小) | `thm5_min`, `thm5_case1`, `thm5_case3` | △ | |
| 定理 6 | `thm6` (`b ≥ 3`) | △ | 原文どおりは `b = 2` で不成立。作品の縦方向の構成 (図二十五〜二十九) は一般の形では形式化していない |
| 表四 (30 個)、表五 (30 個) | `table4_ok`, `table5_ok`, `table4_cond`, `table5_cond` | 計 | 図二十五、二十六、二十九にあたる `8×9`, `9×9`, `10×9` などを含む。`m = 2b + 1` の行は図二十三を横に広げたもの (`table345_eq_figG1`) |
| (五) の結論、結論五〜八 | `thm4`, `thm5_exists`・`thm5_min`, `thm6`, `concl8_fixed` | | 判定の形は `oneB_iff` |
| 文献表の「本稿」(作品自身のこと) の行 | `litreview_oneB_fixed` | △ | 原文どおりは不成立 |

### 第五節: `a×b` のブロック (`AB.lean`, `Construction.lean`)

仮定は、作品の定義の節と同じ `2 ≤ a < b`、`a` と `b` は互いに素 (`b ≥ 3` はここから出る)。もっと弱い仮定で書いたものもある。

| 作品 | Lean | 筋 | 補足 |
|---|---|---|---|
| 定理 7 | `thm7` (`left_edge_eq`) | ○ | 約数の部分は定理 4 と同じく重みによる。互いに素でなくてよい |
| 補題 4 | `lemma4`, `lemma4_numeric` | ○ | |
| 補題 5 | `lemma5`、証明の 1.(1) は `rep_unique` | △ | `s`, `t` は `0` でもよい。作品の図三十一〜三十六の議論は形式化していない |
| 補題 6 | `lemma6` | △ | |
| 補題 7 | `lemma7` | △ | |
| 補題 8 | `lemma8`, `lemma8_not_dvd`、図三十八の配置は `fig38_spec` | ○ (存在) / △ (最小) | |
| 図三十九 (`a = 4`, `b = 9`) | `fig39_ok`, `figG1_eq_figs` | 計 | |
| 補題 9 | `lemma9` | △ | |
| 補題 10 | `lemma10`、図四十の配置は `fig40_spec` | ○ (存在) / △ (最小) | |
| 図四十一 | `fig41_ok`, `figG2_eq_figs` | 計 | |
| 定理 8 | `thm8`, `thm8_area`、定理 8 から最小の長方形が一つに決まること: `minimal_of_thm8_abstract`, `minimal_of_thm8` | | 面積の比較は作品にはない |
| 補題 11、補題 12 | `lemma11`, `lemma12`、作品の構成は `hnt_G1` (`figG1_spec`) | ○ | 横と縦の差し込みを同時に行える形で証明 |
| 補題 13、補題 14 | `lemma13`, `lemma14`、作品の構成は `hnt_G2` (`figG2_spec`) | ○ | 同上 |
| 図四十二〜四十五 (`a = 4`, `b = 9`) | `fig42_ok`〜`fig45_ok`, `figG1_eq_figs`, `figG2_eq_figs` | 計 | |
| 定理 9 | `thm9`, `thm9_both`、作品の構成は `hnt_G1`, `hnt_G2` | ○ | |
| 表六 (27 個) | `table6_ok`, `table6_cond` | 計 | 27 個とも `figG1`, `figG2` の値 (5 個は上下に裏返して転置) と一致: `table6_eq_figG1`, `table6_eq_figG2`, `table6_eq_figG2_transpose` |
| (五) の文 | `sec5_5_counterexample` | | 原文どおりは不成立 |
| 定理 10 | `thm10`、作品の構成だけからは `thm10_by_figures` (`thm10_case1`, `thm10_case2`) | ○ | |
| (六) の結論、結論九〜十二 | `thm7`, `thm8`, `thm9`, `concl12` | | |
| 討論 (一)、(二) 1.、(二) 2. | `discussion_0`, `discussion_1`・`discussion_two_reps`, `discussion_2`・`discussion_form` | | |
| 摘要 | `abstract_fixed` | | 原文どおりは `1×2` の `6×6` で不成立 |

## 本研究の論文との対応

論文「長方形ブロックによる切れ目のない敷き詰め」(`../faultfree_tiling_paper`) の第 9.4 節は、この作品との比較の要点だけを述べる。細目はここに書く。
論文のフォルダの `lean_check.py` が、この節に挙げた定理名を、このフォルダのソースと公理の記録に照合する。

| 作品の主張 | 論文で対応するもの | Lean の定理 |
|---|---|---|
| 定理 1, 4, 7: 敷き詰め (貫通線があってもよい) があるための約数の条件 | 命題 3.1、第 9.5 節の「切れ目を許す場合」の判定 | `thm1`, `thm4`, `thm7` |
| 定理 2: `1×2` の最小の長方形 | 命題 3.4、条件 (G2) | `thm2_even_ineq`, `thm2_odd_ineq`, `domino_bounds` |
| 定理 3, 6: 一辺を広げる (定理 6 は `b ≥ 3` の場合。`b = 2` の例外は上の「原文どおりでは成り立たない主張」の表) | 補題 4.1 (横幅を広げる場合) | `thm3`, `thm6` |
| 補題 5, 9: 条件 (G2) の必要性 | 補題 3.2、命題 3.3 | `lemma5`, `lemma9` |
| 補題 6, 7: 辺の長さの下限、一辺が `2ab` の場合 | 補題 2.3、注意 2.6 | `lemma6`, `lemma7` |
| 定理 5, 8: 最小の長方形 | 補題 2.3、系 1.5 | `thm5_min`, `thm8`, `minimal_of_thm8` |
| 補題 8, 10〜14、定理 9: 図の配置とその拡大 | 基本形 D, E (配置は異なる) | `figG1_spec`, `figG2_spec` |
| 定理 10、結論十二: 判定 | 定理 1.1 (`a, b ≥ 2` の場合) | `thm10_by_figures`, `concl12` |

* **原文どおりでは成り立たない 6 か所の内訳。** 番号つきの主張と、まとめの文・表・摘要を合わせて 6 か所で、番号つきの主張にかかわるのは 3 か所
  (結論四、定理 6 と結論七、結論八)。残りは、文献の分析表の行、第五節 (五) の最初の文、摘要である。論文の第 9.4 節の「六つ」も同じ六つを指す。
  どれも「ブロック 2 個以上」と読んだうえでの数で、定義どおり (ブロック 1 個も数える) に
  読むと、ほかに定理 3、補題 3、定理 6 も反例になる (上の「原文どおりでは成り立たない主張と、直した形」)。
* **作品の議論をたどらずに証明したもの。** 上の対応表で「筋」が △ のもの。定理 4、補題 3、定理 5 の最小の部分、定理 6、補題 5〜7、
  補題 9、補題 8 と補題 10 の最小の部分。定理 7 は、約数の部分だけ論文の命題 3.1 に当たる定理から導いた。
  定理 2 (`1×2`) は、作品の議論のとおりに書いた。
* **論文の例 1.3 との関係。** 論文の例 1.3 にある一文 (`2×3` ブロックの `11×11` は条件 (G2) を満たすが (G1) を満たさず、
  切れ目のない敷き詰めがない) は、論文の形式化 (`brick_faultfree_lean`) には入れていない。同じ事実は、ここの `sec5_5_counterexample` が
  証明している (論文の第 10.2 節)。
* **二つの族。** 一つ目は `(ab + a + b + sa + tb) × (3 + k)ab`、二つ目は `(2ab + a + sa) × (2ab + b + tb)` の長方形の敷き詰め
  (`k, s, t ≥ 0`)。互いに素な `2 ≤ a < b` のすべてについて、どちらも貫通線のない敷き詰めである (`figG1_spec`, `figG2_spec`)。
  表六の `2×3` ブロックの 27 個は、すべてこの二つの族のどれかと一致する (5 個は上下に裏返して転置)。
* **論文の基本形との違い。** 出発点とする長方形の大きさは、論文の基本形 D, E の最も小さい場合と同じだが、ブロックの配置は一致しない。
  `2×3` ブロックで比べると、一つ目の族の最小のもの (33 個) は、回したり裏返したりした四通りのどの置き方でも、同じ大きさの基本形 D とは
  多くて 8 個、Robinson の図 1 とは多くて 14 個しか、同じ位置にない。二つ目の族の最小のもの (35 個) と基本形 E では、多くて 6 個である
  (`fig38_vs_baseD`, `fig38_vs_robinson`, `fig40_vs_baseE`)。
* **2011 年の小学生の部の作品** (第 51 回、作品 080408。論文の参考文献 [32])。Graham の論文には触れずに、条件 (G1) と (G2) にあたる条件を必要条件として述べ、
  `1×2` のブロックで `6×6` が不可能なことを個数の数え上げで示している。また、`(ab + t1·a + t2·b) × t3·ab` (`t3 ≥ 3`) と
  `(2ab + t4·a) × (2ab + t5·b)` の二つの族の長方形に、敷き詰めを見つけたとしている。`t1, …, t5` を正の整数と読めば、上の二つの族と
  同じ大きさである。判定の全体は述べていない。この作品は、自動の抽出と短い引用で確かめただけで、図は見ておらず、形式化もしていない。

## 形式化の対象にしなかったもの

* 「敷き詰められない」ことの作品の議論そのもの: 補題 3 の場合分け (図十四〜二十一)、補題 5 の議論 (図三十一〜三十六)。
  どちらも図を見ながら「端がそろうと貫通線ができる」と述べる形で、そのままでは形式化しにくい。主張は別の証明で示した。
* 定理 4 の証明 (マスに番号を入れて剰余で数える、図十一〜十三)。主張は別の証明で示した。
* 定理 6 の縦方向の拡大の構成 (図二十五〜二十九) の一般の形。作品の説明は `m ≥ 3b + 2` を「`m = 3b + 1` のやり方にならう」と
  するだけで、一般の配置が書かれていない。主張は別の構成で示し、表四・表五の具体例は検査した。
* 図九、図十、図二十四 (拡大の操作の模式図)。操作は `BrickFaultFree` の `lemma_4_1` (`widen`) として形式化されている。
* 文献の分析表の、他の人の研究についての記述 (だれが何を述べたか)。数学の主張だけを取り上げた。
* 研究の動機、目的、設備、講評の文章。

## 機械が検査したものと、読んで確かめただけのもの

* **Lean が検査したもの**: このフォルダの定理すべて。`sorry`、追加の公理、`native_decide` は使っていない。
* **読んで確かめただけのもの** (機械の検査の外):
  * Lean の定理の文面が、作品の主張を正しく写していること (日本語訳を読んで対応づけた。原本と照合したのは、成り立たない六か所の文面だけである)。
  * 表三〜表六の配置 (`tools/tilings.json`。数の並びだけのデータ) は、日本語訳を作るときに原本の画像から読み取られたもの。読み取りが原本の図と
    一致することは、この形式化では確かめていない。確かめたのは、読み取られた配置がどれも貫通線のない敷き詰めであること。
  * 図三十八〜四十五の配置は、日本語訳の図のプログラム (訳とともに公開していない) が `a = 4`, `b = 9` で描いた領域の一覧。
    原本の図と同じ配置であることは、訳の図を見て対応づけただけ。
* **Lean とは別の突き合わせ** (証明ではない): `tools/check_construction.py` (二つの族の小さい値での総当たり)、
  `tools/gen_tables.py` (表の配置を書き出すときに Python でも検査する)。

## 検査の結果

* `lake build`: 成功 (2254 ジョブ、`logs/build.log`)。対象は、二つのライブラリと `AxiomCheck.lean` である (公理か宣言の個数が違えば、`lake build` が失敗する。`lake build` のたびに、公理の検査の結果が表示される)。
* `lake env lean AxiomCheck.lean` (`logs/axioms.log`): 二つのライブラリのすべての宣言 2687 個 (うちこの形式化の `Twsf030407` が
  1287 個) を調べ、`propext`, `Classical.choice`, `Quot.sound` 以外の公理に依存するものがあるか、宣言の個数が違えばエラーになる。
  作品の主張に対応する 121 個の定理については、依存する公理を表示する。
* `lake env leanchecker Twsf030407 BrickFaultFree`: コンパイル済みの宣言を Lean の核に改めて検査させ、問題がないことを確かめた
  (何も表示せずに終われば成功)。
* `python3 tools/check_vendor.py`: 写しの `BrickFaultFree` がもとのフォルダと同じ内容であること (`logs/vendor.log`)。

## ファイル

| ファイル | 内容 |
|---|---|
| `Twsf030407/Defs.lean` | 用語の対応の定義と、基本の言い換え |
| `Twsf030407/Check.lean` | 具体的な敷き詰めを検査する関数と、その正しさの証明 |
| `Twsf030407/Tables.lean` | 図と表の敷き詰め 133 個の一覧と検査 (`tools/gen_tables.py` が書き出す) |
| `Twsf030407/Domino.lean` | 第三節 (`1×2`) |
| `Twsf030407/OneB.lean` | 第四節 (`1×b`) |
| `Twsf030407/AB.lean` | 第五節 (`a×b`)、討論、摘要 |
| `Twsf030407/Construction.lean` | 作品の構成 (図二十三、三十八、四十と差し込み) の一般の形 |
| `Twsf030407/Compare.lean` | 表の配置と上の族の一致、基本形 D, E や Robinson の図 1 との比較 |
| `BrickFaultFree/`, `BrickFaultFree.lean` | `../brick_faultfree_lean/` の同じ名前のものの写し。直すときは `../brick_faultfree_lean/` の側を直して写す。Graham の定理の証明 |
| `AxiomCheck.lean` | 公理の検査 |
| `tools/` | `gen_tables.py`, `check_construction.py`, `check_vendor.py`, `tilings.json` (表三〜表六の配置。`gen_tables.py` が読む) |
| `logs/` | 検査の記録 |

`BrickFaultFree` を写しにした理由: 別のフォルダを依存として読み込むと、Mathlib の import についての定型の警告が
読み込みの連鎖ごとに繰り返され、ビルドの記録が数 GB になってメモリ不足で止まった。写しを同じパッケージに置き、
`lakefile.toml` に `allowNonModules = true` を書くと警告が出なくなる。

## 再現の手順

用意するもの: `elan` (`lean-toolchain` に書いた版が自動で入る)、`git`、ネットワークへの接続、数 GB の空き容量。
このフォルダの中で実行する。

```
lake exe cache get              # ビルド済みの Mathlib を取得 (届かなければ省く。必要な部分がソースからビルドされる)
lake build                      # 全体をビルド
lake env lean AxiomCheck.lean   # 公理の検査
lake env leanchecker Twsf030407 BrickFaultFree   # 核による再検査 (1〜2 分)
python3 tools/check_vendor.py   # 写しがもとと同じかの検査 (../brick_faultfree_lean があるとき)
python3 tools/check_construction.py   # 二つの族の総当たり (Lean とは別)
python3 tools/gen_tables.py tools/tilings.json | diff - Twsf030407/Tables.lean   # 表の配置を書き出し直し、今のファイルと同じことを確かめる
```

版は `lean-toolchain` と `lake-manifest.json` で固定してある。`lake update` は版を書き換えることがあるので使わない。
作成時の環境ではビルド済みの Mathlib の配布元に届かず、ソースからのビルドに 4 コアで 25 分ほどかかった。
このフォルダの分だけなら 4 分ほど (`Construction.lean` が 2 分、`Tables.lean` が 30 秒)。
