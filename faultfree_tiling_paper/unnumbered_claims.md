# 番号のない主張、式、図と Lean の定理の対応

論文「長方形ブロックによる切れ目のない敷き詰め」の付属の一覧。
番号をつけた主張との対応は、論文の表 9 にある。節、図、式の番号は、論文のもの (日本語版と英語版で同じ)。
注意 8.2 (例 8.1 の置いた回数、柱の選び方、場合の選び方) の六つの定理 (`pillar_bottom`, `pillar_bottom_new`, `right_column_A`, `pillar_rows`, `pillar_upper`, `other_case`) は、番号のある主張なので、論文の表 9 に載せてある。この六つは、ライブラリのファイル `../brick_faultfree_lean/BrickFaultFree/PillarChoice.lean` にある。
`lean_check.py` が、この表の定理名とファイル名を Lean のソース (`../brick_faultfree_lean`) と照合する。左の列の内容と定理の中身が同じ意味かどうかは、機械では照合していない。

Lean での文字の違い: 基本形 D の q は Lean では `k`、F1 の e は `c` と書く (論文の c = ab とは別のもの)。

| 論文の箇所 | Lean の定理 | ファイル |
|---|---|---|
| 第1節の冒頭（6×6 は18枚） | `one_two_six_six` | `Paper` |
| 図1 (b) | `fig68_isTiling`, `fig68_faultFree` | `CaseTwo` |
| 図1 (a), (b) は180度回しても変わらない | `fig65_rot180`, `fig68_rot180` | `Figures`, `CaseTwo` |
| 図1 (c)：切れ目は縦線 2 だけ | `fig66_spec` | `Figures` |
| 敷き詰めの転置 | `IsTiling.transpose`, `FaultFree.transpose`, `hasFaultFreeTiling_comm` | `Basic` |
| a,b の入れ替え | `hasFaultFreeTiling_swap` | `Basic` |
| 条件の転置、a,b の入れ替え | `GrahamCondition.transpose`, `GrahamCondition.swap` | `Bounds` |
| 補題2.3の直後の段落 | `GrahamCondition.not_single` | `Main` |
| 式 (2) | `row_eq` | `Necessity` |
| 第3節：一辺が d の倍数である長方形への分割 | `dvd_of_rect_partition` | `Weight` |
| 図3：各行の種類と、残る縦線 | `fig3_spec` | `Figures` |
| 式 (3) | `no_common_multiple` | `Tiles` |
| 格子の性質 | `tiles_fill`, `fill_crossesV`, `fill_crossesH` | `Tiles` |
| 図4：新しく置くブロック | `fig4_spec` | `Figures` |
| 180度の回転で変わらない敷き詰め | `faultFree_of_rot180` | `Basic` |
| 命題6.4の証明：線をまたぐブロック | `fig68_crossings` | `Figures` |
| 第7.2節：最小の盤面は基本形の盤面 | `minimal_baseD`, `minimal_baseF1`, `minimal_two_three` | `Related`, `Figures` |
| 第2節：ξ(l) の性質 | `xi_spec` | `Algorithm` |
| 式 (1) による判定 | `twoPosReps_iff_least` | `Paper` |
| 表6：四つの場合のそれぞれの正しさ | `good_caseD`, `good_caseE`, `good_caseF`, `good_caseTwo` | `Algorithm` |
| 第8節：一回広げるときの枚数 | `card_widen` | `Algorithm` |
| 第8節：手順の正しさと、置いた回数 | `build_isSome_iff`, `build_spec`, `build_cost` | `Algorithm` |
| 図8：手順2の図 | `fig8_step2` | `Figures` |
| 図8：手順3の柱、手順4の配置 | `fig8_step3`, `fig8_step4` | `Figures` |
| 図8：手順5の配置と、置いた回数 | `build_four_six_48_32` | `Figures` |
| 図9（付録C）：重ねた項（`build 4 6 48 32` の出力）と、その配置 | `build_four_six_48_32` | `Figures` |
| 図9の斜線（手順4で新しく置いた14枚を2倍にしたもの） | `pillar_bottom_new` | `PillarChoice` |
| 第9.1節：原論文の定理の形 | `graham_original` | `Related` |
| 第9.1節の表7の注（9×9） | `not_isTiling_one_two_nine_nine` | `Paper` |
| 第9.2節：1×2 の場合の判定 | `hasFaultFreeTiling_one_two`, `grahamCondition_one_two_iff` | `Main` |
| 第9.3節：Robinson の Lemma 2, 3 | `robinson_lemma_2`, `robinson_lemma_3` | `Related` |
| 第9.3節：Lemma 3 から (G1) が出ること | `dvd_of_robinson_lemma_3` | `Related` |
| 第9.3節の補足（論文には載せていない）：Scherer が予想した長方形（Robinson の論文の p. 372 による）との大小 | `area_lt_scherer` | `Related` |
| 第9.3節：Robinson の図1との比較 | `robinsonFig1_spec` | `Figures` |
| 第9.5節：切れ目を許す場合の判定 | `exists_isTiling_iff` | `Related` |
| 第9.5節：切れ目のある敷き詰めが必ずある | `exists_fault_of_two_le_card` | `Related` |
| 表8の「存在」の個数 | `table8`, `table8_one_one` | `Figures` |
