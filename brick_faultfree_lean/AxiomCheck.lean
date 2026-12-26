/-
公理の検査。`lake env lean AxiomCheck.lean` で実行する。

1. ライブラリのファイルに含まれるすべての宣言 (`private` のものや、名前空間の外のものも含む) を調べ、
   標準の公理 (propext, Classical.choice, Quot.sound) 以外に依存するものが一つでもあれば、エラーになる
   (`sorry` や `native_decide` を使った場合も含む)。
   調べた個数が決まった数と違うときも、エラーになる。
2. 主な定理について、依存する公理を表示する。論文の表 9 と、番号のない主張の一覧 (`unnumbered_claims.md`) の定理は、
   すべて含まれる (注意 8.2 の根拠の `PillarChoice.lean` の六つも含む)。
-/
import BrickFaultFree
import Lean

open BrickFaultFree

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (n, _) in env.constants.toList do
    if (env.getModuleFor? n).any (fun m => (`BrickFaultFree).isPrefixOf m) then
      count := count + 1
      for a in (← liftCoreM <| collectAxioms n) do
        unless allowed.contains a do bad := bad.push (n, a)
  unless bad.isEmpty do throwError "標準以外の公理に依存する宣言: {bad}"
  -- 読み込みが一つ外れて調べる宣言が減ったときに気づけるように、個数も確かめる
  unless count = 1400 do throwError "宣言の個数が {count} 個で、1400 個と違う"
  logInfo m!"{count} 個の宣言を調べ、標準以外の公理への依存はなかった"

#print axioms hasFaultFreeTiling_iff
#print axioms exists_nontrivial_faultFree_iff
#print axioms hasFaultFreeTiling_iff_graham
#print axioms necessity
#print axioms necessity_12
#print axioms sufficiency
#print axioms dvd_of_isTiling
#print axioms exists_wide_band
#print axioms twoPosReps_iff
#print axioms hasFaultFreeTiling_caseI
#print axioms hasFaultFreeTiling_caseII
#print axioms hasFaultFreeTiling_one
#print axioms surgery
#print axioms widenTimes_spec
#print axioms grow_spec
#print axioms baseD_isTiling
#print axioms baseD_faultFree
#print axioms baseE_isTiling
#print axioms baseE_faultFree
#print axioms baseD_right_stack
#print axioms baseE_right_stack
#print axioms faultFree_of_rot180
#print axioms baseF1_isTiling
#print axioms baseF1_faultFree
#print axioms baseF2_isTiling
#print axioms baseF2_faultFree
#print axioms hasFaultFreeTiling_one_two
#print axioms hasFaultFreeTiling_two
#print axioms grahamCondition_one_two_iff
#print axioms one_one_counterexample
#print axioms not_hasFaultFreeTiling_two_three_twelve
#print axioms two_le_card_iff
#print axioms hasFaultFreeTiling_iff_div_gcd
#print axioms hasFaultFreeTiling_scale_iff
#print axioms hasFaultFreeTiling_self_iff
#print axioms hasFaultFreeTiling_iff_general
#print axioms hasFaultFreeTiling_iff_all
#print axioms exists_nontrivial_faultFree_iff_all
#print axioms hasFaultFreeTiling_zero_iff
#print axioms card_mul_area
#print axioms extend_b_full
#print axioms GrahamCondition.le
#print axioms one_one_has_fault
#print axioms lemma_4_1
#print axioms lemma_6_1
#print axioms proposition_6_4
#print axioms two_three_twelve_unique
#print axioms hasFaultFreeTiling_two_three_18_11
#print axioms hasFaultFreeTiling_two_three_14_15
#print axioms exists_two_three_24_16
#print axioms exists_four_six_48_32
#print axioms not_isTiling_one_two_nine_nine
#print axioms one_two_six_six
#print axioms row_eq
#print axioms single_of_one_key
#print axioms twoPosReps_width
#print axioms twoPosReps_height
#print axioms not_hasFaultFreeTiling_one_two_six_six
#print axioms suff_I
#print axioms suff_II
#print axioms sufficiency_of_lt
#print axioms GrahamCondition.not_single
#print axioms baseF1_right
#print axioms baseF1_bottom
#print axioms baseF2_right
#print axioms baseF2_bottom
#print axioms GrahamCondition.area
#print axioms exists_minimal
#print axioms minimal_area
#print axioms exists_minimal_transpose
#print axioms lemma_2_3

-- 論文の主張のうち、本文と同じ形にしたもの、図 1 の敷き詰め、第 2 節と第 4 節の補助的な事実
#print axioms proposition_6_3
#print axioms twoPosReps_iff_least
#print axioms two_three_24_16_calc
#print axioms grahamCondition_two_three_24_16
#print axioms hasFaultFreeTiling_two_three_24_13
#print axioms IsTiling.transpose
#print axioms FaultFree.transpose
#print axioms eq_one_of_coprime_of_eq
#print axioms baseF1_rot180
#print axioms baseF2_rot180
#print axioms fig68_isTiling
#print axioms fig68_faultFree
#print axioms hasFaultFreeTiling_comm
#print axioms hasFaultFreeTiling_swap
#print axioms GrahamCondition.transpose
#print axioms GrahamCondition.swap
#print axioms no_common_multiple
#print axioms tiles_fill
#print axioms fill_crossesV
#print axioms fill_crossesH

-- 切れ目のない敷き詰めを作る手順 (Algorithm.lean)、図の配置と表 8 (Figures.lean)、先行研究と関係する主張 (Related.lean)
#print axioms widen_spec
#print axioms xi_spec
#print axioms twoPosReps_iff_xi
#print axioms grahamTest_iff
#print axioms build_spec
#print axioms build_isSome_iff
#print axioms fig65_rot180
#print axioms fig68_rot180
#print axioms fig66_spec
#print axioms fig8_step3
#print axioms fig8_step4
#print axioms build_four_six_48_32
#print axioms robinsonFig1_spec
#print axioms table8
#print axioms twoPosReps_of_two_mul_lt
#print axioms isGreatest_not_twoPosReps
#print axioms exists_isTiling_iff
#print axioms exists_fault_of_two_le_card
#print axioms dvd_of_rect_partition
#print axioms robinson_lemma_2
#print axioms robinson_lemma_3
#print axioms dvd_of_robinson_lemma_3
#print axioms area_lt_scherer
#print axioms graham_original
#print axioms minimal_baseD
#print axioms minimal_baseF1
#print axioms minimal_two_three
#print axioms card_widen
#print axioms good_caseD
#print axioms good_caseE
#print axioms good_caseF
#print axioms good_caseTwo
#print axioms fig68_crossings
#print axioms fig3_spec
#print axioms fig4_spec
#print axioms fig8_step2
#print axioms table8_one_one
#print axioms minimal_board_iff
#print axioms build_cost
#print axioms hasFaultFreeTiling_iff_of_two_mul_lt

-- 例 8.1 の置いた回数、柱の選び方、場合の選び方 (PillarChoice.lean。論文の注意 8.2)
#print axioms pillar_bottom
#print axioms pillar_bottom_new
#print axioms right_column_A
#print axioms pillar_rows
#print axioms pillar_upper
#print axioms other_case
