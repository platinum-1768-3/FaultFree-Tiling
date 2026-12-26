/-
公理の検査。`lake env lean AxiomCheck.lean` で実行する。

1. このフォルダの二つのライブラリ (`Twsf030407` と、写しの `BrickFaultFree`) のファイルに含まれるすべての宣言を調べ、
   標準の公理 (propext, Classical.choice, Quot.sound) 以外に依存するものが一つでもあれば、エラーになる
   (`sorry` や `native_decide` を使った場合も含む)。
   調べた個数が決まった数と違うときも、エラーになる。
2. 作品の主張に対応する定理について、依存する公理を表示する。
-/
import Twsf030407
import Lean

open BrickFaultFree Twsf

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut countTwsf : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (n, _) in env.constants.toList do
    let isTwsf := (env.getModuleFor? n).any (fun m => (`Twsf030407).isPrefixOf m)
    let isBrick := (env.getModuleFor? n).any (fun m => (`BrickFaultFree).isPrefixOf m)
    if isTwsf || isBrick then
      count := count + 1
      if isTwsf then countTwsf := countTwsf + 1
      for a in (← liftCoreM <| collectAxioms n) do
        unless allowed.contains a do bad := bad.push (n, a)
  unless bad.isEmpty do throwError "標準以外の公理に依存する宣言: {bad}"
  -- 読み込みが一つ外れて調べる宣言が減ったときに気づけるように、個数も確かめる
  unless count = 2687 ∧ countTwsf = 1287 do
    throwError "宣言の個数が {count} 個 (うち {countTwsf} 個) で、2687 個 (うち 1287 個) と違う"
  logInfo m!"{count} 個の宣言 (うち Twsf030407 の {countTwsf} 個) を調べ、標準以外の公理への依存はなかった"

-- 検査関数
#print axioms checkTiling_sound
#print axioms checkFF_sound
-- 図と表
#print axioms fig7_ok
#print axioms fig8_ok
#print axioms table3_ok
#print axioms table4_ok
#print axioms table5_ok
#print axioms table6_ok
#print axioms fig39_ok
#print axioms fig41_ok
#print axioms fig42_ok
#print axioms fig43_ok
#print axioms fig44_ok
#print axioms fig45_ok
#print axioms fig6_values
#print axioms fig7_values
#print axioms fig8_values
-- 第三節 (1×2)
#print axioms thm1
#print axioms row_equation
#print axioms col_equation
#print axioms lemma1
#print axioms lemma2
#print axioms card_eq_sum
#print axioms thm2_even_sum
#print axioms thm2_even_ineq
#print axioms thm2_odd_sum
#print axioms thm2_odd_ineq
#print axioms thm2_even
#print axioms thm2_odd
#print axioms domino_bounds
#print axioms not_six_six
#print axioms exists_right_vertical
#print axioms thm3_right
#print axioms thm3
#print axioms thm3_literal_counterexample
#print axioms reach_iff
#print axioms sec3_4_fixed
#print axioms sec3_4_literal_counterexample
#print axioms domino_iff
#print axioms table1
#print axioms table2
#print axioms sec3_5_odd
#print axioms sec3_5_even
#print axioms concl4_fixed
#print axioms concl4_literal_counterexample
#print axioms no_small_width
#print axioms graham_plus_four
#print axioms six_six_count
-- 第四節 (1×b)
#print axioms thm4
#print axioms oneB_iff
#print axioms lemma3
#print axioms lemma3_cases
#print axioms lemma3_literal_counterexample
#print axioms thm5_exists
#print axioms thm5_min
#print axioms thm5_case1
#print axioms thm5_case3
#print axioms thm6
#print axioms thm6_counterexample
#print axioms thm6_two
#print axioms thm6_literal_counterexample
#print axioms concl8_fixed
#print axioms concl8_literal_counterexample_swap
#print axioms concl8_literal_counterexample_two
#print axioms litreview_oneB_counterexample
#print axioms litreview_oneB_fixed
#print axioms table4_cond
#print axioms table5_cond
-- 第五節 (a×b)
#print axioms left_edge_eq
#print axioms thm7
#print axioms lemma4
#print axioms lemma4_numeric
#print axioms lemma5
#print axioms rep_unique
#print axioms lemma6
#print axioms lemma7
#print axioms lemma8
#print axioms lemma8_not_dvd
#print axioms lemma9
#print axioms lemma10
#print axioms thm8
#print axioms thm8_area
#print axioms minimal_of_thm8_abstract
#print axioms minimal_of_thm8
#print axioms lemma11
#print axioms lemma12
#print axioms lemma13
#print axioms lemma14
#print axioms thm9
#print axioms thm9_both
#print axioms thm10
#print axioms thm10_case1
#print axioms thm10_case2
#print axioms sec5_5_counterexample
#print axioms thm10_zero_counterexample
#print axioms concl12
#print axioms table6_cond
-- 討論と摘要
#print axioms discussion_0
#print axioms discussion_1
#print axioms discussion_two_reps
#print axioms discussion_form
#print axioms discussion_2
#print axioms abstract_counterexample
#print axioms abstract_fixed
-- 作品の構成そのもの
#print axioms figG1_spec
#print axioms figG2_spec
#print axioms fig23_spec
#print axioms fig38_spec
#print axioms fig40_spec
#print axioms hnt_G1
#print axioms hnt_G2
#print axioms thm10_by_figures
#print axioms figG1_eq_figs
#print axioms figG2_eq_figs
-- 図と表の配置どうしの比較
#print axioms table6_eq_figG1
#print axioms table6_eq_figG2
#print axioms table6_eq_figG2_transpose
#print axioms table345_eq_figG1
#print axioms fig38_vs_baseD
#print axioms fig38_vs_robinson
#print axioms fig40_vs_baseE
