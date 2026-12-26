import BrickFaultFree

/-!
# 定理どうしの依存関係の一覧 (論文の図 2 との照合のため)

論文の図 2 (依存グラフ) は、論文の証明がどの主張を使うかを描いたものである。このファイルは、
Lean の証明が実際にどの定理を使っているかを取り出して表示する。表示したものは `logs/dep_graph.log` に
置いてあり、論文のフォルダの `dep_check.py` が図 2 と比べる。

* 下の `targets` は、論文の番号つきの定理・補題・命題・系 (21 個) と、それに当たる Lean の定理の表である。
  名前は論文の表 9 のとおりで、表 9 にない同じ内容の定理 (論文の一つの補題を、Lean では使う形ごとに
  分けて証明したもの) を足してある。`N` と `S` は、図 2 の破線の枠 (必要性と十分性) に当たる、まとめの定理である。
* 表示する行は「主張 定理 <- 主張/定理, ...」の形で、左の定理の文面と証明が、右の定理を使うことを表す。
  対象でない補助の定理や定義を通して使う場合も含める。対象の定理に行き当たったら、その先はたどらない。

このファイルは定理を含まない。ライブラリの外にあり、`lake build` の対象ではない
(`lake env lean DepGraph.lean` で走らせる。`run_checks.py --lean` が記録と比べる)。

English: for each Lean theorem that corresponds to a numbered claim of the paper (and for the two summary
theorems for necessity and sufficiency), this file lists which of the other such theorems it uses, possibly
through auxiliary declarations. The output is compared with Figure 2 of the paper.
-/

open Lean Elab Command

namespace DepGraph

/-- 論文の主張 (原稿の `\label` の名前) と、それに当たる Lean の定理。 -/
def targets : List (String × List Name) := [
  ("thm:main", [``BrickFaultFree.hasFaultFreeTiling_iff]),
  ("cor:nontrivial", [``BrickFaultFree.exists_nontrivial_faultFree_iff]),
  ("thm:general", [``BrickFaultFree.hasFaultFreeTiling_iff_general, ``BrickFaultFree.hasFaultFreeTiling_self_iff,
    ``BrickFaultFree.hasFaultFreeTiling_iff_all]),
  ("cor:minimal", [``BrickFaultFree.minimal_board_iff, ``BrickFaultFree.minimal_area]),
  ("lem:rep", [``BrickFaultFree.twoPosReps_iff]),
  -- 補題 2.3: (2) と (3) を別々に述べた定理と、(G1)–(G3) を仮定した形の (1) も数える
  ("lem:bound", [``BrickFaultFree.lemma_2_3, ``BrickFaultFree.three_mul_le_of_dvd,
    ``BrickFaultFree.mul_le_of_dvd_left, ``BrickFaultFree.GrahamCondition.le]),
  -- 補題 2.4: 「切れ目のない敷き詰めがあるのは 1×1 の盤面だけ」の形も数える
  ("lem:one", [``BrickFaultFree.one_one_has_fault, ``BrickFaultFree.hasFaultFreeTiling_one_one_iff]),
  ("prop:G1", [``BrickFaultFree.dvd_of_isTiling, ``BrickFaultFree.dvd_of_rect_partition]),
  ("lem:band", [``BrickFaultFree.exists_wide_band, ``BrickFaultFree.single_of_one_key]),
  ("prop:G2", [``BrickFaultFree.twoPosReps_width, ``BrickFaultFree.twoPosReps_height]),
  ("prop:G3", [``BrickFaultFree.not_hasFaultFreeTiling_one_two_six_six]),
  -- 補題 4.1: もとになる手術の補題、一回分、くり返した形も数える (後ろの証明は、くり返した形を使う)
  ("lem:Eb", [``BrickFaultFree.lemma_4_1, ``BrickFaultFree.extend_b_full, ``BrickFaultFree.surgery,
    ``BrickFaultFree.widen_spec, ``BrickFaultFree.widenTimes_spec]),
  ("lem:D", [``BrickFaultFree.baseD_isTiling, ``BrickFaultFree.baseD_faultFree, ``BrickFaultFree.baseD_right_stack]),
  ("prop:I", [``BrickFaultFree.suff_I, ``BrickFaultFree.hasFaultFreeTiling_caseI]),
  ("lem:E", [``BrickFaultFree.baseE_isTiling, ``BrickFaultFree.baseE_faultFree, ``BrickFaultFree.baseE_right_stack]),
  ("prop:II", [``BrickFaultFree.suff_II, ``BrickFaultFree.hasFaultFreeTiling_caseII]),
  ("lem:grow", [``BrickFaultFree.lemma_6_1]),
  ("lem:F", [``BrickFaultFree.baseF1_isTiling, ``BrickFaultFree.baseF1_faultFree, ``BrickFaultFree.baseF1_right,
    ``BrickFaultFree.baseF1_bottom, ``BrickFaultFree.baseF2_isTiling, ``BrickFaultFree.baseF2_faultFree,
    ``BrickFaultFree.baseF2_right, ``BrickFaultFree.baseF2_bottom]),
  -- 命題 6.3: 表 9 の `sufficiency_of_lt` は、a < b の十分性をまとめた定理なので、下の `S` に入れる
  ("prop:one", [``BrickFaultFree.proposition_6_3, ``BrickFaultFree.hasFaultFreeTiling_one]),
  ("prop:domino", [``BrickFaultFree.proposition_6_4, ``BrickFaultFree.hasFaultFreeTiling_two]),
  ("prop:gcd", [``BrickFaultFree.hasFaultFreeTiling_iff_div_gcd]),
  -- 図 2 の破線の枠に当たる、まとめの定理
  ("N", [``BrickFaultFree.necessity]),
  ("S", [``BrickFaultFree.sufficiency_of_lt, ``BrickFaultFree.sufficiency])]

/-- このライブラリのファイルにある宣言かどうか。 -/
def inLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `BrickFaultFree
  | none => false

/-- `start` の文面と証明から、対象の定理を通り抜けずにたどれる、対象の定理の全体。 -/
def reach (env : Environment) (tset : NameSet) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[start]
  let mut hits : NameSet := {}
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if seen.contains d then continue
        seen := seen.insert d
        if !inLibrary env d then continue
        if tset.contains d then
          hits := hits.insert d
        else
          todo := todo.push d
  return hits

/-- `BrickFaultFree.` を除いた名前。 -/
def short (n : Name) : String := (n.replacePrefix `BrickFaultFree .anonymous).toString

end DepGraph

open DepGraph in
run_cmd do
  let env ← getEnv
  let all := targets.foldl (fun s (_, ns) => ns.foldl (·.insert ·) s) ({} : NameSet)
  let labelOf (n : Name) : String := ((targets.find? (fun (_, ns) => ns.contains n)).map (·.1)).getD "?"
  for (lab, ns) in targets do
    for n in ns do
      let ds := ((reach env all n).toList.filter (· != n)).map (fun x => s!"{labelOf x}/{short x}")
      let ds := (ds.toArray.qsort (· < ·)).toList
      IO.println s!"{lab} {short n} <- {", ".intercalate ds}"
  IO.println s!"主張 {targets.length - 2} 個とまとめ 2 個、定理 {all.size} 個"
