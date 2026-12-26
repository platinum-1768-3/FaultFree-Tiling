import BrickFaultFree.Algorithm
import BrickFaultFree.Figures

/-!
# 例 8.1 の手順 3 と手順 4 についての補足 (論文の注意 8.2 と付録 C に述べたもの)

ライブラリの一部である (全体のビルド、`AxiomCheck.lean`、`leanchecker` の対象)。六つの定理の依存する公理は、
`AxiomCheck.lean` が表示する (記録は `logs/axioms.log`)。

English: six theorems behind Remark 8.2 of the paper (the number of placements in Example 8.1, the choice of the
pillar, and the choice of the case). They are part of the library.

例 8.1 では、手順 1 で長さを 2 で割り、2×3 ブロックと 24×16 の盤面にしてから、手順 3 で基本形 D
(`baseD 2 3 6 4 1`、24×13、52 枚) を置き、手順 4 で右端の `A` 型の柱を取り替えて横に 3 広げる。
`build` は、いちばん下の柱 (上端が行 18) を取り替える (`fig8_step3`, `fig8_step4`)。
この注釈と定理の行と列は、どれも 2 で割ったあとの長さで数える。

* `pillar_bottom`, `pillar_bottom_new`: 手順 4 で新しく置く 14 枚と、その内訳。
* `right_column_A`, `pillar_rows`: 基本形の右端の列にある `A` 型と、柱 (縦に続く `A` 型 2 枚) の上端の行。
  柱は上端が行 9, 12, 15, 18 の四つで、補題 4.1 (`widen_spec`) の仮定 `a ∣ r` を満たすのは 12 と 18 の二つ。
* `pillar_upper`: 上端が行 12 の柱を取り替えても、24×16 の盤面の切れ目のない敷き詰めになること。
  枚数は同じ 64 で、新しく置く枚数も同じ 14 (したがって、置いた回数も同じ 52 + 14 = 66)。配置は図 8 (`fig8`) と違う。
* `other_case`: 手順 3 で、表 6 の二番目の場合 (`m`, `n` を入れ替えて基本形 E) を選んだとき。
  これも 64 枚による切れ目のない敷き詰めだが、配置は図 8 と違い、置いた回数は 70 になる。
-/


namespace BrickFaultFree


/-- いちばん下の柱 (上端が行 18) の場合。`build` が使うもの。枚数 52 の基本形から、新しく 14 枚を置いて 64 枚になる。 -/
theorem pillar_bottom :
    (baseD 2 3 6 4 1).card = 52 ∧ (widenNew 2 3 9 0 13).card = 14 ∧
      widen 2 3 9 0 13 (baseD 2 3 6 4 1) = fig8 ∧ fig8.card = 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 一つ上の柱 (上端が行 12) の場合。これも切れ目のない敷き詰めになり、枚数と、新しく置く枚数は同じである。 -/
theorem pillar_upper :
    fill 2 3 true 12 11 2 1 ⊆ baseD 2 3 6 4 1 ∧
      IsTiling 2 3 24 16 (widen 2 3 6 3 13 (baseD 2 3 6 4 1)) ∧
      FaultFree 2 3 24 16 (widen 2 3 6 3 13 (baseD 2 3 6 4 1)) ∧
      (widen 2 3 6 3 13 (baseD 2 3 6 4 1)).card = 64 ∧ (widenNew 2 3 6 3 13).card = 14 ∧
      widen 2 3 6 3 13 (baseD 2 3 6 4 1) ≠ fig8 := by
  have hS : fill 2 3 true 12 11 2 1 ⊆ baseD 2 3 6 4 1 := by decide +kernel
  have hT : IsTiling 2 3 24 13 (baseD 2 3 6 4 1) :=
    baseD_isTiling (a := 2) (b := 3) (c := 6) (by omega) (by omega) rfl (k := 4) (by omega) 1
  have hF : FaultFree 2 3 24 13 (baseD 2 3 6 4 1) :=
    baseD_faultFree (a := 2) (b := 3) (c := 6) (by omega) (by omega) (by decide) rfl (k := 4) (by omega) 1
  have h := widen_spec (a := 2) (b := 3) (m := 24) (n := 13) (r := 12) (r' := 6) (q' := 3)
    (by omega) (by omega) (by decide) (by omega) hT hF hS (by omega) rfl rfl (Or.inl (by omega))
  refine ⟨hS, h.1, h.2, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 右端の列 (列 11, 12) にある `A` 型は、行 0, 9, 12, 15, 18, 21 から始まる 6 枚である。 -/
theorem right_column_A :
    (baseD 2 3 6 4 1).filter (fun β => β.rot = true ∧ β.col = 11) =
      {⟨0, 11, true⟩, ⟨9, 11, true⟩, ⟨12, 11, true⟩, ⟨15, 11, true⟩, ⟨18, 11, true⟩, ⟨21, 11, true⟩} := by
  decide +kernel

/-- 手順 4 で新しく置く 14 枚の内訳。柱の跡から右へ幅 3 を埋める `B` 型 3 枚、新しい右端に置き直す `A` 型 2 枚、
柱より上の行 0〜17 で列 13〜15 を埋める `B` 型 9 枚。 -/
theorem pillar_bottom_new :
    widenNew 2 3 9 0 13 =
      {⟨18, 11, false⟩, ⟨20, 11, false⟩, ⟨22, 11, false⟩, ⟨18, 14, true⟩, ⟨21, 14, true⟩,
       ⟨0, 13, false⟩, ⟨2, 13, false⟩, ⟨4, 13, false⟩, ⟨6, 13, false⟩, ⟨8, 13, false⟩,
       ⟨10, 13, false⟩, ⟨12, 13, false⟩, ⟨14, 13, false⟩, ⟨16, 13, false⟩} := by
  decide +kernel

/-- 右端の列で、`A` 型 2 枚が縦に続く所 (柱) の上端の行は 9, 12, 15, 18 の四つである。
そのうち、上端の行が `a = 2` の倍数であるのは 12 と 18 の二つである。 -/
theorem pillar_rows :
    (Finset.range 24).filter (fun r => (⟨r, 11, true⟩ : Brick) ∈ baseD 2 3 6 4 1 ∧
        (⟨r + 3, 11, true⟩ : Brick) ∈ baseD 2 3 6 4 1) = {9, 12, 15, 18} ∧
      (Finset.range 24).filter (fun r => (⟨r, 11, true⟩ : Brick) ∈ baseD 2 3 6 4 1 ∧
        (⟨r + 3, 11, true⟩ : Brick) ∈ baseD 2 3 6 4 1 ∧ 2 ∣ r) = {12, 18} := by
  constructor <;> decide +kernel

/-- 手順 3 の場合の選び方。表 6 の一番上の場合 (`caseD`) を選ぶと、図 8 の配置で、置いた回数は 66 になる。
`m`, `n` を入れ替えて二番目の場合 (`caseE`) を選び、転置して戻すと、やはり 24×16 の盤面の 64 枚による
切れ目のない敷き詰めになるが、置いた回数は 70 で、配置は図 8 と違う。 -/
theorem other_case :
    (caseD 2 3 24 16).1 = fig8 ∧ (caseD 2 3 24 16).2 = 66 ∧
      IsTiling 2 3 24 16 (caseE 2 3 16 24).transpose.1 ∧
      FaultFree 2 3 24 16 (caseE 2 3 16 24).transpose.1 ∧
      (caseE 2 3 16 24).transpose.1.card = 64 ∧ (caseE 2 3 16 24).transpose.2 = 70 ∧
      (caseE 2 3 16 24).transpose.1 ≠ fig8 := by
  have g := grahamCondition_two_three_24_16
  have h : Good 2 3 24 16 (caseE 2 3 16 24).transpose :=
    (good_caseE (a := 2) (b := 3) (m := 16) (n := 24) (by omega) (by omega) (by decide)
      (by decide) (by decide) g.2.2.2.1 g.2.2.1).transpose
  refine ⟨?_, ?_, h.tiling, h.faultFree, ?_, ?_, ?_⟩ <;> decide +kernel

end BrickFaultFree
