import BrickFaultFree.Algorithm

/-!
# 図に描いた配置と、付録 A の表 8 の個数

図 1 (a), 5, 6, 7 の配置は、基本形 `baseF1`, `baseD`, `baseE`, `baseF2` に値を入れたものである。
図 1 (b) は `fig68` (`CaseTwo.lean`)。ここでは、残りの図 (図 1 (c), 3, 4, 8) の配置をブロックの一覧として書き、
本文と説明文で述べた性質を証明する。
-/

namespace BrickFaultFree

/-! ## 図 1 -/

/-- 図 1 (a) は、180 度回しても変わらない。 -/
theorem fig65_rot180 : ∀ β ∈ baseF1 2 1, β.rot180 1 2 6 5 ∈ baseF1 2 1 := by decide +kernel

/-- 図 1 (c): `1×2` ブロックによる `6×6` の盤面。縦線 2 が切れ目。 -/
def fig66 : Finset Brick :=
  {⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 4, false⟩, ⟨1, 2, true⟩,
    ⟨1, 3, true⟩, ⟨1, 4, false⟩, ⟨2, 0, false⟩, ⟨2, 4, true⟩, ⟨2, 5, true⟩,
    ⟨3, 0, true⟩, ⟨3, 1, true⟩, ⟨3, 2, false⟩, ⟨4, 2, true⟩, ⟨4, 3, false⟩,
    ⟨4, 5, true⟩, ⟨5, 0, false⟩, ⟨5, 3, false⟩}

/-- 図 1 (c) は敷き詰めで、内側を通る線のうち、どのブロックにもまたがれないのは縦線 2 だけ。 -/
theorem fig66_spec : IsTiling 1 2 6 6 fig66 ∧
    (∀ k ∈ Finset.Ioo 0 6, (∃ β ∈ fig66, β.CrossesV 1 2 k) ↔ k ≠ 2) ∧
    (∀ k ∈ Finset.Ioo 0 6, ∃ β ∈ fig66, β.CrossesH 1 2 k) :=
  ⟨isTiling_of_check (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- 命題 6.4 の証明で、図 1 (b) の線をまたぐと述べたブロック。 -/
theorem fig68_crossings :
    (∀ β ∈ [(⟨2, 0, false⟩, 1), (⟨0, 1, false⟩, 2), (⟨4, 2, false⟩, 3), (⟨2, 3, false⟩, 4)],
      β.1 ∈ fig68 ∧ Brick.CrossesV 1 2 β.1 β.2) ∧
    (∀ β ∈ [(⟨0, 0, true⟩, 1), (⟨1, 6, true⟩, 2), (⟨2, 2, true⟩, 3)],
      β.1 ∈ fig68 ∧ Brick.CrossesH 1 2 β.1 β.2) := by decide +kernel

/-! ## 図 3 と図 4 -/

/-- 図 3: 横 12 の盤面の、上の 7 行にかかるブロック (`a = 2`, `b = 3`)。 -/
def fig3 : Finset Brick :=
  {⟨0, 0, true⟩, ⟨0, 2, true⟩, ⟨0, 4, true⟩, ⟨0, 6, false⟩, ⟨0, 9, false⟩,
    ⟨2, 6, false⟩, ⟨2, 9, false⟩, ⟨3, 0, false⟩, ⟨3, 3, false⟩, ⟨4, 6, true⟩,
    ⟨4, 8, true⟩, ⟨4, 10, true⟩, ⟨5, 0, true⟩, ⟨5, 2, true⟩, ⟨5, 4, true⟩}

/-- 図 3 では、上の 7 行のどのマスもちょうど一枚に覆われる。左半分と右半分は、どの行でも、それぞれ
一種類 (向きと上端の行の組) のブロックだけで埋まり、境目の縦線 6 はどのブロックにもまたがれない。 -/
theorem fig3_spec :
    (∀ c ∈ board 7 12, (fig3.filter (fun β => c ∈ β.cells 2 3)).card = 1) ∧
    (∀ r ∈ Finset.range 7, ∀ β ∈ fig3, ∀ β' ∈ fig3,
      (r, 0) ∈ β'.cells 2 3 → (β.row ≤ r ∧ r < β.row + β.height 2 3 ∧ β.col < 6) →
        β.rot = β'.rot ∧ β.row = β'.row) ∧
    (∀ r ∈ Finset.range 7, ∀ β ∈ fig3, ∀ β' ∈ fig3,
      (r, 6) ∈ β'.cells 2 3 → (β.row ≤ r ∧ r < β.row + β.height 2 3 ∧ 6 ≤ β.col) →
        β.rot = β'.rot ∧ β.row = β'.row) ∧
    (∀ β ∈ fig3, ¬ β.CrossesV 2 3 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 図 4: 縦 12、横 5 の盤面の右端、行 4 から 9 の柱を取り替えるときに、新しく置くブロック
(`a = 2`, `b = 3`)。 -/
def fig4 : Finset Brick :=
  {⟨4, 3, false⟩, ⟨6, 3, false⟩, ⟨8, 3, false⟩, ⟨4, 6, true⟩, ⟨7, 6, true⟩,
    ⟨0, 5, false⟩, ⟨2, 5, false⟩, ⟨10, 5, false⟩}

/-- 図 4 の配置は、`widen` で新しく置くブロックと一致する。縦線 `n - a + b = 6` をまたぐのは、
上下の帯の三枚だけである。 -/
theorem fig4_spec : widenNew 2 3 2 1 5 = fig4 ∧
    fig4.filter (fun β => β.CrossesV 2 3 6) = {⟨0, 5, false⟩, ⟨2, 5, false⟩, ⟨10, 5, false⟩} := by
  constructor <;> decide +kernel

/-! ## 図 8 と例 8.1 -/

/-- 図 8 の手順 4: `2×3` ブロックによる `24×16` の盤面。 -/
def fig8 : Finset Brick :=
  {⟨0, 0, true⟩, ⟨0, 2, false⟩, ⟨0, 5, true⟩, ⟨0, 7, true⟩, ⟨0, 9, true⟩,
    ⟨0, 11, true⟩, ⟨0, 13, false⟩, ⟨2, 2, false⟩, ⟨2, 13, false⟩, ⟨3, 0, true⟩,
    ⟨3, 5, false⟩, ⟨3, 8, true⟩, ⟨3, 10, false⟩, ⟨4, 2, false⟩, ⟨4, 13, false⟩,
    ⟨5, 5, false⟩, ⟨5, 10, false⟩, ⟨6, 0, false⟩, ⟨6, 3, true⟩, ⟨6, 8, true⟩,
    ⟨6, 13, false⟩, ⟨7, 5, false⟩, ⟨7, 10, false⟩, ⟨8, 0, false⟩, ⟨8, 13, false⟩,
    ⟨9, 3, false⟩, ⟨9, 6, false⟩, ⟨9, 9, true⟩, ⟨9, 11, true⟩, ⟨10, 0, false⟩,
    ⟨10, 13, false⟩, ⟨11, 3, false⟩, ⟨11, 6, false⟩, ⟨12, 0, false⟩, ⟨12, 9, true⟩,
    ⟨12, 11, true⟩, ⟨12, 13, false⟩, ⟨13, 3, false⟩, ⟨13, 6, false⟩, ⟨14, 0, false⟩,
    ⟨14, 13, false⟩, ⟨15, 3, false⟩, ⟨15, 6, false⟩, ⟨15, 9, true⟩, ⟨15, 11, true⟩,
    ⟨16, 0, false⟩, ⟨16, 13, false⟩, ⟨17, 3, false⟩, ⟨17, 6, false⟩, ⟨18, 0, false⟩,
    ⟨18, 9, true⟩, ⟨18, 11, false⟩, ⟨18, 14, true⟩, ⟨19, 3, false⟩, ⟨19, 6, false⟩,
    ⟨20, 0, false⟩, ⟨20, 11, false⟩, ⟨21, 3, true⟩, ⟨21, 5, true⟩, ⟨21, 7, true⟩,
    ⟨21, 9, true⟩, ⟨21, 14, true⟩, ⟨22, 0, false⟩, ⟨22, 11, false⟩}

/-- 図 8 の手順 2 の棒: 長さ 24 と 16 の、長さ 2 と 3 による二通りの分け方。 -/
theorem fig8_step2 : 2 * 6 + 3 * 4 = 24 ∧ 2 * 3 + 3 * 6 = 24 ∧ 2 * 5 + 3 * 2 = 16 ∧
    2 * 2 + 3 * 4 = 16 := by decide

/-- 図 8 の手順 3: `24 × 13` の盤面に基本形 D (`q = 4`, `s = 1`) を置く。右端の一番下の 6 行に柱がある。 -/
theorem fig8_step3 : fill 2 3 true 18 11 2 1 ⊆ baseD 2 3 6 4 1 := by decide +kernel

/-- 図 8 の手順 4: 柱を取り替えて横に 3 広げると、`fig8` になる。 -/
theorem fig8_step4 : widen 2 3 9 0 13 (baseD 2 3 6 4 1) = fig8 := by decide +kernel

/-- **例 8.1 と図 8**: 4×6 ブロックと 48×32 の盤面について手順を動かすと、`fig8` を 2 倍に拡大した
64 枚の配置が得られる。置いた回数は 66。 -/
theorem build_four_six_48_32 : build 4 6 48 32 = some (scaleT 2 fig8, 66) ∧ fig8.card = 64 := by
  constructor <;> decide +kernel

/-! ## Robinson の図 1 との比較 (第 9.3 節) -/

/-- Robinson の論文の図 1 (p. 373) を読み取ったもの: 2×3 ブロック 33 枚による 11×18 の盤面。 -/
def robinsonFig1 : Finset Brick :=
  {⟨0, 0, false⟩, ⟨0, 3, false⟩, ⟨0, 6, false⟩, ⟨0, 9, true⟩, ⟨0, 11, false⟩,
    ⟨0, 14, true⟩, ⟨0, 16, true⟩, ⟨2, 0, false⟩, ⟨2, 3, true⟩, ⟨2, 5, true⟩,
    ⟨2, 7, true⟩, ⟨2, 11, false⟩, ⟨3, 9, true⟩, ⟨3, 14, true⟩, ⟨3, 16, true⟩,
    ⟨4, 0, false⟩, ⟨4, 11, false⟩, ⟨5, 3, true⟩, ⟨5, 5, true⟩, ⟨5, 7, true⟩,
    ⟨6, 0, false⟩, ⟨6, 9, false⟩, ⟨6, 12, true⟩, ⟨6, 14, true⟩, ⟨6, 16, true⟩,
    ⟨8, 0, true⟩, ⟨8, 2, true⟩, ⟨8, 4, true⟩, ⟨8, 6, true⟩, ⟨8, 8, true⟩,
    ⟨8, 10, true⟩, ⟨9, 12, false⟩, ⟨9, 15, false⟩}

/-- 図 5 (a) を転置して 180 度回したもの。 -/
def fig5aTurned : Finset Brick := (transposeT (baseD 2 3 6 3 0)).image (Brick.rot180 2 3 11 18)

/-- 行 `0 ≤ i < 6`、列 `11 ≤ j < 18` の長方形の中で、左右に裏返す。 -/
def flipBox (β : Brick) : Brick := ⟨β.row, 29 - (β.col + β.width 2 3), β.rot⟩

/-- Robinson の図 1 は切れ目のない敷き詰めで、図 5 (a) を転置して 180 度回したものと、33 枚のうち
26 枚が一致する。残りの 7 枚は横 7、縦 6 の長方形に収まり、その中で左右に裏返すと全体が一致する。 -/
theorem robinsonFig1_spec : IsTiling 2 3 11 18 robinsonFig1 ∧ FaultFree 2 3 11 18 robinsonFig1 ∧
    robinsonFig1.card = 33 ∧ (robinsonFig1 ∩ fig5aTurned).card = 26 ∧
    (∀ β ∈ fig5aTurned \ robinsonFig1, β.cells 2 3 ⊆ rect 0 11 6 7) ∧
    (fig5aTurned ∩ robinsonFig1) ∪ (fig5aTurned \ robinsonFig1).image flipBox = robinsonFig1 := by
  have hV : ∀ k ∈ Finset.Ioo 0 18, ∃ β ∈ robinsonFig1, β.CrossesV 2 3 k := by decide +kernel
  have hH : ∀ k ∈ Finset.Ioo 0 11, ∃ β ∈ robinsonFig1, β.CrossesH 2 3 k := by decide +kernel
  exact ⟨isTiling_of_check (by decide +kernel) (by decide +kernel),
    ⟨fun k h0 h => hV k (Finset.mem_Ioo.mpr ⟨h0, h⟩),
      fun k h0 h => hH k (Finset.mem_Ioo.mpr ⟨h0, h⟩)⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 付録 A の表 8 の「存在」の行 -/

open Classical in
/-- `1 ≤ m ≤ n ≤ L` の盤面のうち、`a×b` ブロックを 2 枚以上使う切れ目のない敷き詰めをもつものの個数。 -/
noncomputable def countBoards (a b L : ℕ) : ℕ :=
  ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧
    ∃ T : Finset Brick, IsTiling a b p.1 p.2 T ∧ FaultFree a b p.1 p.2 T ∧ 2 ≤ T.card)).card

theorem countBoards_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b)
    (L : ℕ) : countBoards a b L = ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
      (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ grahamTest a b p.1 p.2 = true)).card := by
  classical
  unfold countBoards
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  rw [grahamTest_iff ha hb hab, exists_nontrivial_faultFree_iff ha hb hab hne]

/-- 第 7.2 節の終わり: 2×3 ブロックの最小の盤面 `18 × 11` は、面積 198、33 枚。 -/
theorem minimal_two_three : 3 * (2 * 3) * (2 * 3 + 2 + 3) = 198 ∧ (baseD 2 3 6 3 0).card = 33 := by
  constructor <;> decide +kernel

/-- 付録 A の表 8 の `1×1` の列: 2 枚以上を使う切れ目のない敷き詰めをもつ盤面は 0 個で、
条件 (G1)–(G3) を満たす盤面は 3 個 (食い違い 3)。 -/
theorem table8_one_one : countBoards 1 1 4 = 0 ∧
    ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter
      (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ grahamTest 1 1 p.1 p.2 = true)).card = 3 := by
  refine ⟨?_, by decide +kernel⟩
  classical
  unfold countBoards
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  rintro ⟨m, n⟩ hp ⟨-, T, hT, hF, hc⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  exact one_one_has_fault (by omega) (by omega) hT hc hF

/-- 付録 A の表 8 の「存在」の行 (`1×1` の列を除く)。 -/
theorem table8 : countBoards 1 2 12 = 25 ∧ countBoards 1 3 16 = 27 ∧ countBoards 2 3 20 = 12 ∧
    countBoards 1 4 14 = 6 ∧ countBoards 3 4 22 = 0 ∧ countBoards 2 5 21 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [countBoards_eq (by decide) (by decide) (by decide) (by decide)] <;> decide +kernel

end BrickFaultFree
