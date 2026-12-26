import BrickFaultFree.Weight
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
# 必要性: 切れ目のない敷き詰めがあれば Graham の条件 (1), (2) が成り立つ

行 `r` にかかるブロックの横幅の和は `n` なので、回したブロック (横 `a`・縦 `b`) の枚数を `x`、
回していないブロック (横 `b`・縦 `a`) の枚数を `y` とすると `a x + b y = n` である (`row_eq`)。

* 条件 (1): マスに重みをつけて和をとる (`Weight.lean` の `IsTiling.a_dvd`, `IsTiling.b_dvd`)。
* 条件 (2): 行 0 にかかる回したブロックの幅の和と、回していないブロックの幅の和が、どちらも `a b` 以下なら、
  両者の境目の縦線が切れ目になる (`exists_wide_band`)。考え方は Robinson (1982) の Lemma 1 と同じである。
  したがって一方の幅は `a b` より大きく、`a x + b y = n` の正の解が 2 組とれる。
-/

namespace BrickFaultFree

variable {a b m n : ℕ} {T : Finset Brick}

/-! ## 行 0 が一種類だけの場合 -/

/-- ブロックの「種類」: 向きと上端の行の組。同じ種類のブロックは、同じ行の範囲を占める。 -/
def Brick.key (β : Brick) : Bool × ℕ := (β.rot, β.row)

theorem Brick.key_eq_iff {β β' : Brick} : β.key = β'.key ↔ β.rot = β'.rot ∧ β.row = β'.row := by
  simp [Brick.key, Prod.ext_iff]

/-- ブロック `β` が行 `r` にかかる。 -/
def Brick.MeetsRow (a b : ℕ) (β : Brick) (r : ℕ) : Prop :=
  β.row ≤ r ∧ r < β.row + β.height a b

/-- 行 0 にかかるブロックがすべて同じ種類なら、盤面はブロック 1 枚ぶんの大きさである。 -/
theorem single_of_one_key (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hall : ∀ β₁ ∈ T, ∀ β₂ ∈ T, β₁.MeetsRow a b 0 → β₂.MeetsRow a b 0 → β₁.key = β₂.key) :
    (m = a ∧ n = b) ∨ (m = b ∧ n = a) := by
  obtain ⟨β0, hβ0, hc0⟩ := hT.cover hm hn
  rw [mem_cells] at hc0
  have hin0 := hT.inside ha hb hβ0
  have hh0 := height_pos ha hb β0
  have hw0 := width_pos ha hb β0
  -- 行 0 の各列を覆うブロックは β0 と同じ種類
  have colfact : ∀ c, c < n → ∃ β ∈ T, β.row = 0 ∧
      β.height a b = β0.height a b ∧ β.col ≤ c ∧ c < β.col + β.width a b := by
    intro c hc
    obtain ⟨β, hβ, hβc⟩ := hT.cover hm hc
    rw [mem_cells] at hβc
    have hk := Brick.key_eq_iff.mp (hall β hβ β0 hβ0 ⟨hβc.1, hβc.2.1⟩ ⟨hc0.1, hc0.2.1⟩)
    exact ⟨β, hβ, by omega, height_eq_of_rot hk.1, hβc.2.2.1, hβc.2.2.2⟩
  -- 下端は m: そうでなければ、下端の横線が切れ目になる
  have hbot : β0.height a b = m := by
    by_contra hne
    obtain ⟨β', hβ', h1, h2⟩ := hF.2 (β0.height a b) hh0 (by omega)
    have hin' := hT.inside ha hb hβ'
    have hw' := width_pos ha hb β'
    obtain ⟨β'', hβ'', hrow'', hh'', hc1, hc2⟩ := colfact β'.col (by omega)
    have e : β' = β'' := hT.eq_of_mem hβ' hβ'' (c := (β0.height a b - 1, β'.col))
      (by rw [mem_cells]; omega) (by rw [mem_cells]; omega)
    rw [e] at h2; omega
  -- 右端は n: そうでなければ、右端の縦線が切れ目になる
  have hright : β0.col + β0.width a b = n := by
    by_contra hne
    obtain ⟨β', hβ', h1, h2⟩ := hF.1 (β0.col + β0.width a b) (by omega) (by omega)
    have hin' := hT.inside ha hb hβ'
    have hw' := width_pos ha hb β'
    have hh' := height_pos ha hb β'
    obtain ⟨β'', hβ'', hrow'', hh'', hc1, hc2⟩ := colfact β'.col (by omega)
    have e : β' = β'' := hT.eq_of_mem hβ' hβ'' (c := (β'.row, β'.col))
      (by rw [mem_cells]; omega) (by rw [mem_cells]; omega)
    have hr' : β'.row = 0 := by rw [e]; omega
    have e0 : β' = β0 := hT.eq_of_mem hβ' hβ0 (c := (0, β'.col))
      (by rw [mem_cells]; omega) (by rw [mem_cells]; omega)
    rw [e0] at h2; omega
  have hm' : m = β0.height a b := by omega
  have hn' : n = β0.width a b := by omega
  unfold Brick.height at hm'; unfold Brick.width at hn'
  cases hρ : β0.rot <;> simp [hρ] at hm' hn'
  · exact Or.inl ⟨hm', hn'⟩
  · exact Or.inr ⟨hm', hn'⟩

/-! ## 行ごとの枚数と幅 -/

/-- 向き `ρ` のブロックの縦の長さ。 -/
def hgt (a b : ℕ) (ρ : Bool) : ℕ := Brick.height a b ⟨0, 0, ρ⟩

/-- 向き `ρ` のブロックの横の長さ。 -/
def wid (a b : ℕ) (ρ : Bool) : ℕ := Brick.width a b ⟨0, 0, ρ⟩

theorem height_of_rot {β : Brick} {ρ : Bool} (h : β.rot = ρ) : β.height a b = hgt a b ρ := by
  subst h; rfl

theorem hgt_pos (ha : 0 < a) (hb : 0 < b) (ρ : Bool) : 0 < hgt a b ρ :=
  height_pos ha hb _

/-- 行 `r` にかかる、向き `ρ` のブロックの集合。 -/
def rowSet (a b : ℕ) (T : Finset Brick) (ρ : Bool) (r : ℕ) : Finset Brick :=
  T.filter (fun β => β.rot = ρ ∧ β.row ≤ r ∧ r < β.row + hgt a b ρ)

theorem mem_rowSet {ρ : Bool} {r : ℕ} {β : Brick} :
    β ∈ rowSet a b T ρ r ↔ β ∈ T ∧ β.rot = ρ ∧ β.row ≤ r ∧ r < β.row + hgt a b ρ := by
  simp [rowSet]

/-- ブロック `β` が占める列の集合。 -/
def Brick.cols (a b : ℕ) (β : Brick) : Finset ℕ := Finset.Ico β.col (β.col + β.width a b)

/-- 同じ行にかかるブロックの列は重ならないので、占める列の数は横幅の和に等しい。 -/
theorem card_biUnion_cols (hT : IsTiling a b m n T) {r : ℕ} {R : Finset Brick}
    (hR : ∀ β ∈ R, β ∈ T ∧ β.MeetsRow a b r) :
    (R.biUnion (Brick.cols a b)).card = ∑ β ∈ R, β.width a b := by
  have hdisj : (R : Set Brick).PairwiseDisjoint (Brick.cols a b) := by
    intro β hβ β' hβ' hne
    simp only [Function.onFun, Brick.cols]
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [Finset.mem_Ico] at hc hc'
    obtain ⟨h1, h2, h3⟩ := hR β (Finset.mem_coe.mp hβ)
    obtain ⟨h4, h5, h6⟩ := hR β' (Finset.mem_coe.mp hβ')
    exact hne (hT.eq_of_mem h1 h4 (c := (r, c)) (by rw [mem_cells]; omega)
      (by rw [mem_cells]; omega))
  rw [Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro β _
  simp [Brick.cols]

/-- 行 `r` にかかるブロックの横幅の和は `n`。 -/
theorem row_sum (ha : 0 < a) (hb : 0 < b) (hT : IsTiling a b m n T) {r : ℕ} (hr : r < m) :
    ∑ β ∈ T.filter (fun β => β.row ≤ r ∧ r < β.row + β.height a b), β.width a b = n := by
  rw [← card_biUnion_cols (a := a) (b := b) hT (r := r)
    (R := T.filter (fun β => β.row ≤ r ∧ r < β.row + β.height a b))
    (fun β hβ => Finset.mem_filter.mp hβ)]
  have hunion : (T.filter (fun β => β.row ≤ r ∧ r < β.row + β.height a b)).biUnion
      (Brick.cols a b) = Finset.range n := by
    ext c
    simp only [Finset.mem_biUnion, Brick.cols, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨β, hβ, h1, h2⟩
      have := (hT.inside ha hb (Finset.mem_filter.mp hβ).1).2
      omega
    · intro hc
      obtain ⟨β, hβ, hβc⟩ := hT.cover hr hc
      rw [mem_cells] at hβc
      exact ⟨β, Finset.mem_filter.mpr ⟨hβ, hβc.1, hβc.2.1⟩, hβc.2.2.1, hβc.2.2.2⟩
  rw [hunion, Finset.card_range]

/-- 向き `ρ` のブロックだけの和は、幅と枚数の積。 -/
theorem sum_width_of_rot {R : Finset Brick} {ρ : Bool} (h : ∀ β ∈ R, β.rot = ρ) :
    ∑ β ∈ R, β.width a b = wid a b ρ * R.card := by
  rw [mul_comm]
  apply Finset.sum_const_nat
  intro β hβ
  rw [← h β hβ]; rfl

/-- 行 `r` について: `a * (回したブロックの枚数) + b * (回していないブロックの枚数) = n`。 -/
theorem row_eq (ha : 0 < a) (hb : 0 < b) (hT : IsTiling a b m n T) {r : ℕ} (hr : r < m) :
    a * (rowSet a b T true r).card + b * (rowSet a b T false r).card = n := by
  classical
  have hsum := row_sum ha hb hT hr
  set R := T.filter (fun β => β.row ≤ r ∧ r < β.row + β.height a b) with hR
  have hsplit := Finset.sum_filter_add_sum_filter_not R (fun β => β.rot = true)
    (fun β => β.width a b)
  have e1 : R.filter (fun β => β.rot = true) = rowSet a b T true r := by
    ext β
    simp only [hR, rowSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, h1, h2⟩, hρ⟩
      exact ⟨h, hρ, h1, by rw [← height_of_rot hρ]; exact h2⟩
    · rintro ⟨h, hρ, h1, h2⟩
      exact ⟨⟨h, h1, by rw [height_of_rot hρ]; exact h2⟩, hρ⟩
  have e2 : R.filter (fun β => ¬ β.rot = true) = rowSet a b T false r := by
    ext β
    simp only [hR, rowSet, Finset.mem_filter, Bool.not_eq_true]
    constructor
    · rintro ⟨⟨h, h1, h2⟩, hρ⟩
      exact ⟨h, hρ, h1, by rw [← height_of_rot hρ]; exact h2⟩
    · rintro ⟨h, hρ, h1, h2⟩
      exact ⟨⟨h, h1, by rw [height_of_rot hρ]; exact h2⟩, hρ⟩
  have s1 : ∑ β ∈ R.filter (fun β => β.rot = true), β.width a b
      = a * (rowSet a b T true r).card := by
    rw [← e1, mul_comm]
    apply Finset.sum_const_nat
    intro β hβ
    simp [Brick.width, (Finset.mem_filter.mp hβ).2]
  have s2 : ∑ β ∈ R.filter (fun β => ¬ β.rot = true), β.width a b
      = b * (rowSet a b T false r).card := by
    rw [← e2, mul_comm]
    apply Finset.sum_const_nat
    intro β hβ
    have := (Finset.mem_filter.mp hβ).2
    simp [Brick.width, this]
  rw [s1, s2] at hsplit
  omega

/-! ## 条件 (2): `a x + b y = n` の正の解が 2 組ある -/

/-- 正の解が 2 組あることの言い換え: `n = a x + b y + a b` (`x, y ≥ 1`) と書ける。 -/
theorem twoPosReps_iff (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    TwoPosReps a b n ↔ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a * x + b * y + a * b = n := by
  constructor
  · -- 2 組の解のうち x の大きいほうから b を引く
    have key : ∀ x₁ y₁ x₂ y₂ : ℕ, 0 < y₁ → 0 < x₂ → x₂ < x₁ →
        a * x₁ + b * y₁ = n → a * x₂ + b * y₂ = n →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a * x + b * y + a * b = n := by
      intro x₁ y₁ x₂ y₂ hy₁ hx₂ hlt h₁ h₂
      obtain ⟨d, rfl⟩ : ∃ d, x₁ = x₂ + d := ⟨x₁ - x₂, by omega⟩
      have hd : 0 < d := by omega
      rw [Nat.mul_add] at h₁
      have hdvd : b ∣ d * a := by
        have h3 : d * a = b * y₂ - b * y₁ := by rw [mul_comm d a]; omega
        rw [h3]
        exact Nat.dvd_sub (dvd_mul_right b y₂) (dvd_mul_right b y₁)
      have hbd : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_right hab.symm hdvd
      have hle : b ≤ d := Nat.le_of_dvd hd hbd
      obtain ⟨e, rfl⟩ : ∃ e, d = b + e := ⟨d - b, by omega⟩
      refine ⟨x₂ + e, y₁, by omega, hy₁, ?_⟩
      rw [← h₁]; ring
    rintro ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hne, h₁, h₂⟩
    rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
    · exact key x₂ y₂ x₁ y₁ hy₂ hx₁ hlt h₂ h₁
    · exfalso
      subst heq
      have : b * y₁ = b * y₂ := by omega
      have := Nat.eq_of_mul_eq_mul_left hb this
      rcases hne with h | h
      · exact h rfl
      · exact h this
    · exact key x₁ y₁ x₂ y₂ hy₁ hx₂ hgt h₁ h₂
  · rintro ⟨x, y, hx, hy, h⟩
    refine ⟨x + b, y, x, y + a, by omega, hy, hx, by omega, Or.inl (by omega), ?_, ?_⟩
    · rw [← h]; ring
    · rw [← h]; ring

/-- 上端が行 `s` にある、向き `ρ` のブロックの集合。 -/
def topSet (T : Finset Brick) (ρ : Bool) (s : ℕ) : Finset Brick :=
  T.filter (fun β => β.rot = ρ ∧ β.row = s)

theorem mem_topSet {ρ : Bool} {s : ℕ} {β : Brick} :
    β ∈ topSet T ρ s ↔ β ∈ T ∧ β.rot = ρ ∧ β.row = s := by
  simp [topSet]

theorem topSet_disjoint {ρ : Bool} {s s' : ℕ} (h : s ≠ s') :
    Disjoint (topSet T ρ s) (topSet T ρ s') := by
  rw [Finset.disjoint_left]
  intro β h1 h2
  rw [mem_topSet] at h1 h2
  omega

/-- 幅 `w ≤ a b` が `a` か `b` の倍数なら、`w = a p + b q` となるのは `p = 0` か `q = 0` のときだけ。 -/
theorem eq_zero_or_eq_zero_of_width (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    {w p q : ℕ} (hw : w ≤ a * b) (hd : a ∣ w ∨ b ∣ w) (h : a * p + b * q = w) :
    p = 0 ∨ q = 0 := by
  by_contra hno
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have hap := Nat.mul_pos ha hp
  have hbq := Nat.mul_pos hb hq
  rcases hd with hd | hd
  · have h1 : a ∣ b * q := (Nat.dvd_add_right (dvd_mul_right a p)).mp (h ▸ hd)
    have h2 := Nat.mul_le_mul_left b (Nat.le_of_dvd hq (hab.dvd_of_dvd_mul_left h1))
    rw [Nat.mul_comm b a] at h2; omega
  · have h1 : b ∣ a * p := (Nat.dvd_add_left (dvd_mul_right b q)).mp (h ▸ hd)
    have h2 := Nat.mul_le_mul_left a (Nat.le_of_dvd hp (hab.symm.dvd_of_dvd_mul_left h1))
    omega

/-- 列の集合 `W` がちょうど行 `r` から始まるブロックだけで覆われ、`W` の幅が `a b` 以下で `a` か `b` の倍数なら、
それらのブロックはすべて同じ向きである。 -/
theorem rot_eq_of_band (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hT : IsTiling a b m n T) {r : ℕ} {W : Finset ℕ}
    (hW : ((topSet T true r ∪ topSet T false r).biUnion (Brick.cols a b)) = W)
    (hw : W.card ≤ a * b) (hd : a ∣ W.card ∨ b ∣ W.card)
    {β β' : Brick} (hβ : β ∈ T) (hβ' : β' ∈ T) (h : β.row = r) (h' : β'.row = r) :
    β.rot = β'.rot := by
  classical
  have hdisj : Disjoint (topSet T true r) (topSet T false r) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    rw [mem_topSet] at h1 h2
    rw [h1.2.1] at h2; exact absurd h2.2.1 (by decide)
  have hcard : a * (topSet T true r).card + b * (topSet T false r).card = W.card := by
    rw [← hW, card_biUnion_cols hT (r := r), Finset.sum_union hdisj,
      sum_width_of_rot (ρ := true) (fun γ hγ => (mem_topSet.mp hγ).2.1),
      sum_width_of_rot (ρ := false) (fun γ hγ => (mem_topSet.mp hγ).2.1)]
    · rfl
    · intro γ hγ
      have hγ' : γ ∈ T ∧ γ.row = r := by
        rcases Finset.mem_union.mp hγ with h1 | h1 <;> rw [mem_topSet] at h1 <;>
          exact ⟨h1.1, h1.2.2⟩
      have := height_pos ha hb γ
      exact ⟨hγ'.1, by omega, by omega⟩
  have hmem : ∀ γ ∈ T, γ.row = r → 0 < (topSet T γ.rot r).card := fun γ hγ hr =>
    Finset.card_pos.mpr ⟨γ, mem_topSet.mpr ⟨hγ, rfl, hr⟩⟩
  have m1 := hmem β hβ h
  have m2 := hmem β' hβ' h'
  rcases eq_zero_or_eq_zero_of_width ha hb hab hw hd hcard with h0 | h0
  · cases e1 : β.rot <;> cases e2 : β'.rot <;> simp_all
  · cases e1 : β.rot <;> cases e2 : β'.rot <;> simp_all

/-- `0 ≤ c < n` のどこかで性質 `P` が成り立ち、どこかで成り立たなければ、隣り合う 2 列でも成否が分かれる。 -/
theorem exists_adjacent {P : ℕ → Prop} {i j : ℕ} (hi : i < n) (hj : j < n) (h1 : P i)
    (h2 : ¬ P j) : ∃ k, 0 < k ∧ k < n ∧ ¬ (P (k - 1) ↔ P k) := by
  by_contra hno
  have key : ∀ c, c < n → (P c ↔ P 0) := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      rw [← ih (by omega)]
      by_contra h
      exact hno ⟨c + 1, by omega, hc, fun h' => h (by simpa using h'.symm)⟩
  exact h2 ((key j hj).mpr ((key i hi).mp h1))

/-- **帯の補題** (Robinson (1982) の Lemma 1 と同じ考え方)。
切れ目のない敷き詰めで、盤面がブロック 1 枚ぶんでなければ、行 0 には両方の向きのブロックがかかり、
どちらかの向きのブロックの幅の和は `a b` より大きい。 -/
theorem exists_wide_band (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hm : 0 < m) (hn : 0 < n) (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hbig : ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a))) :
    0 < (rowSet a b T true 0).card ∧ 0 < (rowSet a b T false 0).card ∧
      (a * b < a * (rowSet a b T true 0).card ∨ a * b < b * (rowSet a b T false 0).card) := by
  classical
  -- 行 0 には両方の向きがかかる
  have hboth : ∀ ρ, 0 < (rowSet a b T ρ 0).card := by
    intro ρ
    by_contra h0
    have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    apply hbig
    apply single_of_one_key ha hb hm hn hT hF
    have hr : ∀ β ∈ T, β.MeetsRow a b 0 → β.rot = !ρ := by
      intro β hβ hmr
      by_contra hne
      have hρ : β.rot = ρ := by cases h1 : β.rot <;> cases h2 : ρ <;> simp_all
      have : β ∈ rowSet a b T ρ 0 :=
        mem_rowSet.mpr ⟨hβ, hρ, hmr.1, by rw [← height_of_rot hρ]; exact hmr.2⟩
      rw [hempty] at this; exact absurd this (Finset.notMem_empty β)
    intro β₁ h₁ β₂ h₂ m₁ m₂
    have h3 := m₁.1
    have h4 := m₂.1
    exact Brick.key_eq_iff.mpr ⟨by rw [hr β₁ h₁ m₁, hr β₂ h₂ m₂], by omega⟩
  refine ⟨hboth true, hboth false, ?_⟩
  by_contra hno
  have hα : a * (rowSet a b T true 0).card ≤ a * b := by omega
  have hβ : b * (rowSet a b T false 0).card ≤ a * b := by omega
  -- S: 行 0 で向き ρ のブロックが占める列
  let S : Bool → Finset ℕ := fun ρ => (rowSet a b T ρ 0).biUnion (Brick.cols a b)
  have hScard : ∀ ρ, (S ρ).card = wid a b ρ * (rowSet a b T ρ 0).card := by
    intro ρ
    show ((rowSet a b T ρ 0).biUnion (Brick.cols a b)).card = _
    rw [card_biUnion_cols hT (r := 0), sum_width_of_rot (ρ := ρ)]
    · exact fun β hβ => (mem_rowSet.mp hβ).2.1
    · intro β hβ
      obtain ⟨h1, h2, h3, h4⟩ := mem_rowSet.mp hβ
      exact ⟨h1, h3, by rw [height_of_rot h2]; exact h4⟩
  have hSle : ∀ ρ, (S ρ).card ≤ a * b := by
    intro ρ
    rw [hScard]
    cases ρ
    · exact hβ
    · exact hα
  have hSdvd : ∀ ρ, a ∣ (S ρ).card ∨ b ∣ (S ρ).card := by
    intro ρ
    rw [hScard]
    cases ρ
    · exact Or.inr (dvd_mul_right _ _)
    · exact Or.inl (dvd_mul_right _ _)
  -- 行 0 のブロックは、その向きの S の列だけを占める
  have hS0 : ∀ β ∈ T, ∀ c, (0, c) ∈ β.cells a b → ∀ ρ, c ∈ S ρ ↔ β.rot = ρ := by
    intro β hβT c hc ρ
    simp only [S, Finset.mem_biUnion, Brick.cols, Finset.mem_Ico]
    constructor
    · rintro ⟨γ, hγ, h1⟩
      obtain ⟨g1, g2, g3, g4⟩ := mem_rowSet.mp hγ
      rw [← height_of_rot g2] at g4
      rw [hT.eq_of_mem hβT g1 hc (by rw [mem_cells]; omega)]; exact g2
    · intro hρ
      rw [mem_cells] at hc
      exact ⟨β, mem_rowSet.mpr ⟨hβT, hρ, hc.1, by rw [← height_of_rot hρ]; exact hc.2.1⟩,
        hc.2.2.1, hc.2.2.2⟩
  have hSlt : ∀ ρ, ∀ c ∈ S ρ, c < n := by
    intro ρ c hc
    simp only [S, Finset.mem_biUnion, Brick.cols, Finset.mem_Ico] at hc
    obtain ⟨γ, hγ, h1⟩ := hc
    have := (hT.inside ha hb (mem_rowSet.mp hγ).1).2
    omega
  have hSor : ∀ c, c < n → ∀ ρ, c ∈ S ρ ∨ c ∈ S (!ρ) := by
    intro c hc ρ
    obtain ⟨β, hβ, hβc⟩ := hT.cover hm hc
    rw [hS0 β hβ c hβc, hS0 β hβ c hβc]
    cases β.rot <;> cases ρ <;> simp
  have hSnot : ∀ c, c < n → ∀ ρ, c ∈ S ρ → c ∉ S (!ρ) := by
    intro c hc ρ
    obtain ⟨β, hβ, hβc⟩ := hT.cover hm hc
    rw [hS0 β hβ c hβc, hS0 β hβ c hβc]
    cases β.rot <;> cases ρ <;> simp
  -- (☆) 行 r では、S true の列を覆うのは一種類 (K true)、S false の列を覆うのも一種類 (K false) で、異なる
  have star : ∀ r, r < m → ∃ K : Bool → Bool × ℕ, K true ≠ K false ∧
      ∀ ρ, ∀ c ∈ S ρ, ∀ β ∈ T, (r, c) ∈ β.cells a b → β.key = K ρ := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun ρ => (ρ, 0), by simp, ?_⟩
      intro ρ c hc β hβT hβc
      have h1 := (hS0 β hβT c hβc ρ).mp hc
      rw [mem_cells] at hβc
      exact Prod.ext h1 (by show β.row = 0; omega)
    | succ r ih =>
      intro hr
      obtain ⟨K, hK, hKey⟩ := ih (by omega)
      -- 種類 K ρ のブロックが横線 r + 1 をまたいで続くか
      let Goes : Bool → Prop := fun ρ => r + 1 < (K ρ).2 + hgt a b (K ρ).1
      have hgo : ∀ ρ, Goes ρ → ∀ c ∈ S ρ, ∀ β ∈ T, (r + 1, c) ∈ β.cells a b → β.key = K ρ := by
        intro ρ hg c hc β hβT hβc
        obtain ⟨γ, hγ, hγc⟩ := hT.cover (show r < m by omega) (hSlt ρ c hc)
        have hk := hKey ρ c hc γ hγ hγc
        have h1 : γ.rot = (K ρ).1 := congrArg Prod.fst hk
        have h2 : γ.row = (K ρ).2 := congrArg Prod.snd hk
        have h3 := height_of_rot (a := a) (b := b) h1
        have hg' : r + 1 < (K ρ).2 + hgt a b (K ρ).1 := hg
        rw [← hk]
        rw [mem_cells] at hγc
        rw [hT.eq_of_mem hβT hγ hβc (by rw [mem_cells]; omega)]
      have hstop : ∀ ρ, ¬ Goes ρ → ∀ c ∈ S ρ, ∀ β ∈ T, (r + 1, c) ∈ β.cells a b →
          β.row = r + 1 := by
        intro ρ hg c hc β hβT hβc
        by_contra hne
        rw [mem_cells] at hβc
        have hk := hKey ρ c hc β hβT (by rw [mem_cells]; omega)
        have h1 : β.rot = (K ρ).1 := congrArg Prod.fst hk
        have h2 : β.row = (K ρ).2 := congrArg Prod.snd hk
        have h3 := height_of_rot (a := a) (b := b) h1
        exact hg (by show r + 1 < (K ρ).2 + hgt a b (K ρ).1; omega)
      -- 横線 r + 1 は切れ目でないので、少なくとも一方は続く
      have hsome : ∃ ρ, Goes ρ := by
        obtain ⟨β, hβT, h1, h2⟩ := hF.2 (r + 1) (by omega) hr
        have hw := width_pos ha hb β
        have hin := hT.inside ha hb hβT
        obtain ⟨ρ, hρ⟩ : ∃ ρ, β.col ∈ S ρ := by
          rcases hSor β.col (by omega) true with h | h
          · exact ⟨_, h⟩
          · exact ⟨_, h⟩
        have hk := hKey ρ _ hρ β hβT (by rw [mem_cells]; omega)
        have h3 := height_of_rot (a := a) (b := b) (congrArg Prod.fst hk : β.rot = (K ρ).1)
        have h4 : β.row = (K ρ).2 := congrArg Prod.snd hk
        exact ⟨ρ, by show r + 1 < (K ρ).2 + hgt a b (K ρ).1; omega⟩
      by_cases hall : ∀ ρ, Goes ρ
      · exact ⟨K, hK, fun ρ => hgo ρ (hall ρ)⟩
      -- 一方だけが続く: 終わったほうの列 S σ は、行 r + 1 から始まるブロックだけで覆われる
      obtain ⟨σ, hσ⟩ : ∃ σ, ¬ Goes σ := by
        by_contra h; exact hall fun ρ => by by_contra h'; exact h ⟨ρ, h'⟩
      have hσ' : Goes (!σ) := by
        obtain ⟨ρ, hρ⟩ := hsome
        have : ρ = !σ := by
          cases ρ <;> cases σ <;> first | rfl | exact absurd hρ hσ
        rw [← this]; exact hρ
      have hrow' : (K (!σ)).2 ≤ r := by
        obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (hboth (!σ))
        have hw := width_pos ha hb γ
        have hc : γ.col ∈ S (!σ) := by
          simp only [S, Finset.mem_biUnion, Brick.cols, Finset.mem_Ico]
          exact ⟨γ, hγ, by omega, by omega⟩
        obtain ⟨β, hβT, hβc⟩ := hT.cover (show r < m by omega) (hSlt _ _ hc)
        have h2 : β.row = (K (!σ)).2 := congrArg Prod.snd (hKey _ _ hc β hβT hβc)
        rw [mem_cells] at hβc; omega
      have hband : ((topSet T true (r + 1) ∪ topSet T false (r + 1)).biUnion (Brick.cols a b))
          = S σ := by
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_union, mem_topSet, Brick.cols, Finset.mem_Ico]
        constructor
        · rintro ⟨β, hβ, h1, h2⟩
          have hβT : β ∈ T := by rcases hβ with h | h <;> exact h.1
          have hβr : β.row = r + 1 := by rcases hβ with h | h <;> exact h.2.2
          have hh := height_pos ha hb β
          have hin := hT.inside ha hb hβT
          rcases hSor c (by omega) σ with h | h
          · exact h
          · exfalso
            have hk := hgo _ hσ' c h β hβT (by rw [mem_cells]; omega)
            have h3 : β.row = (K (!σ)).2 := congrArg Prod.snd hk
            omega
        · intro hc
          obtain ⟨β, hβT, hβc⟩ := hT.cover hr (hSlt σ c hc)
          have h1 := hstop σ hσ c hc β hβT hβc
          rw [mem_cells] at hβc
          refine ⟨β, ?_, by omega, by omega⟩
          cases h2 : β.rot
          · exact Or.inr ⟨hβT, rfl, h1⟩
          · exact Or.inl ⟨hβT, rfl, h1⟩
      -- S σ の幅は a b 以下なので、覆うのは一種類
      obtain ⟨τ, hτ⟩ : ∃ τ, ∀ c ∈ S σ, ∀ β ∈ T, (r + 1, c) ∈ β.cells a b →
          β.key = (τ, r + 1) := by
        obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (hboth σ)
        have hw := width_pos ha hb γ
        have hc : γ.col ∈ S σ := by
          simp only [S, Finset.mem_biUnion, Brick.cols, Finset.mem_Ico]
          exact ⟨γ, hγ, by omega, by omega⟩
        obtain ⟨β₀, hβ₀, hβ₀c⟩ := hT.cover hr (hSlt _ _ hc)
        have hr₀ := hstop σ hσ _ hc β₀ hβ₀ hβ₀c
        refine ⟨β₀.rot, fun c hc β hβT hβc => ?_⟩
        have hr₁ := hstop σ hσ c hc β hβT hβc
        exact Prod.ext (rot_eq_of_band ha hb hab hT hband (hSle σ) (hSdvd σ) hβT hβ₀ hr₁ hr₀) hr₁
      have hne : K (!σ) ≠ (τ, r + 1) := by
        intro h
        have : (K (!σ)).2 = r + 1 := congrArg Prod.snd h
        omega
      refine ⟨fun ρ => if ρ = σ then (τ, r + 1) else K ρ, ?_, ?_⟩
      · cases σ
        · simpa using hne
        · simpa using hne.symm
      · intro ρ c hc β hβT hβc
        by_cases hρ : ρ = σ
        · subst hρ; simpa using hτ c hc β hβT hβc
        · have hρ' : ρ = !σ := by cases ρ <;> cases σ <;> simp_all
          simp only [hρ, ite_false]
          rw [hρ'] at hc ⊢
          exact hgo _ hσ' c hc β hβT hβc
  -- S true と S false の境目の縦線は切れ目になる
  obtain ⟨k, hk0, hkn, hk⟩ : ∃ k, 0 < k ∧ k < n ∧ ¬ (k - 1 ∈ S true ↔ k ∈ S true) := by
    have hcol : ∀ ρ, ∃ c ∈ S ρ, c < n := by
      intro ρ
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (hboth ρ)
      have hw := width_pos ha hb γ
      have hc : γ.col ∈ S ρ := by
        simp only [S, Finset.mem_biUnion, Brick.cols, Finset.mem_Ico]
        exact ⟨γ, hγ, by omega, by omega⟩
      exact ⟨_, hc, hSlt _ _ hc⟩
    obtain ⟨i, hi, hin⟩ := hcol true
    obtain ⟨j, hj, hjn⟩ := hcol false
    exact exists_adjacent (P := fun c => c ∈ S true) hin hjn hi (hSnot j hjn false hj)
  obtain ⟨β, hβT, h1, h2⟩ := hF.1 k hk0 hkn
  have hh := height_pos ha hb β
  have hin := hT.inside ha hb hβT
  obtain ⟨K, hK, hKey⟩ := star β.row (by omega)
  have hl : (β.row, k - 1) ∈ β.cells a b := by rw [mem_cells]; omega
  have hr : (β.row, k) ∈ β.cells a b := by rw [mem_cells]; omega
  by_cases hL : k - 1 ∈ S true
  · have hR : k ∈ S false := (hSor k hkn true).resolve_left fun h => hk ⟨fun _ => h, fun _ => hL⟩
    exact hK (by rw [← hKey true _ hL β hβT hl, ← hKey false _ hR β hβT hr])
  · have hL' : k - 1 ∈ S false := (hSor (k - 1) (by omega) true).resolve_left hL
    have hR : k ∈ S true := by
      by_contra h; exact hk ⟨fun h' => absurd h' hL, fun h' => absurd h' h⟩
    exact hK (by rw [← hKey true _ hR β hβT hr, ← hKey false _ hL' β hβT hl])

/-- **条件 (2) の必要性 (横の長さ `n` について)**。 -/
theorem twoPosReps_width (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hm : 0 < m) (hn : 0 < n) (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hbig : ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a))) : TwoPosReps a b n := by
  obtain ⟨h1, h2, h3⟩ := exists_wide_band ha hb hab hm hn hT hF hbig
  have hrow := row_eq ha hb hT hm
  rw [twoPosReps_iff ha hb hab]
  rcases h3 with h | h
  · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_mul_lt_mul_left h)
    refine ⟨z + 1, _, by omega, h2, ?_⟩
    rw [← hrow, hz]; ring
  · rw [Nat.mul_comm a b] at h
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_mul_lt_mul_left h)
    refine ⟨_, z + 1, h1, by omega, ?_⟩
    rw [← hrow, hz]; ring

/-- **条件 (2) の必要性 (縦の長さ `m` について)**。転置して横の場合に帰着する。 -/
theorem twoPosReps_height (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hm : 0 < m) (hn : 0 < n) (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hbig : ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a))) : TwoPosReps a b m := by
  apply twoPosReps_width ha hb hab hn hm hT.transpose hF.transpose
  -- 転置した盤面 n × m は、a×b ブロックを回して置いた 1 枚ぶん (n = a ∧ m = b など) ではない
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hbig (Or.inr ⟨h2, h1⟩)
  · exact hbig (Or.inl ⟨h2, h1⟩)

/-- **必要性 (条件 (1) と (2))**。`a`, `b` が互いに素で、`m × n` の盤面に切れ目のない敷き詰めがあり、
盤面がブロック 1 枚ぶんでなければ、Graham の条件 (1), (2) が成り立つ。 -/
theorem necessity_12 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hm : 0 < m) (hn : 0 < n) (h : HasFaultFreeTiling a b m n)
    (hbig : ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a))) :
    (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧ TwoPosReps a b m ∧ TwoPosReps a b n := by
  obtain ⟨T, hT, hF⟩ := h
  exact ⟨hT.a_dvd ha, hT.b_dvd hb,
    twoPosReps_height ha hb hab hm hn hT hF hbig, twoPosReps_width ha hb hab hm hn hT hF hbig⟩

/-! ## 枚数と面積 -/

/-- 敷き詰めの枚数とブロックの面積の積は、盤面の面積。 -/
theorem card_mul_area (hT : IsTiling a b m n T) : T.card * (a * b) = m * n := by
  classical
  have hunion : T.biUnion (fun β => β.cells a b) = board m n := by
    ext c
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨β, hβ, hc⟩; exact hT.1 β hβ hc
    · intro hc
      obtain ⟨β, ⟨hβ, hβc⟩, -⟩ := hT.2 c hc
      exact ⟨β, hβ, hβc⟩
  have hdisj : (T : Set Brick).PairwiseDisjoint (fun β => β.cells a b) := by
    intro β hβ β' hβ' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc hc'
    exact hne (hT.eq_of_mem hβ hβ' hc hc')
  have hcard := Finset.card_biUnion hdisj
  rw [hunion] at hcard
  have hone : ∀ β ∈ T, (β.cells a b).card = a * b := by
    intro β _
    simp only [Brick.cells, Finset.card_product, Nat.card_Ico, Nat.add_sub_cancel_left,
      Brick.height, Brick.width]
    split
    · exact Nat.mul_comm b a
    · rfl
  rw [Finset.sum_const_nat hone] at hcard
  rw [← hcard]; simp [board]

/-- ブロックを 2 枚以上使う敷き詰めがあれば、盤面の縦も横も正。 -/
theorem pos_of_two_le_card (ha : 0 < a) (hb : 0 < b) (hT : IsTiling a b m n T)
    (hcard : 2 ≤ T.card) : 0 < m ∧ 0 < n := by
  have h : 0 < m * n := by
    rw [← card_mul_area hT]
    exact Nat.mul_pos (by omega) (Nat.mul_pos ha hb)
  exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

end BrickFaultFree
