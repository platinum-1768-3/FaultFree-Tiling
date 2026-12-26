import BrickFaultFree.Necessity
import BrickFaultFree.Sufficiency

/-!
# 主定理: a×b ブロックによる切れ目のない敷き詰めの可否 (Graham の定理)

定義は `Defs.lean`、必要性は `Necessity.lean`、十分性は `Sufficiency.lean` (とその下のファイル)。
6×6 の除外は `CaseTwo.lean`。
-/

namespace BrickFaultFree

variable {a b m n : ℕ}

/-! ## ブロック 1 枚だけの敷き詰め -/

/-- `a × b` の盤面は、ブロック 1 枚で切れ目なく敷き詰められる。 -/
theorem hasFaultFreeTiling_single (ha : 0 < a) (hb : 0 < b) : HasFaultFreeTiling a b a b := by
  refine ⟨fill a b false 0 0 1 1, ?_, ?_, ?_⟩
  · rw [isTiling_iff_tiles, board_eq_rect]
    exact tiles_fillB ha hb (by omega) (by omega)
  · intro k hk0 hk
    exact fillB_crossesV ha hb Nat.one_pos hk0 (by omega) (not_dvd_of_between (by omega) (by omega))
  · intro k hk0 hk
    exact fillB_crossesH ha hb Nat.one_pos hk0 (by omega) (not_dvd_of_between (by omega) (by omega))

/-- `b × a` の盤面も、回したブロック 1 枚で切れ目なく敷き詰められる。 -/
theorem hasFaultFreeTiling_single' (ha : 0 < a) (hb : 0 < b) : HasFaultFreeTiling a b b a :=
  (hasFaultFreeTiling_single ha hb).transpose

/-! ## 必要性 -/

/-- **必要性**。`a`, `b` が互いに素で、`m × n` の盤面に切れ目のない敷き詰めがあり、
盤面がブロック 1 枚ぶん (`a × b` か `b × a`) でなければ、Graham の条件が成り立つ。 -/
theorem necessity (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hm : 0 < m) (hn : 0 < n) (h : HasFaultFreeTiling a b m n)
    (hbig : ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a))) : GrahamCondition a b m n := by
  obtain ⟨h1, h2, h3, h4⟩ := necessity_12 ha hb hab hm hn h hbig
  refine ⟨h1, h2, h3, h4, ?_⟩
  rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩
  · exact not_hasFaultFreeTiling_one_two_six_six h
  · exact not_hasFaultFreeTiling_one_two_six_six h.swap

/-! ## 主定理 -/

/-- Graham の条件を満たす盤面は、ブロック 1 枚ぶんの大きさではない。 -/
theorem GrahamCondition.not_single (ha : 0 < a) (hb : 0 < b) (h : GrahamCondition a b m n) :
    ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a)) := by
  obtain ⟨-, -, ⟨x₁, y₁, -, -, hx₁, hy₁, -, -, -, h₁, -⟩,
    ⟨x₂, y₂, -, -, hx₂, hy₂, -, -, -, h₂, -⟩, -⟩ := h
  have := Nat.le_mul_of_pos_right a hx₁
  have := Nat.le_mul_of_pos_right b hy₁
  have := Nat.le_mul_of_pos_right a hx₂
  have := Nat.le_mul_of_pos_right b hy₂
  omega

/-- **主定理 (Graham の定理)**。
`a`, `b` は互いに素な正の整数で `a ≠ b` (つまり `a = b = 1` でない) とする。
縦 `m`・横 `n` (`m, n ≥ 1`) の盤面に、`a×b` ブロック (回転も可) の切れ目のない敷き詰めが存在するのは、
次のいずれかのとき、かつそのときに限る。

* 盤面が `a × b` または `b × a` そのもの (ブロック 1 枚)。
* Graham の条件:
  1. `a` も `b` も、`m` か `n` の少なくとも一方を割り切る。
  2. `a x + b y = m` も `a x + b y = n` も、正の整数解 `(x, y)` を 2 組以上もつ。
  3. ブロックが 1×2 のとき、盤面は 6×6 ではない。
English: Graham's theorem. For coprime positive `a ≠ b` and `m, n ≥ 1`, the `m × n` board has a
fault-free tiling by `a × b` bricks iff it is a single brick or `GrahamCondition a b m n` holds. -/
theorem hasFaultFreeTiling_iff (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b)
    (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨ GrahamCondition a b m n := by
  constructor
  · intro h
    by_cases hbig : (m = a ∧ n = b) ∨ (m = b ∧ n = a)
    · rcases hbig with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (necessity ha hb hab hm hn h hbig))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
    · exact hasFaultFreeTiling_single ha hb
    · exact hasFaultFreeTiling_single' ha hb
    · exact sufficiency ha hb hab hne h

/-- 盤面がブロック 1 枚ぶんでないとき: 切れ目のない敷き詰めがある ⇔ Graham の条件。 -/
theorem hasFaultFreeTiling_iff_graham (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hne : a ≠ b) (hm : 0 < m) (hn : 0 < n) (hbig : ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a))) :
    HasFaultFreeTiling a b m n ↔ GrahamCondition a b m n := by
  rw [hasFaultFreeTiling_iff ha hb hab hne hm hn]
  constructor
  · rintro (h | h | h)
    · exact absurd (Or.inl h) hbig
    · exact absurd (Or.inr h) hbig
    · exact h
  · exact fun h => Or.inr (Or.inr h)

/-! ## 「自明でない」敷き詰めとしての言い換え -/

/-- 敷き詰めのブロックが 2 枚以上であることと、盤面がブロック 1 枚ぶんでないことは同値。 -/
theorem two_le_card_iff (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    {T : Finset Brick} (hT : IsTiling a b m n T) :
    2 ≤ T.card ↔ ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a)) := by
  -- マス (0, 0) を覆うブロック
  obtain ⟨β0, hβ0, hc0⟩ := hT.cover hm hn
  have hin0 := hT.inside ha hb hβ0
  rw [mem_cells] at hc0
  constructor
  · intro hcard hsingle
    -- 盤面がブロック 1 枚ぶんなら、β0 が盤面全体を覆うので、ほかのブロックはない
    have hfull : β0.height a b = m ∧ β0.width a b = n := by
      unfold Brick.height Brick.width at hin0 ⊢
      rcases hsingle with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hρ : β0.rot <;> simp [hρ] at hin0 ⊢ <;>
        omega
    have hall : ∀ β ∈ T, β = β0 := by
      intro β hβ
      have hin := hT.inside ha hb hβ
      have := height_pos ha hb β
      have := width_pos ha hb β
      exact hT.eq_of_mem hβ hβ0 (corner_mem_cells ha hb β) (by rw [mem_cells]; omega)
    have : T.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => by rw [hall x hx, hall y hy])
    omega
  · intro hbig
    by_contra hcard
    -- ブロックが 1 枚以下なら β0 だけで、盤面全体を覆う
    have hall : ∀ β ∈ T, β = β0 := by
      intro β hβ
      exact Finset.card_le_one.mp (by omega) β hβ β0 hβ0
    obtain ⟨β1, hβ1, hc1⟩ := hT.cover (show m - 1 < m by omega) (show n - 1 < n by omega)
    rw [hall β1 hβ1, mem_cells] at hc1
    apply hbig
    unfold Brick.height Brick.width at hin0 hc1
    cases hρ : β0.rot <;> simp [hρ] at hin0 hc1
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- **主定理 (自明でない敷き詰めの形)**。
`a`, `b` は互いに素な正の整数で `a ≠ b` とする。
`m × n` の盤面に、ブロックを 2 枚以上使う切れ目のない敷き詰めが存在するのは、
Graham の条件が成り立つとき、かつそのときに限る。
`m`, `n` が正であることは、どちらの側からも出るので仮定しない。 -/
theorem exists_nontrivial_faultFree_iff (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hne : a ≠ b) :
    (∃ T : Finset Brick, IsTiling a b m n T ∧ FaultFree a b m n T ∧ 2 ≤ T.card) ↔
      GrahamCondition a b m n := by
  constructor
  · rintro ⟨T, hT, hF, hcard⟩
    obtain ⟨hm, hn⟩ := pos_of_two_le_card ha hb hT hcard
    exact necessity ha hb hab hm hn ⟨T, hT, hF⟩ ((two_le_card_iff ha hb hm hn hT).mp hcard)
  · intro h
    have hlow := h.le ha hb hab
    have hm : 0 < m := by omega
    have hn : 0 < n := by omega
    obtain ⟨T, hT, hF⟩ := sufficiency ha hb hab hne h
    exact ⟨T, hT, hF, (two_le_card_iff ha hb hm hn hT).mpr (h.not_single ha hb)⟩

/-! ## 系 -/

/-- `a = b = 1` のときは、主定理の文面は成り立たない: 3×3 は条件 (1)–(3) を満たすが、
1×1 のブロックはどの線もまたがないので、切れ目のない敷き詰めはない。 -/
theorem one_one_counterexample : GrahamCondition 1 1 3 3 ∧ ¬ HasFaultFreeTiling 1 1 3 3 := by
  refine ⟨⟨Or.inl (one_dvd 3), Or.inl (one_dvd 3), ⟨1, 2, 2, 1, by omega, by omega, by omega,
    by omega, Or.inl (by omega), by omega, by omega⟩, ⟨1, 2, 2, 1, by omega, by omega, by omega,
    by omega, Or.inl (by omega), by omega, by omega⟩, by omega⟩, ?_⟩
  rintro ⟨T, -, hF⟩
  obtain ⟨β, -, h1, h2⟩ := hF.1 1 (by omega) (by omega)
  have : β.width 1 1 = 1 := by unfold Brick.width; split <;> rfl
  omega

/-! ## 1×2 ブロックの場合の書き直し -/

/-- `a = 1`, `b = 2` のとき、条件 (2) は「5 以上」と同じ。 -/
theorem twoPosReps_one_two_iff {n : ℕ} : TwoPosReps 1 2 n ↔ 5 ≤ n := by
  rw [twoPosReps_iff Nat.one_pos (by omega) (Nat.coprime_one_left 2)]
  constructor
  · rintro ⟨x, y, hx, hy, h⟩; omega
  · intro h; exact ⟨n - 4, 1, by omega, by omega, by omega⟩

/-- `a = 1`, `b = 2` に特殊化した Graham の条件は、
「面積が偶数・両辺 5 以上・6×6 でない」と同じ。 -/
theorem grahamCondition_one_two_iff {m n : ℕ} :
    GrahamCondition 1 2 m n ↔ (m * n) % 2 = 0 ∧ 5 ≤ m ∧ 5 ≤ n ∧ ¬(m = 6 ∧ n = 6) := by
  unfold GrahamCondition
  rw [twoPosReps_one_two_iff, twoPosReps_one_two_iff]
  have heven : (2 ∣ m ∨ 2 ∣ n) ↔ (m * n) % 2 = 0 := by
    rw [Nat.mul_mod]
    constructor
    · rintro (h | h)
      · have := Nat.mod_eq_zero_of_dvd h; rw [this]; simp
      · have := Nat.mod_eq_zero_of_dvd h; rw [this]; simp
    · intro h
      have h1 := Nat.mod_two_eq_zero_or_one m
      have h2 := Nat.mod_two_eq_zero_or_one n
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
      · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
      · exact Or.inr (Nat.dvd_of_mod_eq_zero h2)
      · rw [h1, h2] at h; simp at h
  rw [heven]
  constructor
  · rintro ⟨-, h2, h3, h4, h5⟩
    exact ⟨h2, h3, h4, fun h => h5 ⟨Or.inl ⟨rfl, rfl⟩, h.1, h.2⟩⟩
  · rintro ⟨h2, h3, h4, h5⟩
    exact ⟨Or.inl (one_dvd m), h2, h3, h4, fun h => h5 ⟨h.2.1, h.2.2⟩⟩

/-- 主定理を `a = 1`, `b = 2` に特殊化した形。 -/
theorem hasFaultFreeTiling_one_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling 1 2 m n ↔
      (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1) ∨
        ((m * n) % 2 = 0 ∧ 5 ≤ m ∧ 5 ≤ n ∧ ¬(m = 6 ∧ n = 6)) := by
  rw [hasFaultFreeTiling_iff Nat.one_pos (by omega) (Nat.coprime_one_left 2) (by omega) hm hn,
    grahamCondition_one_two_iff]

/-! ## 具体例 -/

/-- 2×3 ブロックでは、12×12 の盤面に切れ目のない敷き詰めはない
(12 = 2x + 3y の正の解は (3, 2) の 1 組だけ)。 -/
theorem not_hasFaultFreeTiling_two_three_twelve : ¬ HasFaultFreeTiling 2 3 12 12 := by
  intro h
  have := necessity (by omega) (by omega) (by decide) (by omega) (by omega) h (by omega)
  obtain ⟨-, -, h3, -⟩ := this
  rw [twoPosReps_iff (by omega) (by omega) (by decide)] at h3
  obtain ⟨x, y, hx, hy, h⟩ := h3
  omega

end BrickFaultFree
