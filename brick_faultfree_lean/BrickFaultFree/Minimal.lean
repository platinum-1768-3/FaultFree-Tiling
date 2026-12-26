import BrickFaultFree.Main

/-!
# 面積が最小の盤面

`a`, `b` が互いに素で `a ≠ b` のとき、ブロックを 2 枚以上使う切れ目のない敷き詰めをもつ盤面の
面積は `3ab(ab + a + b)` 以上である。等号が成り立つのは `3ab × (ab + a + b)` とその転置だけで、
この盤面には実際に切れ目のない敷き詰めがある (論文の系 1.5)。
-/

namespace BrickFaultFree

variable {a b m n : ℕ}

/-- `3ab × (ab + a + b)` の盤面は Graham の条件を満たす。 -/
theorem grahamCondition_minimal (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    GrahamCondition a b (3 * (a * b)) (a * b + a + b) := by
  refine ⟨Or.inl ⟨3 * b, by ring⟩, Or.inl ⟨3 * a, by ring⟩, ?_, ?_, ?_⟩
  · rw [twoPosReps_iff ha hb hab]
    exact ⟨b, a, hb, ha, by ring⟩
  · rw [twoPosReps_iff ha hb hab]
    exact ⟨1, 1, Nat.one_pos, Nat.one_pos, by ring⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -, h⟩ <;> omega

/-- 場合 I: 積の下界と等号の場合。 -/
private theorem area_caseI {c s m n : ℕ} (hc : 0 < c) (hs : 0 < s) (hm : 3 * c ≤ m) (hn : s ≤ n) :
    3 * c * s ≤ m * n ∧ (m * n = 3 * c * s → m = 3 * c ∧ n = s) := by
  refine ⟨Nat.mul_le_mul hm hn, fun e => ?_⟩
  constructor
  · by_contra hne
    have : (3 * c + 1) * s ≤ m * n := Nat.mul_le_mul (by omega) hn
    nlinarith
  · by_contra hne
    have : 3 * c * (s + 1) ≤ m * n := Nat.mul_le_mul hm (by omega)
    nlinarith

/-- 場合 II: 積の下界と等号の場合。 -/
private theorem area_caseII (ha : 0 < a) (hb : 0 < b)
    (hm : 2 * (a * b) + a ≤ m) (hn : 2 * (a * b) + b ≤ n) :
    3 * (a * b) * (a * b + a + b) ≤ m * n ∧
      (m * n = 3 * (a * b) * (a * b + a + b) → m = a * b + a + b ∧ n = 3 * (a * b) ∨
        m = 3 * (a * b) ∧ n = a * b + a + b) := by
  obtain ⟨p, rfl⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = q + 1 := ⟨b - 1, by omega⟩
  -- 差は ab(a - 1)(b - 1)
  have key : (2 * ((p + 1) * (q + 1)) + (p + 1)) * (2 * ((p + 1) * (q + 1)) + (q + 1)) =
      3 * ((p + 1) * (q + 1)) * ((p + 1) * (q + 1) + (p + 1) + (q + 1)) +
        (p + 1) * (q + 1) * (p * q) := by ring
  have hle := Nat.mul_le_mul hm hn
  refine ⟨by omega, fun e => ?_⟩
  have h0 : (p + 1) * (q + 1) * (p * q) = 0 := by omega
  have hpq : p * q = 0 := by
    rcases Nat.mul_eq_zero.mp h0 with h | h
    · exact absurd h (by positivity)
    · exact h
  have em : m = 2 * ((p + 1) * (q + 1)) + (p + 1) := by
    by_contra hne
    have h1 : (2 * ((p + 1) * (q + 1)) + (p + 1) + 1) *
        (2 * ((p + 1) * (q + 1)) + (q + 1)) ≤ m * n :=
      Nat.mul_le_mul (by omega) hn
    nlinarith
  have en : n = 2 * ((p + 1) * (q + 1)) + (q + 1) := by
    by_contra hne
    have h1 : (2 * ((p + 1) * (q + 1)) + (p + 1)) *
        (2 * ((p + 1) * (q + 1)) + (q + 1) + 1) ≤ m * n :=
      Nat.mul_le_mul hm (by omega)
    nlinarith
  rcases Nat.mul_eq_zero.mp hpq with rfl | rfl
  · left; constructor <;> omega
  · right; constructor <;> omega

/-- Graham の条件を満たす盤面の面積は `3ab(ab + a + b)` 以上で、等号が成り立つのは
`3ab × (ab + a + b)` とその転置だけである。 -/
theorem GrahamCondition.area (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : GrahamCondition a b m n) :
    3 * (a * b) * (a * b + a + b) ≤ m * n ∧
      (m * n = 3 * (a * b) * (a * b + a + b) →
        m = 3 * (a * b) ∧ n = a * b + a + b ∨ m = a * b + a + b ∧ n = 3 * (a * b)) := by
  obtain ⟨hlm, hln⟩ := h.le ha hb hab
  obtain ⟨h1, h2, r1, r2, -⟩ := h
  have hc : 0 < a * b := Nat.mul_pos ha hb
  have hs : 0 < a * b + a + b := by omega
  have hba : b * a = a * b := Nat.mul_comm b a
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · -- `ab ∣ m`
    have := area_caseI hc hs
      (three_mul_le_of_dvd ha hb hab (hab.mul_dvd_of_dvd_of_dvd h1 h2) r1) hln
    exact ⟨this.1, fun e => Or.inl (this.2 e)⟩
  · -- `a ∣ m`, `b ∣ n`
    have hm := mul_le_of_dvd_left ha hb hab h1 r1
    have hn := mul_le_of_dvd_left hb ha hab.symm h2 r2.swap
    have := area_caseII ha hb hm (by omega : 2 * (a * b) + b ≤ n)
    exact ⟨this.1, fun e => (this.2 e).symm⟩
  · -- `a ∣ n`, `b ∣ m`
    have hn := mul_le_of_dvd_left ha hb hab h1 r2
    have hm := mul_le_of_dvd_left hb ha hab.symm h2 r1.swap
    have := area_caseII ha hb hn (by omega : 2 * (a * b) + b ≤ m)
    have hmn : n * m = m * n := Nat.mul_comm n m
    refine ⟨hmn ▸ this.1, fun e => ?_⟩
    rcases this.2 (hmn.trans e) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e2, e1⟩
    · exact Or.inr ⟨e2, e1⟩
  · -- `ab ∣ n`
    have := area_caseI hc hs
      (three_mul_le_of_dvd ha hb hab (hab.mul_dvd_of_dvd_of_dvd h1 h2) r2) hlm
    have hmn : n * m = m * n := Nat.mul_comm n m
    refine ⟨hmn ▸ this.1, fun e => ?_⟩
    obtain ⟨e1, e2⟩ := this.2 (hmn.trans e)
    exact Or.inr ⟨e2, e1⟩

/-- **系 1.5**。`a`, `b` が互いに素で `a ≠ b` のとき、`3ab × (ab + a + b)` の盤面には、
ブロックを 2 枚以上使う切れ目のない敷き詰めがある。 -/
theorem exists_minimal (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b) :
    ∃ T : Finset Brick, IsTiling a b (3 * (a * b)) (a * b + a + b) T ∧
      FaultFree a b (3 * (a * b)) (a * b + a + b) T ∧ 2 ≤ T.card :=
  (exists_nontrivial_faultFree_iff ha hb hab hne).mpr (grahamCondition_minimal ha hb hab)

/-- **系 1.5**。転置した `(ab + a + b) × 3ab` の盤面にも、
ブロックを 2 枚以上使う切れ目のない敷き詰めがある。 -/
theorem exists_minimal_transpose (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b) :
    ∃ T : Finset Brick, IsTiling a b (a * b + a + b) (3 * (a * b)) T ∧
      FaultFree a b (a * b + a + b) (3 * (a * b)) T ∧ 2 ≤ T.card := by
  exact (exists_nontrivial_faultFree_iff ha hb hab hne).mpr (grahamCondition_minimal ha hb hab).transpose

/-- **系 1.5**。ブロックを 2 枚以上使う切れ目のない敷き詰めをもつ盤面の面積は
`3ab(ab + a + b)` 以上で、等号が成り立つのは `3ab × (ab + a + b)` とその転置だけである。 -/
theorem minimal_area (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b)
    (h : ∃ T : Finset Brick, IsTiling a b m n T ∧ FaultFree a b m n T ∧ 2 ≤ T.card) :
    3 * (a * b) * (a * b + a + b) ≤ m * n ∧
      (m * n = 3 * (a * b) * (a * b + a + b) →
        m = 3 * (a * b) ∧ n = a * b + a + b ∨ m = a * b + a + b ∧ n = 3 * (a * b)) :=
  ((exists_nontrivial_faultFree_iff ha hb hab hne).mp h).area ha hb hab

/-- `m × n` の盤面に、ブロックを 2 枚以上使う切れ目のない敷き詰めがある。
English: the board has a *fault-free* tiling with at least two bricks. -/
def HasNontrivialTiling (a b m n : ℕ) : Prop :=
  ∃ T : Finset Brick, IsTiling a b m n T ∧ FaultFree a b m n T ∧ 2 ≤ T.card

/-- **系 1.5** (一つの文にまとめた形)。ブロックを 2 枚以上使う切れ目のない敷き詰めをもつ盤面のうち、
面積が最小のものは、`3ab × (ab + a + b)` とその転置だけである。
English: for coprime positive `a ≠ b`, the boards of minimum area with a fault-free tiling by at
least two bricks are exactly `3ab × (ab + a + b)` and its transpose. -/
theorem minimal_board_iff (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b) :
    (HasNontrivialTiling a b m n ∧
      ∀ m' n', HasNontrivialTiling a b m' n' → m * n ≤ m' * n') ↔
    (m = 3 * (a * b) ∧ n = a * b + a + b) ∨ (m = a * b + a + b ∧ n = 3 * (a * b)) := by
  have h1 := exists_minimal ha hb hab hne
  constructor
  · rintro ⟨h, hmin⟩
    have h2 := minimal_area ha hb hab hne h
    exact h2.2 (Nat.le_antisymm (hmin _ _ h1) h2.1)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h1, fun _ _ h => (minimal_area ha hb hab hne h).1⟩
    · refine ⟨exists_minimal_transpose ha hb hab hne, fun _ _ h => ?_⟩
      rw [Nat.mul_comm]
      exact (minimal_area ha hb hab hne h).1

end BrickFaultFree
