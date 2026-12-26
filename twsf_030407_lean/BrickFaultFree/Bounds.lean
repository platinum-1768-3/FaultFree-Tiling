import BrickFaultFree.Necessity

/-!
# 条件の対称性と、盤面の大きさの下限

* Graham の条件は、`a` と `b` の入れ替えでも、`m` と `n` の入れ替え (転置) でも変わらない。
* 条件 (2) と割り切れる辺から、`m`, `n` の下限が出る (論文の補題 2.3)。
  十分性の場合分け (`Sufficiency.lean`) と、面積が最小の盤面 (`Minimal.lean`) の両方で使う。
-/

namespace BrickFaultFree

variable {a b m n : ℕ}

/-- 条件 (2) は `a`, `b` の入れ替えで変わらない。 -/
theorem TwoPosReps.swap (h : TwoPosReps a b n) : TwoPosReps b a n := by
  obtain ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hne, h₁, h₂⟩ := h
  exact ⟨y₁, x₁, y₂, x₂, hy₁, hx₁, hy₂, hx₂, hne.symm, by omega, by omega⟩

/-- Graham の条件は `a`, `b` の入れ替えで変わらない。 -/
theorem GrahamCondition.swap (h : GrahamCondition a b m n) : GrahamCondition b a m n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h1, h3.swap, h4.swap, fun h => h5 ⟨h.1.symm.imp (fun h => ⟨h.2, h.1⟩)
    (fun h => ⟨h.2, h.1⟩), h.2⟩⟩

/-- Graham の条件は `m`, `n` の入れ替えで変わらない。 -/
theorem GrahamCondition.transpose (h : GrahamCondition a b m n) : GrahamCondition a b n m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.symm, h2.symm, h4, h3, fun h => h5 ⟨h.1, h.2.2, h.2.1⟩⟩

/-- `ab ∣ m` で、`ax + by = m` の正の解が 2 組以上あれば、`m ≥ 3ab`。 -/
theorem three_mul_le_of_dvd (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hd : a * b ∣ m) (h : TwoPosReps a b m) : 3 * (a * b) ≤ m := by
  rw [twoPosReps_iff ha hb hab] at h
  obtain ⟨x, y, hx, hy, e⟩ := h
  obtain ⟨k, rfl⟩ := hd
  have hax : 0 < a * x := Nat.mul_pos ha hx
  have hby : 0 < b * y := Nat.mul_pos hb hy
  have hc : 0 < a * b := Nat.mul_pos ha hb
  by_contra hlt
  have hk2 : k = 2 := by
    rcases k with _ | _ | _ | k
    · simp at e; omega
    · simp only [Nat.zero_add, Nat.mul_one] at e; omega
    · rfl
    · have : a * b * 3 ≤ a * b * (k + 1 + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  subst hk2
  have e' : a * x + b * y = a * b := by omega
  have hbx : b ∣ x := by
    have : b ∣ a * x := (Nat.dvd_add_left (Dvd.intro y rfl)).mp (e' ▸ Dvd.intro_left a rfl)
    exact (Nat.Coprime.symm hab).dvd_of_dvd_mul_left this
  have : a * b ≤ a * x := Nat.mul_le_mul_left _ (Nat.le_of_dvd hx hbx)
  omega

/-- `a ∣ m` で、`ax + by = m` の正の解が 2 組以上あれば、`m ≥ a(2b + 1)`。 -/
theorem mul_le_of_dvd_left (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hd : a ∣ m) (h : TwoPosReps a b m) : 2 * (a * b) + a ≤ m := by
  rw [twoPosReps_iff ha hb hab] at h
  obtain ⟨x, y, hx, hy, e⟩ := h
  have hay : a ∣ b * y := by
    have h1 : a ∣ a * x + a * b := Dvd.intro (x + b) (by ring)
    have h2 : a ∣ (a * x + a * b) + b * y := by
      have : (a * x + a * b) + b * y = m := by omega
      rwa [this]
    exact (Nat.dvd_add_right h1).mp h2
  have hy' : a ≤ y := Nat.le_of_dvd hy (hab.dvd_of_dvd_mul_left hay)
  have h1 : b * a ≤ b * y := Nat.mul_le_mul_left _ hy'
  have h2 : a * 1 ≤ a * x := Nat.mul_le_mul_left _ hx
  have h3 : b * a = a * b := Nat.mul_comm b a
  omega

/-- **補題 2.3** (盤面の大きさの下限)。`ax + by = m`, `ax + by = n` がどちらも正の解を 2 組以上もつとする。
(1) `m, n ≥ ab + a + b`。(2) `ab ∣ m` なら `m ≥ 3ab`。
(3) `a ∣ m` なら `m ≥ 2ab + a`、`b ∣ n` なら `n ≥ 2ab + b`。 -/
theorem lemma_2_3 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (r1 : TwoPosReps a b m) (r2 : TwoPosReps a b n) :
    (a * b + a + b ≤ m ∧ a * b + a + b ≤ n) ∧
      (a * b ∣ m → 3 * (a * b) ≤ m) ∧
      ((a ∣ m → 2 * (a * b) + a ≤ m) ∧ (b ∣ n → 2 * (a * b) + b ≤ n)) := by
  refine ⟨⟨?_, ?_⟩, fun h => three_mul_le_of_dvd ha hb hab h r1,
    fun h1 => mul_le_of_dvd_left ha hb hab h1 r1, fun h2 => ?_⟩
  · obtain ⟨x, y, hx, hy, e⟩ := (twoPosReps_iff ha hb hab).mp r1
    have := Nat.le_mul_of_pos_right a hx
    have := Nat.le_mul_of_pos_right b hy
    omega
  · obtain ⟨x, y, hx, hy, e⟩ := (twoPosReps_iff ha hb hab).mp r2
    have := Nat.le_mul_of_pos_right a hx
    have := Nat.le_mul_of_pos_right b hy
    omega
  · have := mul_le_of_dvd_left hb ha hab.symm h2 r2.swap
    have hba : b * a = a * b := Nat.mul_comm b a
    omega

/-- Graham の条件が成り立てば `m, n ≥ ab + a + b` (使うのは (G2) だけ。(G2) だけを仮定した形は `lemma_2_3`)。 -/
theorem GrahamCondition.le (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : GrahamCondition a b m n) : a * b + a + b ≤ m ∧ a * b + a + b ≤ n := by
  exact (lemma_2_3 ha hb hab h.2.2.1 h.2.2.2.1).1

end BrickFaultFree
