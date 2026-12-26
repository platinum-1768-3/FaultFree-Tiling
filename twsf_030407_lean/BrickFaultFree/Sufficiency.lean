import BrickFaultFree.CaseI
import BrickFaultFree.CaseII
import BrickFaultFree.CaseTwo
import BrickFaultFree.Bounds

/-!
# 十分性: Graham の条件を満たせば切れ目のない敷き詰めがある

場合分けして、`CaseI.lean` (`ab` が一辺を割り切る)、`CaseII.lean` (`a` と `b` が別々の辺を割り切る)、
`CaseOne.lean` (`a = 1`, `b ≥ 3`)、`CaseTwo.lean` (`a = 1`, `b = 2`) に帰着する。
-/

namespace BrickFaultFree

variable {a b m n : ℕ}

/-- 場合 I: `a b ∣ m`。 -/
theorem suff_I (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    (hdm : a * b ∣ m)
    (r1 : TwoPosReps a b m) (r2 : TwoPosReps a b n) :
    HasFaultFreeTiling a b m n := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hm3 := three_mul_le_of_dvd ha hb hab hdm r1
  obtain ⟨k, rfl⟩ := hdm
  obtain ⟨x', y', hx', hy', rfl⟩ := (twoPosReps_iff ha hb hab).mp r2
  have hk : 3 ≤ k := by
    by_contra hk
    have : a * b * (k + 1) ≤ a * b * 3 := Nat.mul_le_mul_left _ (by omega)
    have : 0 < a * b := Nat.mul_pos ha hb
    rw [Nat.mul_add] at *
    omega
  obtain ⟨s, rfl⟩ : ∃ s, x' = s + 1 := ⟨x' - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, y' = t + 1 := ⟨y' - 1, by omega⟩
  have key := hasFaultFreeTiling_caseI ha2 hlt hab hk s t
  have e1 : k * (a * b) = a * b * k := by ring
  have e2 : a * b + a + b + a * s + b * t = a * (s + 1) + b * (t + 1) + a * b := by ring
  rw [e1, e2] at key
  exact key

/-- 場合 II: `a ∣ m`, `b ∣ n`。 -/
theorem suff_II (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    (hdm : a ∣ m) (hdn : b ∣ n)
    (r1 : TwoPosReps a b m) (r2 : TwoPosReps a b n) :
    HasFaultFreeTiling a b m n := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  obtain ⟨-, -, hm3, hn3⟩ := lemma_2_3 ha hb hab r1 r2
  replace hm3 := hm3 hdm
  replace hn3 := hn3 hdn
  obtain ⟨M, rfl⟩ := hdm
  obtain ⟨N, rfl⟩ := hdn
  have hM : 2 * b + 1 ≤ M := by
    have h : a * (2 * b + 1) ≤ a * M := by
      calc a * (2 * b + 1) = 2 * (a * b) + a := by ring
        _ ≤ a * M := hm3
    exact Nat.le_of_mul_le_mul_left h ha
  have hN : 2 * a + 1 ≤ N := by
    have h : b * (2 * a + 1) ≤ b * N := by
      calc b * (2 * a + 1) = 2 * (a * b) + b := by ring
        _ ≤ b * N := hn3
    exact Nat.le_of_mul_le_mul_left h hb
  obtain ⟨s, rfl⟩ : ∃ s, M = 2 * b + 1 + s := ⟨M - (2 * b + 1), by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, N = 2 * a + 1 + t := ⟨N - (2 * a + 1), by omega⟩
  exact hasFaultFreeTiling_caseII ha2 hlt hab s t

/-- **十分性 (`a < b` の場合)**。 -/
theorem sufficiency_of_lt (ha : 0 < a) (hlt : a < b) (hab : Nat.Coprime a b)
    (h : GrahamCondition a b m n) : HasFaultFreeTiling a b m n := by
  have hb : 0 < b := by omega
  obtain ⟨hda, hdb, r1, r2, h66⟩ := h
  rcases Nat.lt_or_ge a 2 with ha1 | ha2
  · -- a = 1
    obtain rfl : a = 1 := by omega
    obtain ⟨⟨hm1, hn1⟩, -⟩ := lemma_2_3 ha hb hab r1 r2
    rcases Nat.lt_or_ge b 3 with hb2 | hb3
    · -- 1×2 ブロック
      obtain rfl : b = 2 := by omega
      refine hasFaultFreeTiling_two ?_ (by omega) (by omega)
        (fun h => h66 ⟨Or.inl ⟨rfl, rfl⟩, h.1, h.2⟩)
      rcases hdb with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
      · rw [Nat.mul_left_comm]; exact Nat.mul_mod_right 2 _
    · -- 1×b の棒 (b ≥ 3)
      have key : ∀ m n : ℕ, b ∣ m → TwoPosReps 1 b m → 2 * b + 1 ≤ n →
          HasFaultFreeTiling 1 b m n := by
        intro m n hd r hn'
        have h3 := three_mul_le_of_dvd ha hb hab (by simpa using hd) r
        obtain ⟨k, rfl⟩ := hd
        have h3' : b * 3 ≤ b * k := by omega
        have hk : 3 ≤ k := Nat.le_of_mul_le_mul_left h3' hb
        exact hasFaultFreeTiling_one hb3 hk hn'
      rcases hdb with hd | hd
      · exact key m n hd r1 (by omega)
      · exact (key n m hd r2 (by omega)).transpose
  · -- a ≥ 2
    rcases hda with ham | han <;> rcases hdb with hbm | hbn
    · exact suff_I ha2 hlt hab (hab.mul_dvd_of_dvd_of_dvd ham hbm) r1 r2
    · exact suff_II ha2 hlt hab ham hbn r1 r2
    · exact (suff_II ha2 hlt hab han hbm r2 r1).transpose
    · exact (suff_I ha2 hlt hab (hab.mul_dvd_of_dvd_of_dvd han hbn) r2 r1).transpose

/-- **十分性**。`a`, `b` が互いに素で `a ≠ b` のとき、Graham の条件を満たす盤面には
切れ目のない敷き詰めがある。 -/
theorem sufficiency (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b)
    (h : GrahamCondition a b m n) : HasFaultFreeTiling a b m n := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact sufficiency_of_lt ha hlt hab h
  · have hlt : b < a := by omega
    exact (sufficiency_of_lt hb hlt hab.symm h.swap).swap

end BrickFaultFree
