import BrickFaultFree.BaseD

/-!
# 場合 I: `ab ∣ m` の盤面 (`2 ≤ a < b`)

`m = k a b` (`k ≥ 3`)、`n = ab + a + b + a s + b t` の盤面の切れ目のない敷き詰めは、
基本形 D (`k ab × (ab + a + b + a s)`) の右端の `A` の柱を使って、横を `b` ずつ `t` 回広げれば得られる
(`widenTimes_spec`)。
-/

namespace BrickFaultFree

variable {a b : ℕ}

/-- **場合 I**。`2 ≤ a < b`、`a`, `b` は互いに素、`k ≥ 3` のとき、
`k a b × (a b + a + b + a s + b t)` の盤面には切れ目のない敷き詰めがある。 -/
theorem hasFaultFreeTiling_caseI (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    {k : ℕ} (hk : 3 ≤ k) (s t : ℕ) :
    HasFaultFreeTiling a b (k * (a * b)) (a * b + a + b + a * s + b * t) := by
  have hb : 0 < b := by omega
  -- 柱は一番下の ab 行にある: 行 (k - 1) ab = a ((k - 1) b) から
  have er : (k - 1) * (a * b) = a * ((k - 1) * b) := by ring
  have em : k * (a * b) = (k - 1) * (a * b) + a * b + a * 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 3 + j - 1 = 2 + j by omega]; ring
  have h := widenTimes_spec (by omega) hb hab hlt
    (baseD_isTiling ha2 hlt rfl hk s) (baseD_faultFree ha2 hlt hab rfl hk s)
    (baseD_right_stack ha2 rfl hk s) (by omega) er em (Or.inl (Nat.mul_pos (by omega) hb)) t
  exact ⟨_, h.1, h.2.1⟩

end BrickFaultFree
