import BrickFaultFree.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# 条件 (1) の必要性: マスに重みをつける (論文の第 3.1 節)

`d ≥ 2` とし、整数 `i` の重みを、`d` で割った余りが `0` なら `1`、`d - 1` なら `-1`、それ以外なら `0` とする
(`weight`)。マス `(i, j)` には重みの積をつける。一辺が `d` の倍数である長方形では重みの和が `0` なので、
盤面をそのような長方形に分けられれば、盤面全体の和も `0` で、盤面の少なくとも一辺が `d` の倍数になる
(`dvd_of_rect_partition`)。`d = a` と `d = b` の場合が条件 (1) (`IsTiling.a_dvd`, `IsTiling.b_dvd`) で、
de Bruijn (1969) の定理 1 の二次元の場合にあたる。`a`, `b` が互いに素であることは仮定しない。
-/

namespace BrickFaultFree

variable {a b m n : ℕ} {T : Finset Brick}

/-- マスの重み。余りが 0 なら `1`、余りが `d - 1` なら `-1`、ほかは `0`。 -/
def weight (d i : ℕ) : ℤ := if i % d = 0 then 1 else if i % d = d - 1 then -1 else 0

/-- `0` 以上 `m` 未満の重みの和は、`d ∣ m` なら `0`、そうでなければ `1`。 -/
theorem sum_weight {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∑ i ∈ Finset.range m, weight d i = if m % d = 0 then 0 else 1 := by
  have hd1 : 1 ≤ d := by omega
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.mod_lt m (show 0 < d by omega)
    have h2 : (m + 1) % d = if m % d = d - 1 then 0 else m % d + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega)]
      split_ifs with h
      · rw [h, Nat.sub_add_cancel hd1, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [Finset.sum_range_succ, ih, weight, h2]
    by_cases h3 : m % d = 0
    · have h4 : m % d ≠ d - 1 := by omega
      simp [h3, show ¬ (0 = d - 1) by omega]
    · by_cases h4 : m % d = d - 1
      · simp [h4, show ¬ (d - 1 = 0) by omega]
      · simp [h3, h4]

/-- 長さ `h` が `d` の倍数なら、続いた `h` 個の重みの和は `0`。 -/
theorem sum_weight_Ico {d : ℕ} (hd : 2 ≤ d) {y h : ℕ} (hdh : d ∣ h) :
    ∑ i ∈ Finset.Ico y (y + h), weight d i = 0 := by
  have h1 := Finset.sum_range_add_sum_Ico (weight d) (Nat.le_add_right y h)
  obtain ⟨u, rfl⟩ := hdh
  rw [sum_weight hd, sum_weight hd, Nat.add_mul_mod_self_left] at h1
  omega

/-- **盤面を、どれも少なくとも一辺が `d` の倍数である長方形に分けられれば、盤面の少なくとも一辺も
`d` の倍数である**。長方形の大きさはまちまちでよい。
マス `(i, j)` に重み `weight d i * weight d j` をつけると、どの長方形の重みの和も `0` で、
盤面全体の和は、どちらの辺も `d` の倍数でなければ `1` になる。 -/
theorem dvd_of_rect_partition {ι : Type*} {d : ℕ} (hd : 0 < d) {s : Finset ι} {y x h w : ι → ℕ}
    (hin : ∀ t ∈ s, Finset.Ico (y t) (y t + h t) ×ˢ Finset.Ico (x t) (x t + w t) ⊆ board m n)
    (hcov : ∀ c ∈ board m n, ∃! t, t ∈ s ∧ c ∈ Finset.Ico (y t) (y t + h t) ×ˢ Finset.Ico (x t) (x t + w t))
    (hdvd : ∀ t ∈ s, d ∣ h t ∨ d ∣ w t) : d ∣ m ∨ d ∣ n := by
  classical
  rcases Nat.lt_or_ge d 2 with h1 | hd2
  · obtain rfl : d = 1 := by omega
    exact Or.inl (one_dvd m)
  -- 盤面は長方形の交わりのない和
  have hu : board m n = s.biUnion (fun t => Finset.Ico (y t) (y t + h t) ×ˢ Finset.Ico (x t) (x t + w t)) := by
    ext c
    rw [Finset.mem_biUnion]
    constructor
    · intro hc
      obtain ⟨t, ht, -⟩ := hcov c hc
      exact ⟨t, ht⟩
    · rintro ⟨t, ht, hc⟩
      exact hin t ht hc
  have hdisj : (s : Set ι).PairwiseDisjoint (fun t => Finset.Ico (y t) (y t + h t) ×ˢ Finset.Ico (x t) (x t + w t)) := by
    intro t ht t' ht' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨u, -, hu'⟩ := hcov c (hin t ht hc)
    exact hne ((hu' t ⟨ht, hc⟩).trans (hu' t' ⟨ht', hc'⟩).symm)
  have htot : ∑ c ∈ board m n, weight d c.1 * weight d c.2 = 0 := by
    rw [hu, Finset.sum_biUnion hdisj]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.sum_product, ← Finset.sum_mul_sum]
    rcases hdvd t ht with h' | h'
    · rw [sum_weight_Ico hd2 h', zero_mul]
    · rw [sum_weight_Ico hd2 h', mul_zero]
  rw [board, Finset.sum_product, ← Finset.sum_mul_sum, sum_weight hd2, sum_weight hd2] at htot
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  by_contra hno
  rw [not_or] at hno
  rw [ite_eq_right hno.1, ite_eq_right hno.2] at htot
  exact absurd htot (by decide)

/-- 敷き詰めがあれば、`a` は `m` か `n` を割り切る。 -/
theorem IsTiling.a_dvd (ha : 0 < a) (hT : IsTiling a b m n T) : a ∣ m ∨ a ∣ n :=
  dvd_of_rect_partition ha (s := T) (y := Brick.row) (x := Brick.col)
    (h := Brick.height a b) (w := Brick.width a b) hT.1 hT.2 fun β _ => by
      cases hρ : β.rot <;> simp [Brick.height, Brick.width, hρ]

/-- 敷き詰めがあれば、`b` は `m` か `n` を割り切る。 -/
theorem IsTiling.b_dvd (hb : 0 < b) (hT : IsTiling a b m n T) : b ∣ m ∨ b ∣ n :=
  dvd_of_rect_partition hb (s := T) (y := Brick.row) (x := Brick.col)
    (h := Brick.height a b) (w := Brick.width a b) hT.1 hT.2 fun β _ => by
      cases hρ : β.rot <;> simp [Brick.height, Brick.width, hρ]

end BrickFaultFree
