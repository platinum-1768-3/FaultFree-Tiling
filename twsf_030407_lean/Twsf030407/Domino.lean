import Twsf030407.Defs
import Twsf030407.Tables

/-!
# 第三節: `1×2` のブロックの検討 (定理 1〜3、補題 1・2、表一〜表三、結論)

定理 2 と補題 1・2 は、作品の証明の筋 (線ごとの縦置き・横置きのブロックの数 `P_i`, `Q_j` の偶奇と、
ブロックの総数との比較) をそのまま形式化した。定理 3 は、作品と同じ「右端の縦置きのブロックを取り替えて
広げる」操作 (`BrickFaultFree` の補題 4.1) で示す。
-/

namespace Twsf

open BrickFaultFree

variable {m n : ℕ} {T : Finset Brick}

/-! ## 定理 1 -/

/-- **定理 1**。`1×2` のブロックで `m × n` の長方形を完全に覆えるなら、`m`, `n` の少なくとも一方は偶数。 -/
theorem thm1 (h : Covers 1 2 m n) : 2 ∣ m ∨ 2 ∣ n := by
  obtain ⟨T, hT⟩ := h
  exact (dvd_of_isTiling one_pos two_pos hT).2

/-- 定理 1 の証明の言い方 (面積が偶数) でも同じ。 -/
theorem thm1_area (h : Covers 1 2 m n) : 2 ∣ m * n := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T.card, by have := card_mul_area hT; omega⟩

/-! ## `P_i`, `Q_j` の基本 (定理 2 の証明の前半) -/

theorem Q_eq_P_transpose (T : Finset Brick) (j : ℕ) : Q T j = P (transposeT T) j := by
  unfold Q P transposeT
  rw [Finset.filter_image, Finset.card_image_of_injective _ Brick.transpose_injective]
  refine congrArg Finset.card (Finset.filter_congr ?_)
  intro β _
  simp [Brick.transpose]

theorem Q'_eq_P'_transpose (T : Finset Brick) (j : ℕ) : Q' T j = P' (transposeT T) j := by
  unfold Q' P' transposeT
  rw [Finset.filter_image, Finset.card_image_of_injective _ Brick.transpose_injective]
  refine congrArg Finset.card (Finset.filter_congr ?_)
  intro β _
  simp [Brick.transpose]

/-- 作品の式 `n = 1·P_i + 2·P'_i + P_{i-1}` (補題 1 の証明)。`P_0 = 0` と読めば `i = 1` の式
`n = 1·P_1 + 2·P'_1` も含む。 -/
theorem row_equation (hT : IsTiling 1 2 m n T) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    P T i + 2 * P' T i + P T (i - 1) = n := by
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  have h := row_eq one_pos two_pos hT (show r < m by omega)
  have e1 : (rowSet 1 2 T true r).card = P T (r + 1) + P T r := by
    unfold P
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext β
      have hg : hgt 1 2 true = 2 := rfl
      simp only [mem_rowSet, hg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h, hρ, h3, h4⟩
        rcases Nat.lt_or_ge β.row r with h5 | h5
        · exact Or.inr ⟨h, hρ, by omega⟩
        · exact Or.inl ⟨h, hρ, by omega⟩
      · rintro (⟨h, hρ, h3⟩ | ⟨h, hρ, h3⟩) <;> exact ⟨h, hρ, by omega, by omega⟩
    · rw [Finset.disjoint_left]; intro β h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  have e2 : (rowSet 1 2 T false r).card = P' T (r + 1) := by
    unfold P'
    congr 1; ext β
    have hg : hgt 1 2 false = 1 := rfl
    simp only [mem_rowSet, hg, Finset.mem_filter]
    constructor
    · rintro ⟨h, hρ, h3, h4⟩; exact ⟨h, hρ, by omega⟩
    · rintro ⟨h, hρ, h3⟩; exact ⟨h, hρ, by omega, by omega⟩
  rw [e1, e2] at h
  simp only [Nat.add_sub_cancel]
  omega

/-- 作品の式 `m = 2·Q'_j + 1·Q_j + Q_{j-1}` (補題 2 の証明)。 -/
theorem col_equation (hT : IsTiling 1 2 m n T) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    Q T j + 2 * Q' T j + Q T (j - 1) = m := by
  rw [Q_eq_P_transpose, Q_eq_P_transpose, Q'_eq_P'_transpose]
  exact row_equation hT.transpose hj hjn

/-- `P_i` の偶奇は `i·n` の偶奇と同じ (行の式を上から順に使う)。 -/
theorem P_parity (hT : IsTiling 1 2 m n T) : ∀ i, i ≤ m → P T i % 2 = (i * n) % 2
  | 0, _ => by simp [P]
  | i + 1, h => by
    have ih := P_parity hT i (by omega)
    have e := row_equation hT (show 1 ≤ i + 1 by omega) h
    simp only [Nat.add_sub_cancel] at e
    rw [Nat.add_one_mul]
    generalize i * n = k at ih ⊢
    omega

/-- `Q_j` の偶奇は `j·m` の偶奇と同じ。 -/
theorem Q_parity (hT : IsTiling 1 2 m n T) (j : ℕ) (hj : j ≤ n) : Q T j % 2 = (j * m) % 2 := by
  rw [Q_eq_P_transpose]
  exact P_parity hT.transpose j hj

/-- 貫通線がなければ `P_i > 0` (`P_i = 0` なら `T_{i+1}` が貫通線になる)。 -/
theorem P_pos (hF : FaultFree 1 2 m n T) {i : ℕ} (hi : 1 ≤ i) (him : i < m) : 0 < P T i := by
  obtain ⟨β, hβ, h3, h4⟩ := hF.2 i (by omega) him
  apply Finset.card_pos.mpr
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, ?_⟩⟩
  cases hρ : β.rot <;> simp [Brick.height, hρ] at h4 ⊢ <;> omega

/-- 貫通線がなければ `Q_j > 0`。 -/
theorem Q_pos (hF : FaultFree 1 2 m n T) {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) : 0 < Q T j := by
  rw [Q_eq_P_transpose]
  exact P_pos hF.transpose hj hjn

/-! ## 補題 1・補題 2 -/

/-- **補題 1**。`1×2` のブロックによる `m × n` の貫通線のない長方形で、`m`, `n` がともに偶数なら、
(1) `P_i` は偶数で `P_i ≥ 2` (`1 ≤ i ≤ m - 1`)、(2) `Q_j` は偶数で `Q_j ≥ 2` (`1 ≤ j ≤ n - 1`)。 -/
theorem lemma1 (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hm : 2 ∣ m) (hn : 2 ∣ n) :
    (∀ i, 1 ≤ i → i ≤ m - 1 → 2 ∣ P T i ∧ 2 ≤ P T i) ∧
      (∀ j, 1 ≤ j → j ≤ n - 1 → 2 ∣ Q T j ∧ 2 ≤ Q T j) := by
  constructor
  · intro i h1 h2
    have hp := P_parity hT i (by omega)
    have hpos := P_pos hF h1 (show i < m by omega)
    rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hn i)] at hp
    exact ⟨Nat.dvd_of_mod_eq_zero hp, by omega⟩
  · intro j h1 h2
    have hp := Q_parity hT j (by omega)
    have hpos := Q_pos hF h1 (show j < n by omega)
    rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hm j)] at hp
    exact ⟨Nat.dvd_of_mod_eq_zero hp, by omega⟩

/-- **補題 2**。`m` が奇数、`n` が偶数なら、(1) `P_i` は偶数で `P_i ≥ 2` (`1 ≤ i ≤ m - 1`)、
(2) `1 ≤ j ≤ n - 1` について、`j` が偶数なら `Q_j` は偶数で `Q_j ≥ 2`、`j` が奇数なら `Q_j` は奇数。 -/
theorem lemma2 (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hm : ¬ 2 ∣ m) (hn : 2 ∣ n) :
    (∀ i, 1 ≤ i → i ≤ m - 1 → 2 ∣ P T i ∧ 2 ≤ P T i) ∧
      (∀ j, 1 ≤ j → j ≤ n - 1 →
        (2 ∣ j → 2 ∣ Q T j ∧ 2 ≤ Q T j) ∧ (¬ 2 ∣ j → ¬ 2 ∣ Q T j)) := by
  constructor
  · intro i h1 h2
    have hp := P_parity hT i (by omega)
    have hpos := P_pos hF h1 (show i < m by omega)
    rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hn i)] at hp
    exact ⟨Nat.dvd_of_mod_eq_zero hp, by omega⟩
  · intro j h1 h2
    have hp := Q_parity hT j (by omega)
    have hpos := Q_pos hF h1 (show j < n by omega)
    have hm1 : m % 2 = 1 := by omega
    rw [Nat.mul_mod, hm1, Nat.mul_one, Nat.mod_mod] at hp
    constructor
    · intro hj
      exact ⟨by omega, by omega⟩
    · intro hj; omega

/-! ## ブロックの総数 (定理 2 の証明の式 `ΣP_i + ΣQ_j = mn/2`) -/

/-- 縦置きのブロックの数は `P_1 + … + P_{m-1}`、横置きのブロックの数は `Q_1 + … + Q_{n-1}` なので、
ブロックの総数は `ΣP_i + ΣQ_j`。 -/
theorem card_eq_sum (hT : IsTiling 1 2 m n T) :
    T.card = ∑ i ∈ Finset.Icc 1 (m - 1), P T i + ∑ j ∈ Finset.Icc 1 (n - 1), Q T j := by
  rw [← Finset.card_filter_add_card_filter_not (s := T) (fun β => β.rot = true)]
  congr 1
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun β : Brick => β.row + 1)
      (t := Finset.Icc 1 (m - 1))]
    · apply Finset.sum_congr rfl
      intro i _
      unfold P
      rw [Finset.filter_filter]
    · intro β hβ
      have hβ' := Finset.mem_filter.mp (Finset.mem_coe.mp hβ)
      have h := (hT.inside one_pos two_pos hβ'.1).1
      simp only [Brick.height, hβ'.2, ite_true] at h
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun β : Brick => β.col + 1)
      (t := Finset.Icc 1 (n - 1))]
    · apply Finset.sum_congr rfl
      intro j _
      unfold Q
      rw [Finset.filter_filter]
      refine congrArg Finset.card (Finset.filter_congr ?_)
      intro β _
      simp
    · intro β hβ
      have hβ' := Finset.mem_filter.mp (Finset.mem_coe.mp hβ)
      have h := (hT.inside one_pos two_pos hβ'.1).2
      have hρ : β.rot = false := by simpa using hβ'.2
      have hw : β.width 1 2 = 2 := by simp [Brick.width, hρ]
      rw [hw] at h
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega

/-- ブロックの総数は `mn/2`。 -/
theorem two_mul_card (hT : IsTiling 1 2 m n T) : 2 * T.card = m * n := by
  have := card_mul_area hT; omega

/-! ## 定理 2 -/

/-- どの項も 2 以上なら、`1` から `k` までの和は `2k` 以上。 -/
theorem two_mul_le_sum {f : ℕ → ℕ} {k : ℕ} (h : ∀ i ∈ Finset.Icc 1 k, 2 ≤ f i) :
    2 * k ≤ ∑ i ∈ Finset.Icc 1 k, f i := by
  have h1 := Finset.sum_le_sum h
  rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.card_Icc] at h1
  omega

/-- 積が偶数なら、どちらかが偶数。 -/
theorem two_dvd_mul {m n : ℕ} (h : 2 ∣ m * n) : 2 ∣ m ∨ 2 ∣ n := by
  have h0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at h0
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
  · rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · exact Or.inr (Nat.dvd_of_mod_eq_zero h2)
    · rw [h1, h2] at h0
      simp at h0

/-- 定理 2 (1) の証明の最初の不等式: `ΣP_i + ΣQ_j ≥ 2(m-1) + 2(n-1)`。 -/
theorem thm2_even_sum (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hm : 2 ∣ m)
    (hn : 2 ∣ n) :
    2 * (m - 1) + 2 * (n - 1) ≤
      ∑ i ∈ Finset.Icc 1 (m - 1), P T i + ∑ j ∈ Finset.Icc 1 (n - 1), Q T j := by
  obtain ⟨hP, hQ⟩ := lemma1 hT hF hm hn
  have h1 := two_mul_le_sum (fun i hi => (hP i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2)
  have h2 := two_mul_le_sum (fun j hj => (hQ j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).2)
  omega

/-- 定理 2 (1) の証明の不等式: `m`, `n` がともに偶数なら `(m - 4)(n - 4) ≥ 8`。 -/
theorem thm2_even_ineq (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hm0 : 0 < m)
    (hn0 : 0 < n) (hm : 2 ∣ m) (hn : 2 ∣ n) : (8 : ℤ) ≤ ((m : ℤ) - 4) * ((n : ℤ) - 4) := by
  have h1 := thm2_even_sum hT hF hm hn
  have h3 := card_eq_sum hT
  have h4 := two_mul_card hT
  have h5 : 4 * m + 4 * n ≤ m * n + 8 := by
    generalize m * n = k at h4 ⊢
    omega
  have h6 : (4 : ℤ) * m + 4 * n ≤ (m : ℤ) * n + 8 := by exact_mod_cast h5
  have e : ((m : ℤ) - 4) * ((n : ℤ) - 4) = (m : ℤ) * n - 4 * m - 4 * n + 16 := by ring
  rw [e]; linarith

/-- 偶偶型では、`m, n ≥ 6` で、`6×6` ではない (不等式 `(m - 4)(n - 4) ≥ 8` から)。 -/
theorem thm2_even_bounds (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hm0 : 0 < m)
    (hn0 : 0 < n) (hm : 2 ∣ m) (hn : 2 ∣ n) : 6 ≤ m ∧ 6 ≤ n ∧ ¬(m = 6 ∧ n = 6) := by
  have h := thm2_even_ineq hT hF hm0 hn0 hm hn
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm0
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn0
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    have : m = 2 ∨ m = 4 := by omega
    rcases this with rfl | rfl <;> push_cast at h <;> linarith
  · by_contra hlt
    have : n = 2 ∨ n = 4 := by omega
    rcases this with rfl | rfl <;> push_cast at h <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num at h

/-- 偶偶型の最小: 面積は `48` 以上で、`48` になるのは `6×8` と `8×6` だけ。 -/
theorem thm2_even_area (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hm0 : 0 < m)
    (hn0 : 0 < n) (hm : 2 ∣ m) (hn : 2 ∣ n) :
    48 ≤ m * n ∧ (m * n = 48 → (m = 6 ∧ n = 8) ∨ (m = 8 ∧ n = 6)) := by
  obtain ⟨h1, h2, h3⟩ := thm2_even_bounds hT hF hm0 hn0 hm hn
  by_cases hn6 : n = 6
  · subst hn6
    have hm8 : 8 ≤ m := by omega
    constructor <;> omega
  · have hn8 : 8 ≤ n := by omega
    by_cases hm6 : m = 6
    · subst hm6
      constructor <;> omega
    · have hm8 : 8 ≤ m := by omega
      have := Nat.mul_le_mul hm8 hn8
      constructor <;> omega

/-- 奇偶型の下からの見積もり `1, 2, 1, 2, …` (奇数番目は `1` 以上、偶数番目は `2` 以上)。 -/
def lowQ (j : ℕ) : ℕ := if j % 2 = 0 then 2 else 1

theorem sum_lowQ : ∀ k, ∑ j ∈ Finset.Icc 1 (2 * k + 1), lowQ j = 3 * k + 1
  | 0 => by simp [lowQ]
  | k + 1 => by
    have e : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
    rw [e, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), sum_lowQ k]
    have h1 : lowQ (2 * k + 1 + 1) = 2 := by unfold lowQ; split_ifs <;> omega
    have h2 : lowQ (2 * k + 1 + 1 + 1) = 1 := by unfold lowQ; split_ifs <;> omega
    rw [h1, h2]
    omega

/-- 定理 2 (2) の証明の最初の不等式: `m` が奇数、`n` が偶数なら
`ΣP_i + ΣQ_j ≥ 2(m-1) + [(1+2)·(n-2)/2 + 1]`。 -/
theorem thm2_odd_sum (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hn0 : 0 < n)
    (hm : ¬ 2 ∣ m) (hn : 2 ∣ n) :
    2 * (m - 1) + ((1 + 2) * ((n - 2) / 2) + 1) ≤
      ∑ i ∈ Finset.Icc 1 (m - 1), P T i + ∑ j ∈ Finset.Icc 1 (n - 1), Q T j := by
  obtain ⟨hP, hQ⟩ := lemma2 hT hF hm hn
  have h1 := two_mul_le_sum (fun i hi => (hP i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2)
  have h2 : ∑ j ∈ Finset.Icc 1 (n - 1), lowQ j ≤ ∑ j ∈ Finset.Icc 1 (n - 1), Q T j := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    unfold lowQ
    split_ifs with h
    · exact ((hQ j hj1 hj2).1 (Nat.dvd_of_mod_eq_zero h)).2
    · exact Q_pos hF hj1 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 2 := ⟨(n - 2) / 2, by omega⟩
  subst hk
  rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, sum_lowQ] at h2
  rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, show (2 * k + 2 - 2) / 2 = k by omega]
  omega

/-- 定理 2 (2) の証明の不等式: `m` が奇数、`n` が偶数なら `(m - 3)(n - 4) ≥ 4`。 -/
theorem thm2_odd_ineq (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hm0 : 0 < m)
    (hn0 : 0 < n) (hm : ¬ 2 ∣ m) (hn : 2 ∣ n) : (4 : ℤ) ≤ ((m : ℤ) - 3) * ((n : ℤ) - 4) := by
  have h1 := thm2_odd_sum hT hF hn0 hm hn
  have h3 := card_eq_sum hT
  have h4 := two_mul_card hT
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 2 := ⟨(n - 2) / 2, by omega⟩
  subst hk
  have h5 : 2 * m + 3 * k ≤ m * k + m + 1 := by
    have e : m * (2 * k + 2) = 2 * (m * k) + 2 * m := by ring
    rw [e] at h4
    rw [show (2 * k + 2 - 2) / 2 = k by omega] at h1
    generalize m * k = q at h4 ⊢
    omega
  have h6 : (2 : ℤ) * m + 3 * k ≤ (m : ℤ) * k + m + 1 := by exact_mod_cast h5
  push_cast
  have e : ((m : ℤ) - 3) * (2 * (k : ℤ) + 2 - 4) = 2 * ((m : ℤ) * k) - 2 * m - 6 * k + 6 := by ring
  rw [e]; linarith

/-- 奇偶型では、ブロックが 2 個以上なら `m ≥ 5`, `n ≥ 6` (不等式 `(m - 3)(n - 4) ≥ 4` から)。 -/
theorem thm2_odd_bounds (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hc : 2 ≤ T.card)
    (hm : ¬ 2 ∣ m) (hn : 2 ∣ n) : 5 ≤ m ∧ 6 ≤ n := by
  obtain ⟨hm0, hn0⟩ := pos_of_two_le_card one_pos two_pos hT hc
  have h := thm2_odd_ineq hT hF hm0 hn0 hm hn
  have h4 := two_mul_card hT
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm0
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn0
  have hm5 : 5 ≤ m := by
    by_contra hlt
    have : m = 1 ∨ m = 3 := by omega
    rcases this with rfl | rfl
    · push_cast at h
      have hn2 : (n : ℤ) ≤ 2 := by linarith
      have : n ≤ 2 := by exact_mod_cast hn2
      omega
    · push_cast at h; linarith
  refine ⟨hm5, ?_⟩
  by_contra hlt
  have : n = 2 ∨ n = 4 := by omega
  have hm5' : (5 : ℤ) ≤ m := by exact_mod_cast hm5
  rcases this with rfl | rfl <;> push_cast at h <;> linarith

/-- `1×2` のブロックを 2 個以上使う貫通線のない長方形では、面積が偶数で、`m, n ≥ 5`、`6×6` ではない。
定理 2 の二つの不等式だけから出る。 -/
theorem domino_bounds (h : HasNontrivialTiling 1 2 m n) :
    2 ∣ m * n ∧ 5 ≤ m ∧ 5 ≤ n ∧ ¬(m = 6 ∧ n = 6) := by
  obtain ⟨T, hT, hF, hc⟩ := h
  obtain ⟨hm0, hn0⟩ := pos_of_two_le_card one_pos two_pos hT hc
  have harea : 2 ∣ m * n := ⟨T.card, (two_mul_card hT).symm⟩
  refine ⟨harea, ?_⟩
  by_cases hm : 2 ∣ m <;> by_cases hn : 2 ∣ n
  · have := thm2_even_bounds hT hF hm0 hn0 hm hn
    omega
  · have hc' : 2 ≤ (transposeT T).card := by
      rwa [transposeT, Finset.card_image_of_injective _ Brick.transpose_injective]
    have := thm2_odd_bounds hT.transpose hF.transpose hc' hn hm
    omega
  · have := thm2_odd_bounds hT hF hc hm hn
    omega
  · exfalso
    rcases two_dvd_mul harea with h | h
    · exact hm h
    · exact hn h

/-- `1×2` のブロックでは、`6×6` の貫通線のない長方形は敷き詰められない
(定理 2 の不等式 `(m - 4)(n - 4) ≥ 8` に反する)。 -/
theorem not_six_six : ¬ HasFaultFreeTiling 1 2 6 6 := by
  rintro ⟨T, hT, hF⟩
  exact (thm2_even_bounds hT hF (by omega) (by omega) (by decide) (by decide)).2.2 ⟨rfl, rfl⟩

/-- 図七 (`6×8`) と図八 (`5×6`) は、ブロックを 2 個以上使う貫通線のない長方形である。 -/
theorem hnt_6_8 : HasNontrivialTiling 1 2 6 8 := hnt_of_ok one_pos two_pos fig7_ok (by decide)

theorem hnt_5_6 : HasNontrivialTiling 1 2 5 6 := hnt_of_ok one_pos two_pos fig8_ok (by decide)

/-- **定理 2 (1)**。`m`, `n` がともに偶数のとき、`6×8` と `8×6` は貫通線のない長方形で、偶偶型の
貫通線のない長方形はどれも `m, n ≥ 6`、面積 `48` 以上、面積が `48` になるのはこの二つだけである。 -/
theorem thm2_even :
    HasNontrivialTiling 1 2 6 8 ∧ HasNontrivialTiling 1 2 8 6 ∧
      ∀ m n, 2 ∣ m → 2 ∣ n → HasNontrivialTiling 1 2 m n →
        6 ≤ m ∧ 6 ≤ n ∧ 48 ≤ m * n ∧ (m * n = 48 → (m = 6 ∧ n = 8) ∨ (m = 8 ∧ n = 6)) := by
  refine ⟨hnt_6_8, hnt_transpose hnt_6_8, ?_⟩
  rintro m n hm hn ⟨T, hT, hF, hc⟩
  obtain ⟨hm0, hn0⟩ := pos_of_two_le_card one_pos two_pos hT hc
  obtain ⟨h1, h2, -⟩ := thm2_even_bounds hT hF hm0 hn0 hm hn
  exact ⟨h1, h2, thm2_even_area hT hF hm0 hn0 hm hn⟩

/-- **定理 2 (2)**。`m` が奇数、`n` が偶数のとき、`5×6` は貫通線のない長方形で、奇偶型の
貫通線のない長方形はどれも `m ≥ 5`, `n ≥ 6`。`m` が偶数、`n` が奇数のときは `6×5` で、`m ≥ 6`, `n ≥ 5`。 -/
theorem thm2_odd :
    HasNontrivialTiling 1 2 5 6 ∧ HasNontrivialTiling 1 2 6 5 ∧
      (∀ m n, ¬ 2 ∣ m → 2 ∣ n → HasNontrivialTiling 1 2 m n → 5 ≤ m ∧ 6 ≤ n) ∧
      (∀ m n, 2 ∣ m → ¬ 2 ∣ n → HasNontrivialTiling 1 2 m n → 6 ≤ m ∧ 5 ≤ n) := by
  refine ⟨hnt_5_6, hnt_transpose hnt_5_6, ?_, ?_⟩
  · rintro m n hm hn ⟨T, hT, hF, hc⟩
    exact thm2_odd_bounds hT hF hc hm hn
  · rintro m n hm hn h
    obtain ⟨T, hT, hF, hc⟩ := hnt_transpose h
    have := thm2_odd_bounds hT hF hc hn hm
    omega

/-! ### 図六・図七・図八に書かれた数値 -/

/-- 図六の説明: `P_1 = 2`, `P_2 = 2`, `Q_1 = 1`, `Q_2 = 2`, `P'_1 = 2`, `P'_2 = 1`, `Q'_1 = 2`,
`Q'_2 = 1`。 -/
theorem fig6_values :
    P fig8.toFinset 1 = 2 ∧ P fig8.toFinset 2 = 2 ∧ Q fig8.toFinset 1 = 1 ∧ Q fig8.toFinset 2 = 2 ∧
      P' fig8.toFinset 1 = 2 ∧ P' fig8.toFinset 2 = 1 ∧ Q' fig8.toFinset 1 = 2 ∧
      Q' fig8.toFinset 2 = 1 := by
  decide +kernel

/-- 図七 (`6×8`) では `P_i = 2`, `Q_j = 2` (`1 ≤ i ≤ 5`, `1 ≤ j ≤ 7`)。 -/
theorem fig7_values :
    (∀ i ∈ Finset.Icc 1 5, P fig7.toFinset i = 2) ∧ (∀ j ∈ Finset.Icc 1 7, Q fig7.toFinset j = 2) := by
  decide +kernel

/-- 図八 (`5×6`) では `P_i = 2` (`1 ≤ i ≤ 4`)、`Q_1 = 1`, `Q_2 = 2`, `Q_3 = 1`, `Q_4 = 2`, `Q_5 = 1`。 -/
theorem fig8_values :
    (∀ i ∈ Finset.Icc 1 4, P fig8.toFinset i = 2) ∧ Q fig8.toFinset 1 = 1 ∧ Q fig8.toFinset 2 = 2 ∧
      Q fig8.toFinset 3 = 1 ∧ Q fig8.toFinset 4 = 2 ∧ Q fig8.toFinset 5 = 1 := by
  decide +kernel

/-! ## 定理 3 -/

/-- 定理 3 の証明の最初の主張: 貫通線のない長方形の右端には、縦置きのブロックが少なくとも 1 個ある
(なければ、右端から 2 つ目の縦線が貫通線になる)。 -/
theorem exists_right_vertical (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hn : 3 ≤ n) :
    ∃ r, (⟨r, n - 1, true⟩ : Brick) ∈ T := by
  obtain ⟨β, hβ, h1, h2⟩ := hF.1 (n - 2) (by omega) (by omega)
  have hρ : β.rot = false := by
    cases hρ : β.rot
    · rfl
    · simp [Brick.width, hρ] at h2; omega
  have hw : β.width 1 2 = 2 := by simp [Brick.width, hρ]
  have hbh : β.height 1 2 = 1 := by simp [Brick.height, hρ]
  rw [hw] at h2
  have hin := hT.inside one_pos two_pos hβ
  rw [hbh] at hin
  obtain ⟨γ, hγ, hc⟩ := hT.cover (show β.row < m by omega) (show n - 1 < n by omega)
  rw [mem_cells] at hc
  have hgin := hT.inside one_pos two_pos hγ
  cases hγρ : γ.rot
  · exfalso
    have hgw : γ.width 1 2 = 2 := by simp [Brick.width, hγρ]
    have hgh : γ.height 1 2 = 1 := by simp [Brick.height, hγρ]
    rw [hgw, hgh] at hc
    rw [hgw] at hgin
    have h3 : (β.row, n - 2) ∈ β.cells 1 2 := by rw [mem_cells, hw, hbh]; omega
    have h4 : (β.row, n - 2) ∈ γ.cells 1 2 := by rw [mem_cells, hgw, hgh]; omega
    have e := hT.eq_of_mem hβ hγ h3 h4
    rw [e] at h1
    omega
  · have hgw : γ.width 1 2 = 1 := by simp [Brick.width, hγρ]
    rw [hgw] at hc
    obtain ⟨r, c, ρ⟩ := γ
    simp only at hγρ hc
    subst hγρ
    have hcn : c = n - 1 := by omega
    subst hcn
    exact ⟨r, hγ⟩

/-- **定理 3 の横方向の拡大** (作品の図九の操作)。右端の縦置きのブロックを取り替えて、長さを 2 増やす。 -/
theorem thm3_right (hT : IsTiling 1 2 m n T) (hF : FaultFree 1 2 m n T) (hm : 3 ≤ m)
    (hn : 3 ≤ n) : ∃ T', IsTiling 1 2 m (n + 2) T' ∧ FaultFree 1 2 m (n + 2) T' := by
  obtain ⟨r, hr⟩ := exists_right_vertical hT hF hn
  obtain ⟨T', h1, h2, -, -⟩ := lemma_4_1 one_pos two_pos (Nat.coprime_one_left 2) (by omega)
    hT hF (one_dvd m) (by omega) (one_dvd r) (by omega) (fill_one_subset hr)
  exact ⟨T', h1, h2⟩

/-- **定理 3**。`1×2` のブロックで、`m × n` が貫通線のない長方形 (ブロック 2 個以上) であれば、
`m × (n + 2)` と `(m + 2) × n` も貫通線のない長方形である。 -/
theorem thm3 (h : HasNontrivialTiling 1 2 m n) :
    HasNontrivialTiling 1 2 m (n + 2) ∧ HasNontrivialTiling 1 2 (m + 2) n := by
  obtain ⟨-, hm5, hn5, -⟩ := domino_bounds h
  have key : ∀ {m n : ℕ}, 5 ≤ m → 5 ≤ n → HasNontrivialTiling 1 2 m n →
      HasNontrivialTiling 1 2 m (n + 2) := by
    rintro m n hm hn ⟨T, hT, hF, -⟩
    obtain ⟨T', h1, h2⟩ := thm3_right hT hF (by omega) (by omega)
    refine hnt_of_ok one_pos two_pos ⟨h1, h2⟩ ?_
    have : 5 * 5 ≤ m * (n + 2) := Nat.mul_le_mul hm (by omega)
    omega
  exact ⟨key hm5 hn5 h, hnt_transpose (key hn5 hm5 (hnt_transpose h))⟩

/-- 定義どおりに読む (ブロック 1 個だけの長方形も貫通線のない長方形に数える) と、定理 3 は成り立たない:
`1×2` (ブロック 1 個) は貫通線のない長方形だが、`1×4` はそうではない。 -/
theorem thm3_literal_counterexample :
    HasFaultFreeTiling 1 2 1 2 ∧ ¬ HasFaultFreeTiling 1 2 1 4 := by
  refine ⟨hasFaultFreeTiling_single one_pos two_pos, fun h => ?_⟩
  have := domino_bounds (hnt_of_ff one_pos two_pos (by omega) (by omega) h (by omega))
  omega

/-! ## (四) 定理 3 による拡大で得られる長方形 -/

/-- `5×6` と `6×8` から始めて、長さか幅を 2 ずつ増やして得られる大きさ。 -/
inductive Reach : ℕ → ℕ → Prop
  | base56 : Reach 5 6
  | base68 : Reach 6 8
  | right {m n : ℕ} : Reach m n → Reach m (n + 2)
  | down {m n : ℕ} : Reach m n → Reach (m + 2) n

theorem Reach.add {m n : ℕ} (h : Reach m n) : ∀ i j, Reach (m + 2 * i) (n + 2 * j)
  | 0, 0 => h
  | 0, j + 1 => (Reach.add h 0 j).right
  | i + 1, j => (Reach.add h i j).down

/-- `Reach` の中身: 奇数×偶数で `m ≥ 5`, `n ≥ 6`、または偶数×偶数で `m ≥ 6`, `n ≥ 8`。 -/
theorem reach_iff : Reach m n ↔
    (m % 2 = 1 ∧ n % 2 = 0 ∧ 5 ≤ m ∧ 6 ≤ n) ∨ (m % 2 = 0 ∧ n % 2 = 0 ∧ 6 ≤ m ∧ 8 ≤ n) := by
  constructor
  · intro h
    induction h with
    | base56 => omega
    | base68 => omega
    | right _ ih => omega
    | down _ ih => omega
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · have := Reach.base56.add ((m - 5) / 2) ((n - 6) / 2)
      rwa [show 5 + 2 * ((m - 5) / 2) = m by omega, show 6 + 2 * ((n - 6) / 2) = n by omega] at this
    · have := Reach.base68.add ((m - 6) / 2) ((n - 8) / 2)
      rwa [show 6 + 2 * ((m - 6) / 2) = m by omega, show 8 + 2 * ((n - 8) / 2) = n by omega] at this

/-- `5×6` と `6×8` から定理 3 で広げて得られる長方形は、どれも貫通線のない長方形である。 -/
theorem reach_sound (h : Reach m n) : HasNontrivialTiling 1 2 m n := by
  induction h with
  | base56 => exact hnt_5_6
  | base68 => exact hnt_6_8
  | right _ ih => exact (thm3 ih).1
  | down _ ih => exact (thm3 ih).2

/-- **(四) の正しい形**。`1×2` のブロックで貫通線のない長方形 (ブロック 2 個以上) を敷き詰められるのは、
`m × n` か `n × m` が、`5×6` と `6×8` から長さか幅を 2 ずつ増やして得られるとき、かつそのときに限る。 -/
theorem sec3_4_fixed : HasNontrivialTiling 1 2 m n ↔ Reach m n ∨ Reach n m := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := domino_bounds h
    rw [reach_iff, reach_iff]
    rcases two_dvd_mul h1 with h | h <;> omega
  · rintro (h | h)
    · exact reach_sound h
    · exact hnt_transpose (reach_sound h)

/-- **(四) の原文どおりの形は成り立たない**: `8×6` は貫通線のない長方形だが、`5×6` と `6×8` から
長さか幅を 2 ずつ増やしても得られない (`m` と `n` を入れ替えれば得られる)。 -/
theorem sec3_4_literal_counterexample : HasNontrivialTiling 1 2 8 6 ∧ ¬ Reach 8 6 := by
  refine ⟨hnt_transpose hnt_6_8, ?_⟩
  rw [reach_iff]; omega

/-- `1×2` のブロックについての判定 (定理 2 と定理 3 から): 面積が偶数、`m, n ≥ 5`、`6×6` でない。 -/
theorem domino_iff : HasNontrivialTiling 1 2 m n ↔
    2 ∣ m * n ∧ 5 ≤ m ∧ 5 ≤ n ∧ ¬(m = 6 ∧ n = 6) := by
  constructor
  · exact domino_bounds
  · rintro ⟨h1, h2, h3, h4⟩
    rw [sec3_4_fixed, reach_iff, reach_iff]
    rcases two_dvd_mul h1 with h | h <;> omega

/-! ## 表一・表二と、(五) の結論 -/

/-- 「`(2x+1) × 2y` の形 (`x ≥ 2`, `y ≥ 3`)」。 -/
def FormOE (m n : ℕ) : Prop := ∃ x y, 2 ≤ x ∧ 3 ≤ y ∧ m = 2 * x + 1 ∧ n = 2 * y

/-- 「`2x × 2y` の形 (`x ≥ 3`, `y ≥ 4`)」。 -/
def FormEE (m n : ℕ) : Prop := ∃ x y, 3 ≤ x ∧ 4 ≤ y ∧ m = 2 * x ∧ n = 2 * y

/-- **表一**。`2x × 2y` (`x ≥ 3`, `y ≥ 4`) は、どれも貫通線のない長方形である。 -/
theorem table1 (h : FormEE m n) : HasNontrivialTiling 1 2 m n := by
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ := h
  exact reach_sound (reach_iff.mpr (by omega))

/-- **表二**。`(2x+1) × 2y` (`x ≥ 2`, `y ≥ 3`) は、どれも貫通線のない長方形である。 -/
theorem table2 (h : FormOE m n) : HasNontrivialTiling 1 2 m n := by
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ := h
  exact reach_sound (reach_iff.mpr (by omega))

/-- **(五) の結論 1**。`m` が奇数、`n` が偶数の貫通線のない長方形は、`(2x+1) × 2y` (`x ≥ 2`, `y ≥ 3`) の形。 -/
theorem sec3_5_odd (h : HasNontrivialTiling 1 2 m n) (hm : ¬ 2 ∣ m) (hn : 2 ∣ n) : FormOE m n := by
  have := thm2_odd.2.2.1 m n hm hn h
  exact ⟨(m - 1) / 2, n / 2, by omega, by omega, by omega, by omega⟩

/-- **(五) の結論 2 の正しい形**。`m`, `n` がともに偶数の貫通線のない長方形は、`m × n` か `n × m` が
`2x × 2y` (`x ≥ 3`, `y ≥ 4`) の形。 -/
theorem sec3_5_even (h : HasNontrivialTiling 1 2 m n) (hm : 2 ∣ m) (hn : 2 ∣ n) :
    FormEE m n ∨ FormEE n m := by
  obtain ⟨-, h2, h3, h4⟩ := domino_bounds h
  by_cases h8 : 8 ≤ n
  · exact Or.inl ⟨m / 2, n / 2, by omega, by omega, by omega, by omega⟩
  · exact Or.inr ⟨n / 2, m / 2, by omega, by omega, by omega, by omega⟩

/-- **結論四の正しい形**。`1×2` のブロックで `m × n` の貫通線のない長方形を敷き詰められる ⇔
`m × n` か `n × m` が、`(2x+1) × 2y` (`x ≥ 2`, `y ≥ 3`) の形か `2x × 2y` (`x ≥ 3`, `y ≥ 4`) の形。 -/
theorem concl4_fixed : HasNontrivialTiling 1 2 m n ↔
    FormOE m n ∨ FormEE m n ∨ FormOE n m ∨ FormEE n m := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := domino_bounds h
    by_cases hm : 2 ∣ m <;> by_cases hn : 2 ∣ n
    · rcases sec3_5_even h hm hn with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl (sec3_5_odd (hnt_transpose h) hn hm)))
    · exact Or.inl (sec3_5_odd h hm hn)
    · exfalso
      rcases two_dvd_mul h1 with h | h
      · exact hm h
      · exact hn h
  · rintro (h | h | h | h)
    · exact table2 h
    · exact table1 h
    · exact hnt_transpose (table2 h)
    · exact hnt_transpose (table1 h)

/-- **結論四と (五) の結論 2 は、原文どおりでは成り立たない**: `8×6` は貫通線のない長方形だが、
`(2x+1) × 2y` (`x ≥ 2`, `y ≥ 3`) の形でも `2x × 2y` (`x ≥ 3`, `y ≥ 4`) の形でもない。 -/
theorem concl4_literal_counterexample :
    HasNontrivialTiling 1 2 8 6 ∧ ¬(FormOE 8 6 ∨ FormEE 8 6) := by
  refine ⟨hnt_transpose hnt_6_8, ?_⟩
  rintro (⟨x, y, hx, hy, h1, h2⟩ | ⟨x, y, hx, hy, h1, h2⟩) <;> omega

/-! ## 文献の分析表と研究の動機に書かれた主張 (`1×2`) -/

/-- Graham の結果として引かれた主張: `2×n`, `3×n`, `4×n` (と `1×n`) では、貫通線のない長方形は
敷き詰められない。 -/
theorem no_small_width (h : HasNontrivialTiling 1 2 m n) : 5 ≤ m := (domino_bounds h).2.1

/-- Graham の拡大として引かれた主張: `m × n` が貫通線のない長方形なら `(m+4) × (n+4)` もそうである。 -/
theorem graham_plus_four (h : HasNontrivialTiling 1 2 m n) :
    HasNontrivialTiling 1 2 (m + 4) (n + 4) := by
  have h1 := (thm3 (thm3 h).1).1
  have h2 := (thm3 (thm3 h1).2).2
  exact h2

/-- Golomb と Jewett の数え方として引かれた主張: `6×6` では、どの分割線も少なくとも 2 個の
ブロックに遮られなければならない (補題 1 の `m = n = 6` の場合)。分割線は縦横 10 本、ブロックは 18 個。
これは背理法の途中の主張で、仮定を満たす敷き詰めは、実際にはない (`not_six_six`)。 -/
theorem six_six_count (hT : IsTiling 1 2 6 6 T) (hF : FaultFree 1 2 6 6 T) :
    (∀ i, 1 ≤ i → i ≤ 5 → 2 ≤ P T i) ∧ (∀ j, 1 ≤ j → j ≤ 5 → 2 ≤ Q T j) ∧ T.card = 18 := by
  obtain ⟨h1, h2⟩ := lemma1 hT hF (by decide) (by decide)
  refine ⟨fun i hi hi' => (h1 i hi (by omega)).2, fun j hj hj' => (h2 j hj (by omega)).2, ?_⟩
  have := two_mul_card hT; omega

end Twsf
