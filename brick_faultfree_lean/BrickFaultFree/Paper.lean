import BrickFaultFree.General

/-!
# 論文に書いた形の補題・例・注意と、第 2 節の判定式

論文 (`../faultfree_tiling_paper/`) の主張のうち、ほかのファイルの定理と形が少し違うものや、
例・注意として書いたものを、論文の文面に合わせた形で証明する。
-/

namespace BrickFaultFree

variable {a b m n : ℕ} {T : Finset Brick}

/-! ## 第 2 節 -/

/-- 補題 2.4: 1×1 のブロックを 2 枚以上使う敷き詰めには、必ず切れ目がある。 -/
theorem one_one_has_fault (hm : 0 < m) (hn : 0 < n) (hT : IsTiling 1 1 m n T)
    (hcard : 2 ≤ T.card) : ¬ FaultFree 1 1 m n T := by
  intro hF
  obtain ⟨rfl, rfl⟩ := (hasFaultFreeTiling_one_one_iff hm hn).mp ⟨T, hT, hF⟩
  have := card_mul_area hT
  omega

/-- 注意 2.5: `a`, `b` が互いに素で `a = b` なら `a = b = 1`。 -/
theorem eq_one_of_coprime_of_eq (hab : Nat.Coprime a b) (h : a = b) : a = 1 ∧ b = 1 := by
  subst h
  exact ⟨(Nat.coprime_self a).mp hab, (Nat.coprime_self a).mp hab⟩

/-! ## 補題 4.1 (右端の柱の取り替え) の論文の形 -/

/-- **補題 4.1**。`T` は `m × n` の盤面の切れ目のない敷き詰めで、`a ∣ m`, `m > ab`, `a ∣ r`。
`T` が右端の列 `n - a ≤ j < n`、行 `r ≤ i < r + ab` に `A` 型の柱を含むとき、
(E1) 柱以外の `T` のブロックをすべて含み、(E2) 同じ行の右端に `A` 型の柱を含む、
`m × (n + b)` の盤面の切れ目のない敷き詰めがある。 -/
theorem lemma_4_1 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hlt : a < b) {r : ℕ}
    (hT : IsTiling a b m n T) (hF : FaultFree a b m n T) (hdm : a ∣ m) (hmc : a * b < m)
    (hdr : a ∣ r) (han : a ≤ n) (hS : fill a b true r (n - a) a 1 ⊆ T) :
    ∃ T', IsTiling a b m (n + b) T' ∧ FaultFree a b m (n + b) T' ∧
      (∀ β ∈ T, β ∉ fill a b true r (n - a) a 1 → β ∈ T') ∧
      fill a b true r (n + b - a) a 1 ⊆ T' := by
  -- 柱は盤面に収まるので r + ab ≤ m
  have hle : r + a * b ≤ m := by
    have hmem : (⟨r + b * (a - 1), n - a, true⟩ : Brick) ∈ fill a b true r (n - a) a 1 :=
      mkA_mem_fill (i := a - 1) (j := 0) (by omega) Nat.one_pos rfl (by omega)
    have h := (hT.inside ha hb (hS hmem)).1
    have hh : (Brick.mk (r + b * (a - 1)) (n - a) true).height a b = b := rfl
    rw [hh] at h
    have e : b * (a - 1) = a * b - b := by rw [Nat.mul_sub_one, Nat.mul_comm]
    have : b ≤ a * b := Nat.le_mul_of_pos_left b ha
    simp only at h
    omega
  obtain ⟨r', hr'⟩ := hdr
  obtain ⟨q', hq'⟩ : a ∣ m - (r + a * b) :=
    Nat.dvd_sub hdm (Nat.dvd_add ⟨r', hr'⟩ (dvd_mul_right a b))
  have hne : 0 < r' ∨ 0 < q' := by
    by_contra hno
    have h1 : r' = 0 := by omega
    have h2 : q' = 0 := by omega
    rw [h1] at hr'; rw [h2] at hq'
    simp only [Nat.mul_zero] at hr' hq'
    omega
  obtain ⟨T', h1, h2, h3, h4⟩ :=
    extend_b_full ha hb hab hlt hT hF hS han hr' (show m = r + a * b + a * q' by omega) hne
  exact ⟨T', h1, h2, h4, h3⟩

/-! ## 命題 6.3 (`a = 1`, `b ≥ 3`) の論文の形 -/

/-- **命題 6.3**。`a = 1`, `b ≥ 3` のとき、(G1) と (G2) が成り立てば、切れ目のない敷き詰めがある。 -/
theorem proposition_6_3 (hb3 : 3 ≤ b)
    (g1 : (1 ∣ m ∨ 1 ∣ n) ∧ (b ∣ m ∨ b ∣ n)) (r1 : TwoPosReps 1 b m) (r2 : TwoPosReps 1 b n) :
    HasFaultFreeTiling 1 b m n :=
  sufficiency_of_lt Nat.one_pos (by omega) (Nat.coprime_one_left b)
    ⟨g1.1, g1.2, r1, r2, fun h => by omega⟩

/-! ## 命題 6.4 (`a = 1`, `b = 2`) の論文の形 -/

/-- **命題 6.4**。`a = 1`, `b = 2` で条件 (G1)–(G3) が成り立てば、切れ目のない敷き詰めがある。 -/
theorem proposition_6_4 (h : GrahamCondition 1 2 m n) : HasFaultFreeTiling 1 2 m n := by
  rw [grahamCondition_one_two_iff] at h
  exact hasFaultFreeTiling_two h.1 h.2.1 h.2.2.1 h.2.2.2

/-! ## 第 2 節の判定式 (第 8 節の手順で使う) -/

/-- 第 2 節の式 (1): `a x ≡ l (mod b)` を満たす最小の正の整数を `x` とすると、`a x + b y = l` が
正の整数解を 2 組以上もつことは、`l > a b + a x` と同値。 -/
theorem twoPosReps_iff_least (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) {l x : ℕ}
    (hx : 0 < x) (hmod : a * x ≡ l [MOD b])
    (hmin : ∀ x', 0 < x' → a * x' ≡ l [MOD b] → x ≤ x') :
    TwoPosReps a b l ↔ a * b + a * x < l := by
  rw [twoPosReps_iff ha hb hab]
  constructor
  · rintro ⟨x', y', hx', hy', h⟩
    have h1 : a * x' ≡ l [MOD b] := by
      have e : l = a * x' + b * (y' + a) := by rw [← h]; ring
      rw [e]; simp [Nat.ModEq]
    have h2 := Nat.mul_le_mul_left a (hmin x' hx' h1)
    have h3 := Nat.mul_pos hb hy'
    omega
  · intro h
    obtain ⟨y, hy⟩ : b ∣ l - a * x := (Nat.modEq_iff_dvd' (by omega)).mp hmod
    have h1 : b * a < b * y := by rw [← hy, Nat.mul_comm b a]; omega
    have h2 : a < y := Nat.lt_of_mul_lt_mul_left h1
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_lt h2
    refine ⟨x, z + 1, hx, by omega, ?_⟩
    have e : b * (a + z + 1) = b * (z + 1) + a * b := by ring
    omega

/-! ## 例と注意に出てくる盤面 -/

/-- 例 1.3: `2x + 3y = 12` の正の整数解は `(3, 2)` だけ。 -/
theorem two_three_twelve_unique {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    2 * x + 3 * y = 12 ↔ x = 3 ∧ y = 2 := by omega

/-- 例 1.3: 2×3 ブロックで、18×11 の盤面には切れ目のない敷き詰めがある。 -/
theorem hasFaultFreeTiling_two_three_18_11 : HasFaultFreeTiling 2 3 18 11 :=
  hasFaultFreeTiling_caseI (by omega) (by omega) (by decide) (k := 3) (by omega) 0 0

/-- 例 1.3: 2×3 ブロックで、14×15 の盤面には切れ目のない敷き詰めがある。 -/
theorem hasFaultFreeTiling_two_three_14_15 : HasFaultFreeTiling 2 3 14 15 :=
  hasFaultFreeTiling_caseII (by omega) (by omega) (by decide) 0 0

/-- 例 8.1 の途中の計算: `2x ≡ 24`, `2x ≡ 16 (mod 3)` を満たす最小の正の整数は 3 と 2 で、
24 も 16 も `2x + 3y` の形に 2 通り以上に表せる。 -/
theorem two_three_24_16_calc :
    (2 * 3 ≡ 24 [MOD 3] ∧ ∀ x, 0 < x → 2 * x ≡ 24 [MOD 3] → 3 ≤ x) ∧
    (2 * 2 ≡ 16 [MOD 3] ∧ ∀ x, 0 < x → 2 * x ≡ 16 [MOD 3] → 2 ≤ x) ∧
    TwoPosReps 2 3 24 ∧ TwoPosReps 2 3 16 := by
  have h1 : 2 * 3 ≡ 24 [MOD 3] ∧ ∀ x, 0 < x → 2 * x ≡ 24 [MOD 3] → 3 ≤ x :=
    ⟨by decide, fun x hx h => by unfold Nat.ModEq at h; omega⟩
  have h2 : 2 * 2 ≡ 16 [MOD 3] ∧ ∀ x, 0 < x → 2 * x ≡ 16 [MOD 3] → 2 ≤ x :=
    ⟨by decide, fun x hx h => by unfold Nat.ModEq at h; omega⟩
  exact ⟨h1, h2,
    (twoPosReps_iff_least (by decide) (by decide) (by decide) (by decide) h1.1 h1.2).mpr (by decide),
    (twoPosReps_iff_least (by decide) (by decide) (by decide) (by decide) h2.1 h2.2).mpr (by decide)⟩

/-- 例 8.1 の手順 2: 2×3 ブロックと 24×16 の盤面は Graham の条件を満たす。 -/
theorem grahamCondition_two_three_24_16 : GrahamCondition 2 3 24 16 :=
  ⟨by decide, by decide, two_three_24_16_calc.2.2.1, two_three_24_16_calc.2.2.2, by omega⟩

/-- 例 8.1 の手順 3 の盤面 24×13 に、2×3 ブロックによる切れ目のない敷き詰めがある。 -/
theorem hasFaultFreeTiling_two_three_24_13 : HasFaultFreeTiling 2 3 24 13 :=
  hasFaultFreeTiling_caseI (by omega) (by omega) (by decide) (k := 4) (by omega) 1 0

/-- 図 8 と例 8.1: 2×3 ブロック 64 枚による、24×16 の盤面の切れ目のない敷き詰めがある。 -/
theorem exists_two_three_24_16 :
    ∃ T : Finset Brick, IsTiling 2 3 24 16 T ∧ FaultFree 2 3 24 16 T ∧ T.card = 64 := by
  obtain ⟨T, hT, hF⟩ : HasFaultFreeTiling 2 3 24 16 :=
    hasFaultFreeTiling_caseI (by omega) (by omega) (by decide) (k := 4) (by omega) 1 1
  have := card_mul_area hT
  exact ⟨T, hT, hF, by omega⟩

/-- 図 8 と例 8.1: 4×6 ブロック 64 枚による、48×32 の盤面の切れ目のない敷き詰めがある。
2×3 ブロックによる 24×16 の盤面の敷き詰めを 2 倍に拡大したもの。 -/
theorem exists_four_six_48_32 :
    ∃ T : Finset Brick, IsTiling 4 6 48 32 T ∧ FaultFree 4 6 48 32 T ∧ T.card = 64 := by
  obtain ⟨T₀, hT₀, hF₀, -⟩ := exists_two_three_24_16
  obtain ⟨T, hT, hF⟩ : HasFaultFreeTiling 4 6 48 32 :=
    (hasFaultFreeTiling_scale_iff (a := 2) (b := 3) (d := 2) (m := 24) (n := 16)
      (by omega) (by omega) (by omega) (by omega) (by omega)).mpr ⟨T₀, hT₀, hF₀⟩
  have := card_mul_area hT
  exact ⟨T, hT, hF, by omega⟩

/-- 表 7 の注: 9×9 の盤面には、1×2 ブロックによる敷き詰め自体がない (面積が奇数)。 -/
theorem not_isTiling_one_two_nine_nine : ¬ IsTiling 1 2 9 9 T := by
  intro hT
  have := card_mul_area hT
  omega

/-- 第 1 節: 6×6 の盤面の 1×2 ブロックによる敷き詰めは 18 枚からなり、必ず切れ目がある。 -/
theorem one_two_six_six (hT : IsTiling 1 2 6 6 T) : T.card = 18 ∧ ¬ FaultFree 1 2 6 6 T := by
  have := card_mul_area hT
  exact ⟨by omega, fun hF => not_hasFaultFreeTiling_one_two_six_six ⟨T, hT, hF⟩⟩

end BrickFaultFree
