import BrickFaultFree.Surgery

/-!
# 基本形 D: `k ab × (ab + a + b + a s)` の切れ目のない敷き詰め (`2 ≤ a < b`, `k ≥ 3`, `s ≥ 0`)

11 個の長方形に分け、それぞれを同じ向きのブロックで格子状に埋める。
`c = a b`、`n₀ = c + a + b + a s`、`A` = 回したブロック (横 `a`・縦 `b`)、
`B` = 回していないブロック (横 `b`・縦 `a`) として、(行の範囲) × (列の範囲) で書くと:

* P1: A `[0, c) × [0, a)`
* P2: B `[0, c) × [a, a+b)`
* P3: A `[0, b) × [a+b, n₀)`
* P4: B `[b, b+c) × [a+b, a+c)`
* P5: A `[b, b+c) × [a+c, n₀-b)` (`s = 0` なら空)
* P6: B `[b, b+c) × [n₀-b, n₀)`
* P7: B `[c, kc) × [0, b)`
* P8: A `[c, c+b) × [b, a+b)`
* P9: B `[c+b, (k-1)c+b) × [b, b+c)`
* P10: A `[c+b, (k-1)c+b) × [b+c, n₀)`
* P11: A `[(k-1)c+b, kc) × [b, n₀)`
-/

namespace BrickFaultFree

variable {a b c : ℕ}

/-- 基本形 D。`c` には `a * b` を入れて使う。 -/
def baseD (a b c k s : ℕ) : Finset Brick :=
  fill a b true 0 0 a 1 ∪ fill a b false 0 a b 1 ∪ fill a b true 0 (a + b) 1 (b + s) ∪
    (fill a b false b (a + b) b (a - 1) ∪ fill a b true b (a + c) a s ∪
      fill a b false b (a + c + a * s) b 1) ∪ fill a b false c 0 ((k - 1) * b) 1 ∪
    fill a b true c b 1 1 ∪ fill a b false (c + b) b ((k - 2) * b) a ∪
    fill a b true (c + b) (b + c) ((k - 2) * a) (s + 1) ∪
    fill a b true ((k - 1) * c + b) b (a - 1) (b + 1 + s)

/-- 領域の交わりのなさを、マスの座標の不等式に直して示す。 -/
scoped macro "rect_disjoint" : tactic =>
  `(tactic| (rw [Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2;
             simp only [Finset.mem_union, mem_rect] at h1 h2; omega))

theorem not_dvd_of_coprime_of_two_le (hab : Nat.Coprime a b) (ha2 : 2 ≤ a) : ¬ a ∣ b := by
  intro h
  have := Nat.Coprime.eq_one_of_dvd hab h
  omega

/-- `k ≥ 3` のとき、`k c`, `(k - 1) c`, `(k - 2) c` を一つの数 `u = (k - 3) c` で表す。 -/
theorem mul_eq_of_three_le {k : ℕ} (hk : 3 ≤ k) (c : ℕ) :
    ∃ u, u = (k - 3) * c ∧ k * c = 3 * c + u ∧ (k - 1) * c = 2 * c + u ∧ (k - 2) * c = c + u := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]; ring
  · rw [show 3 + j - 1 = 2 + j by omega, Nat.add_sub_cancel_left]; ring
  · rw [show 3 + j - 2 = 1 + j by omega, Nat.add_sub_cancel_left]; ring

/-- D は敷き詰めである。 -/
theorem baseD_isTiling (ha2 : 2 ≤ a) (hlt : a < b) (hc : c = a * b) {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    IsTiling a b (k * c) (c + a + b + a * s) (baseD a b c k s) := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have e4 : c - b = b * (a - 1) := by rw [Nat.mul_sub_one, ← hba]
  have e3 : c + a * s = a * (b + s) := by rw [Nat.mul_add, ← hc]
  have e10 : a + a * s = a * (s + 1) := by ring
  have e11 : c + a + a * s = a * (b + 1 + s) := by rw [hc]; ring
  obtain ⟨u, -, ek, ek1, ek2⟩ := mul_eq_of_three_le hk c
  have e7 : 2 * c + u = a * ((k - 1) * b) := by rw [← ek1, hc]; ring
  have e9 : c + u = a * ((k - 2) * b) := by rw [← ek2, hc]; ring
  have e10' : c + u = b * ((k - 2) * a) := by rw [← ek2, hc]; ring
  unfold baseD
  rw [ek, ek1]
  generalize hw : a * s = w at *
  have t1 : Tiles a b (rect 0 0 c a) (fill a b true 0 0 a 1) := tiles_fillA ha hb hba (by omega)
  have t2 : Tiles a b (rect 0 a c b) (fill a b false 0 a b 1) := tiles_fillB ha hb hc (by omega)
  have t3 : Tiles a b (rect 0 (a + b) b (c + w)) (fill a b true 0 (a + b) 1 (b + s)) :=
    tiles_fillA ha hb (by omega) e3
  have t4 : Tiles a b (rect b (a + b) c (c - b)) (fill a b false b (a + b) b (a - 1)) :=
    tiles_fillB ha hb hc e4
  have t5 : Tiles a b (rect b (a + b + (c - b)) c w) (fill a b true b (a + c) a s) := by
    rw [show a + b + (c - b) = a + c by omega]; exact tiles_fillA ha hb hba hw.symm
  have t6 : Tiles a b (rect b (a + b + (c - b + w)) c b) (fill a b false b (a + c + w) b 1) := by
    rw [show a + b + (c - b + w) = a + c + w by omega]; exact tiles_fillB ha hb hc (by omega)
  have t456 := (t4.hjoin t5 rfl).hjoin t6 (show c + w = c - b + w + b by omega)
  have t7 : Tiles a b (rect c 0 (2 * c + u) b) (fill a b false c 0 ((k - 1) * b) 1) :=
    tiles_fillB ha hb e7 (by omega)
  have t8 : Tiles a b (rect c b b a) (fill a b true c b 1 1) :=
    tiles_fillA ha hb (by omega) (by omega)
  have t9 : Tiles a b (rect (c + b) b (c + u) c) (fill a b false (c + b) b ((k - 2) * b) a) :=
    tiles_fillB ha hb e9 hba
  have t10 : Tiles a b (rect (c + b) (b + c) (c + u) (a + w))
      (fill a b true (c + b) (b + c) ((k - 2) * a) (s + 1)) := tiles_fillA ha hb e10' e10
  have t11 : Tiles a b (rect (2 * c + u + b) b (c - b) (c + a + w))
      (fill a b true (2 * c + u + b) b (a - 1) (b + 1 + s)) := tiles_fillA ha hb e4 e11
  clear t4 t5 t6 e3 e4 e7 e9 e10 e10' e11 ek ek1 ek2 hw hba hc hk
  have u2 := t1.union t2 (by rect_disjoint)
  have u3 := u2.union t3 (by rect_disjoint)
  have u4 := u3.union t456 (by rect_disjoint)
  have u5 := u4.union t7 (by rect_disjoint)
  have u6 := u5.union t8 (by rect_disjoint)
  have u7 := u6.union t9 (by rect_disjoint)
  have u8 := u7.union t10 (by rect_disjoint)
  have u9 := u8.union t11 (by rect_disjoint)
  rw [isTiling_iff_tiles]
  apply u9.congr
  ext ⟨i, j⟩
  simp only [Finset.mem_union, mem_board, mem_rect]
  omega

/-- `β` が基本形 D の部分のどれかに入っていれば、D に入っている。 -/
scoped macro "in_baseD" : tactic =>
  `(tactic| (simp only [baseD, Finset.mem_union, or_assoc]
             repeat first | assumption | (left; assumption) | right))

/-- D の縦線はどれもまたがれる。 -/
theorem baseD_crossesV (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    ∀ l, 0 < l → l < c + a + b + a * s → ∃ β ∈ baseD a b c k s, β.CrossesV a b l := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have e4 : c - b = b * (a - 1) := by rw [Nat.mul_sub_one, ← hba]
  have e3 : c + a * s = a * (b + s) := by rw [Nat.mul_add, ← hc]
  obtain ⟨u, hu, ek, ek1, ek2⟩ := mul_eq_of_three_le hk c
  have e7 : 2 * c + u = a * ((k - 1) * b) := by rw [← ek1, hc]; ring
  have e9 : c + u = a * ((k - 2) * b) := by rw [← ek2, hc]; ring
  have e10' : c + u = b * ((k - 2) * a) := by rw [← ek2, hc]; ring
  have hndvd : ¬ a ∣ b := not_dvd_of_coprime_of_two_le hab ha2
  have hac : a ∣ c := ⟨b, hc⟩
  have hbc : b ∣ c := ⟨a, hba⟩
  have hbc1 : b ∣ (k - 1) * c := Dvd.dvd.mul_left hbc _
  have hac1 : a ∣ (k - 1) * c := Dvd.dvd.mul_left hac _
  have hncb : ¬ a ∣ (c - b) := by
    intro h
    apply hndvd
    have e : b = c - (c - b) := by omega
    rw [e]; exact Nat.dvd_sub hac h
  have hkb : 0 < (k - 1) * b := Nat.mul_pos (by omega) hb
  have hkb2 : 0 < (k - 2) * b := Nat.mul_pos (by omega) hb
  intro l hl0 hl
  by_cases h1 : l < a
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := 0) (x := 0) (p := a) (q := 1) (k := l)
      ha hl0 (by omega) (not_dvd_of_between (by omega) (by omega))
    exact ⟨β, by in_baseD, hx⟩
  by_cases h2 : l = a
  · obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := c) (x := 0) (p := (k - 1) * b) (q := 1)
      (k := l) hkb hl0 (by omega) (not_dvd_of_between (by omega) (by omega))
    exact ⟨β, by in_baseD, hx⟩
  by_cases h3 : l < a + b
  · obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := 0) (x := a) (p := b) (q := 1) (k := l)
      hb (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
    exact ⟨β, by in_baseD, hx⟩
  by_cases h4 : l = a + b
  · obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := c + b) (x := b) (p := (k - 2) * b) (q := a)
      (k := l) hkb2 (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
    exact ⟨β, by in_baseD, hx⟩
  by_cases hd : a ∣ (l - (a + b))
  swap
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := 0) (x := a + b) (p := 1) (q := b + s)
      (k := l) Nat.one_pos (by omega) (by omega) hd
    exact ⟨β, by in_baseD, hx⟩
  -- a ∣ d なら、線 l は P4, P5, P6 の境目に当たらず、P4, P5, P6 のどれかがまたぐ
  have hnd : ¬ a ∣ (l + b - (a + c) - b) ∨ l < a + c := by
    by_cases h : l < a + c
    · exact Or.inr h
    · refine Or.inl fun h' => hncb ?_
      have e : c - b = (l - (a + b)) - (l + b - (a + c) - b) := by omega
      rw [e]; exact Nat.dvd_sub hd h'
  by_cases h5 : l < a + c
  · have hnd' : ¬ b ∣ (l - (a + b)) := fun hd' =>
      no_common_multiple hab (by omega) (by omega) hd hd'
    obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := b) (x := a + b) (p := b) (q := a - 1)
      (k := l) hb (by omega) (by omega) hnd'
    exact ⟨β, by in_baseD, hx⟩
  have hnd' : ¬ a ∣ (l - (a + c)) := by
    have e : l - (a + c) = l + b - (a + c) - b := by omega
    rw [e]; exact hnd.resolve_right h5
  have hne1 : l ≠ a + c := fun h => hnd' (by rw [h]; simp)
  by_cases h6 : l < a + c + a * s
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := b) (x := a + c) (p := a) (q := s)
      (k := l) ha (by omega) (by omega) hnd'
    exact ⟨β, by in_baseD, hx⟩
  have hne2 : l ≠ a + c + a * s := fun h => hnd' (by rw [h, Nat.add_sub_cancel_left]; simp)
  obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := b) (x := a + c + a * s) (p := b) (q := 1)
    (k := l) hb (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
  exact ⟨β, by in_baseD, hx⟩

/-- D の横線はどれもまたがれる。 -/
theorem baseD_crossesH (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    ∀ l, 0 < l → l < k * c → ∃ β ∈ baseD a b c k s, β.CrossesH a b l := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have e4 : c - b = b * (a - 1) := by rw [Nat.mul_sub_one, ← hba]
  have e3 : c + a * s = a * (b + s) := by rw [Nat.mul_add, ← hc]
  obtain ⟨u, hu, ek, ek1, ek2⟩ := mul_eq_of_three_le hk c
  have e7 : 2 * c + u = a * ((k - 1) * b) := by rw [← ek1, hc]; ring
  have e9 : c + u = a * ((k - 2) * b) := by rw [← ek2, hc]; ring
  have e10' : c + u = b * ((k - 2) * a) := by rw [← ek2, hc]; ring
  have hndvd : ¬ a ∣ b := not_dvd_of_coprime_of_two_le hab ha2
  have hac : a ∣ c := ⟨b, hc⟩
  have hbc : b ∣ c := ⟨a, hba⟩
  have hbc1 : b ∣ (k - 1) * c := Dvd.dvd.mul_left hbc _
  have hac1 : a ∣ (k - 1) * c := Dvd.dvd.mul_left hac _
  have hncb : ¬ a ∣ (c - b) := by
    intro h
    apply hndvd
    have e : b = c - (c - b) := by omega
    rw [e]; exact Nat.dvd_sub hac h
  have hkb : 0 < (k - 1) * b := Nat.mul_pos (by omega) hb
  have hkb2 : 0 < (k - 2) * b := Nat.mul_pos (by omega) hb
  intro l hl0 hl
  by_cases h1 : l < c
  · by_cases hd : b ∣ (l - 0)
    · have hnd : ¬ a ∣ (l - 0) := fun hd' =>
        no_common_multiple hab (by omega) (by omega) hd' hd
      obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := 0) (x := a) (p := b) (q := 1) (k := l)
        Nat.one_pos hl0 (by omega) hnd
      exact ⟨β, by in_baseD, hx⟩
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := 0) (x := 0) (p := a) (q := 1) (k := l)
        Nat.one_pos hl0 (by omega) hd
      exact ⟨β, by in_baseD, hx⟩
  by_cases h2 : l = c
  · have hnd : ¬ a ∣ (l - b) := by rw [h2]; exact hncb
    obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := b) (x := a + c + a * s) (p := b) (q := 1)
      (k := l) Nat.one_pos (by omega) (by omega) hnd
    exact ⟨β, by in_baseD, hx⟩
  by_cases hd : a ∣ (l - c)
  swap
  · obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := c) (x := 0) (p := (k - 1) * b) (q := 1)
      (k := l) Nat.one_pos (by omega) (by omega) hd
    exact ⟨β, by in_baseD, hx⟩
  have hdl : a ∣ l := by
    have e : l = (l - c) + c := by omega
    rw [e]; exact Nat.dvd_add hd hac
  by_cases h3 : l < c + b
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := c) (x := b) (p := 1) (q := 1) (k := l)
      Nat.one_pos (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
    exact ⟨β, by in_baseD, hx⟩
  -- P9 の上端 c + b からの距離は a で割り切れない
  have hnd9 : ¬ a ∣ (l - (c + b)) := by
    intro h
    apply hndvd
    have e : b = (l - c) - (l - (c + b)) := by omega
    rw [e]; exact Nat.dvd_sub hd h
  have hne3 : l ≠ c + b := fun h => hnd9 (by rw [h]; simp)
  by_cases h5 : l < (k - 1) * c + b
  · obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := c + b) (x := b) (p := (k - 2) * b) (q := a)
      (k := l) ha (by omega) (by omega) hnd9
    exact ⟨β, by in_baseD, hx⟩
  · have hd2 : a ∣ (l - (k - 1) * c) := Nat.dvd_sub hdl hac1
    have hnd2 : ¬ b ∣ (l - (k - 1) * c) := fun hd' =>
      no_common_multiple hab (by omega) (by omega) hd2 hd'
    have hnd : ¬ b ∣ (l - ((k - 1) * c + b)) := by
      intro h
      apply hnd2
      have e : l - (k - 1) * c = (l - ((k - 1) * c + b)) + b := by omega
      rw [e]; exact Nat.dvd_add h (dvd_refl b)
    have hne4 : l ≠ (k - 1) * c + b := fun h => hnd (by rw [h]; simp)
    obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := (k - 1) * c + b) (x := b) (p := a - 1)
      (q := b + 1 + s) (k := l) (by omega) (by omega) (by omega) hnd
    exact ⟨β, by in_baseD, hx⟩

theorem baseD_faultFree (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    FaultFree a b (k * c) (c + a + b + a * s) (baseD a b c k s) :=
  ⟨baseD_crossesV ha2 hlt hab hc hk s, baseD_crossesH ha2 hlt hab hc hk s⟩

/-- D の右端の、一番下の `c` 行を占める `A` の柱。 -/
theorem baseD_right_stack (ha2 : 2 ≤ a) (hc : c = a * b) {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    fill a b true ((k - 1) * c) (c + a + b + a * s - a) a 1 ⊆ baseD a b c k s := by
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  obtain ⟨u, -, ek, ek1, ek2⟩ := mul_eq_of_three_le hk c
  have e10' : c + u = b * ((k - 2) * a) := by rw [← ek2, hc]; ring
  have hpos : 0 < (k - 2) * a := Nat.mul_pos (by omega) (by omega)
  have e10 : b * ((k - 2) * a - 1) = c + u - b := by rw [Nat.mul_sub_one, ← e10']
  have e11 : a * (b + s) = c + a * s := by rw [Nat.mul_add, ← hc]
  intro β hβ
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_fillA.mp hβ
  obtain rfl : j = 0 := by omega
  cases i with
  | zero =>
    have : (⟨(k - 1) * c + b * 0, c + a + b + a * s - a + a * 0, true⟩ : Brick) ∈
        fill a b true (c + b) (b + c) ((k - 2) * a) (s + 1) :=
      mkA_mem_fill (i := (k - 2) * a - 1) (j := s) (by omega) (by omega) (by omega) (by omega)
    in_baseD
  | succ i' =>
    have : (⟨(k - 1) * c + b * (i' + 1), c + a + b + a * s - a + a * 0, true⟩ : Brick) ∈
        fill a b true ((k - 1) * c + b) b (a - 1) (b + 1 + s) :=
      mkA_mem_fill (i := i') (j := b + s) (by omega) (by omega)
        (by rw [Nat.mul_succ]; omega) (by omega)
    in_baseD

end BrickFaultFree
