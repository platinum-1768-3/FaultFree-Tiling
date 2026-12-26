import BrickFaultFree.BaseD

/-!
# 場合 II: `a ∣ m`, `b ∣ n` の盤面 (`2 ≤ a < b`)

基本形 E は `(2ab + a + a s) × (2ab + b)` の盤面の敷き詰め (`s ≥ 0`)。
`B` (回していないブロック、横 `b`・縦 `a`) を格子に並べ、その一部を `A` (回したブロック) で埋め直した形で、
`c = a b`、`m = 2c + a + a s` として、(行の範囲) × (列の範囲) で書くと:

* Q1: A `[a, c+a) × [0, c)`
* Q2: A `[c+a, 2c+a-b) × [b, c+b)`
* Q3: B `[2c+a-b, m-b) × [b, c+b)` (`s = 0` なら空)
* Q4: A `[m-b, m) × [b, c+b)`
* Q5: A `[0, c) × [c, 2c)`
* Q6: A `[c, 2c) × [c+b, 2c+b)`
* Q7: B `[0, a) × [0, c)`
* Q8: B `[0, c) × [2c, 2c+b)`
* Q9: B `[c+a, m) × [0, b)`
* Q10: B `[2c, m) × [c+b, 2c+b)`
* Q11: B `[c, c+a) × [c, c+b)` (中央の 1 枚)

ここから `widenTimes_spec` で横を `b` ずつ `t` 回広げる。
-/

namespace BrickFaultFree

variable {a b c : ℕ}

/-- 基本形 E。`c` には `a * b` を入れて使う。 -/
def baseE (a b c s : ℕ) : Finset Brick :=
  fill a b true a 0 a b ∪
    (fill a b true (c + a) b (a - 1) b ∪ fill a b false (2 * c + a - b) b s a ∪
      fill a b true (2 * c + a + a * s - b) b 1 b) ∪
    fill a b true 0 c a b ∪ fill a b true c (c + b) a b ∪ fill a b false 0 0 1 a ∪
    fill a b false 0 (2 * c) b 1 ∪ fill a b false (c + a) 0 (b + s) 1 ∪
    fill a b false (2 * c) (c + b) (1 + s) a ∪ fill a b false c c 1 1

/-- E は敷き詰めである。 -/
theorem baseE_isTiling (ha2 : 2 ≤ a) (hlt : a < b) (hc : c = a * b) (s : ℕ) :
    IsTiling a b (2 * c + a + a * s) (2 * c + b) (baseE a b c s) := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have e2 : c - b = b * (a - 1) := by rw [Nat.mul_sub_one, ← hba]
  have e7 : c + a * s = a * (b + s) := by rw [Nat.mul_add, ← hc]
  have e8 : a + a * s = a * (1 + s) := by ring
  unfold baseE
  generalize hw : a * s = w at *
  have t1 : Tiles a b (rect a 0 c c) (fill a b true a 0 a b) := tiles_fillA ha hb hba hc
  have t21 : Tiles a b (rect (c + a) b (c - b) c) (fill a b true (c + a) b (a - 1) b) :=
    tiles_fillA ha hb e2 hc
  have t22 : Tiles a b (rect (c + a + (c - b)) b w c) (fill a b false (2 * c + a - b) b s a) := by
    rw [show c + a + (c - b) = 2 * c + a - b by omega]; exact tiles_fillB ha hb hw.symm hba
  have t23 : Tiles a b (rect (c + a + (c - b + w)) b b c)
      (fill a b true (2 * c + a + w - b) b 1 b) := by
    rw [show c + a + (c - b + w) = 2 * c + a + w - b by omega]
    exact tiles_fillA ha hb (by omega) hc
  have t2 := (t21.vjoin t22 rfl).vjoin t23 (show c + w = c - b + w + b by omega)
  have t3 : Tiles a b (rect 0 c c c) (fill a b true 0 c a b) := tiles_fillA ha hb hba hc
  have t4 : Tiles a b (rect c (c + b) c c) (fill a b true c (c + b) a b) :=
    tiles_fillA ha hb hba hc
  have t5 : Tiles a b (rect 0 0 a c) (fill a b false 0 0 1 a) :=
    tiles_fillB ha hb (by omega) hba
  have t6 : Tiles a b (rect 0 (2 * c) c b) (fill a b false 0 (2 * c) b 1) :=
    tiles_fillB ha hb hc (by omega)
  have t7 : Tiles a b (rect (c + a) 0 (c + w) b) (fill a b false (c + a) 0 (b + s) 1) :=
    tiles_fillB ha hb e7 (by omega)
  have t8 : Tiles a b (rect (2 * c) (c + b) (a + w) c) (fill a b false (2 * c) (c + b) (1 + s) a) :=
    tiles_fillB ha hb e8 hba
  have t9 : Tiles a b (rect c c a b) (fill a b false c c 1 1) :=
    tiles_fillB ha hb (by omega) (by omega)
  clear t21 t22 t23 e2 e7 e8 hw hba hc
  have u2 := t1.union t2 (by rect_disjoint)
  have u3 := u2.union t3 (by rect_disjoint)
  have u4 := u3.union t4 (by rect_disjoint)
  have u5 := u4.union t5 (by rect_disjoint)
  have u6 := u5.union t6 (by rect_disjoint)
  have u7 := u6.union t7 (by rect_disjoint)
  have u8 := u7.union t8 (by rect_disjoint)
  have u9 := u8.union t9 (by rect_disjoint)
  rw [isTiling_iff_tiles]
  apply u9.congr
  ext ⟨i, j⟩
  simp only [Finset.mem_union, mem_board, mem_rect]
  omega

/-- `β` が基本形 E の部分のどれかに入っていれば、E に入っている。 -/
local macro "in_baseE" : tactic =>
  `(tactic| (simp only [baseE, Finset.mem_union, or_assoc]
             repeat first | assumption | (left; assumption) | right))

/-- E の縦線はどれもまたがれる。 -/
theorem baseE_crossesV (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (s : ℕ) :
    ∀ k, 0 < k → k < 2 * c + b → ∃ β ∈ baseE a b c s, β.CrossesV a b k := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have hndvd : ¬ a ∣ b := not_dvd_of_coprime_of_two_le hab ha2
  have hac : a ∣ c := ⟨b, hc⟩
  have hbc : b ∣ c := ⟨a, hba⟩
  have hncb : ¬ a ∣ (c - b) := by
    intro h
    apply hndvd
    have e : b = c - (c - b) := by omega
    rw [e]; exact Nat.dvd_sub hac h
  intro k hk0 hk
  by_cases hd : b ∣ k
  · by_cases h1 : k < c
    · have hnd : ¬ a ∣ (k - 0) := fun hd' =>
        no_common_multiple hab (by omega) (by omega) hd' hd
      obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := a) (x := 0) (p := a) (q := b) (k := k)
        ha hk0 (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩
    by_cases h2 : k = c
    · have hnd : ¬ a ∣ (k - b) := by rw [h2]; exact hncb
      obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := 2 * c + a + a * s - b) (x := b) (p := 1)
        (q := b) (k := k) Nat.one_pos (by omega) (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩
    by_cases h3 : k < 2 * c
    · have hnd : ¬ a ∣ (k - c) := fun hd' =>
        no_common_multiple hab (by omega) (by omega) hd' (Nat.dvd_sub hd hbc)
      obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := 0) (x := c) (p := a) (q := b) (k := k)
        ha (by omega) (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩
    by_cases h4 : k = 2 * c
    · have hnd : ¬ a ∣ (k - (c + b)) := by
        have e : k - (c + b) = c - b := by omega
        rw [e]; exact hncb
      obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := c) (x := c + b) (p := a) (q := b)
        (k := k) ha (by omega) (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩
    · exfalso
      have h5 : b ∣ (k - 2 * c) := Nat.dvd_sub hd (Dvd.dvd.mul_left hbc 2)
      exact absurd (Nat.le_of_dvd (by omega) h5) (by omega)
  · have hkc : k ≠ c := fun h => hd (h ▸ hbc)
    by_cases h1 : k < c
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := 0) (x := 0) (p := 1) (q := a) (k := k)
        Nat.one_pos hk0 (by omega) (by simpa using hd)
      exact ⟨β, by in_baseE, hx⟩
    by_cases h2 : k < c + b
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := c) (x := c) (p := 1) (q := 1) (k := k)
        Nat.one_pos (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseE, hx⟩
    · have hkcb : k ≠ c + b := fun h => hd (h ▸ Nat.dvd_add hbc (dvd_refl b))
      have hnd : ¬ b ∣ (k - (c + b)) := by
        intro hd'
        apply hd
        have e : k = (k - (c + b)) + (c + b) := by omega
        rw [e]; exact Nat.dvd_add hd' (Nat.dvd_add hbc (dvd_refl b))
      obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := 2 * c) (x := c + b) (p := 1 + s) (q := a)
        (k := k) (by omega) (by omega) (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩

/-- E の横線はどれもまたがれる。 -/
theorem baseE_crossesH (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (s : ℕ) :
    ∀ k, 0 < k → k < 2 * c + a + a * s → ∃ β ∈ baseE a b c s, β.CrossesH a b k := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have hndvd : ¬ a ∣ b := not_dvd_of_coprime_of_two_le hab ha2
  have hac : a ∣ c := ⟨b, hc⟩
  have hbc : b ∣ c := ⟨a, hba⟩
  have hnca : ¬ b ∣ (c - a) := by
    intro h
    apply not_dvd_of_between ha hlt
    have e : a = c - (c - a) := by omega
    rw [e]; exact Nat.dvd_sub hbc h
  have e7 : a * (b + s) = c + a * s := by rw [Nat.mul_add, ← hc]
  intro k hk0 hk
  by_cases hd : a ∣ k
  · by_cases h1 : k < c
    · have hnd : ¬ b ∣ (k - 0) := fun hd' =>
        no_common_multiple hab (by omega) (by omega) hd hd'
      obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := 0) (x := c) (p := a) (q := b) (k := k)
        hb hk0 (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩
    by_cases h2 : k = c
    · have hnd : ¬ b ∣ (k - a) := by rw [h2]; exact hnca
      obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := a) (x := 0) (p := a) (q := b)
        (k := k) hb (by omega) (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩
    by_cases h3 : k < 2 * c
    · have hnd : ¬ b ∣ (k - c) := fun hd' =>
        no_common_multiple hab (by omega) (by omega) (Nat.dvd_sub hd hac) hd'
      obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := c) (x := c + b) (p := a) (q := b)
        (k := k) hb (by omega) (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩
    -- 2c ≤ k で a ∣ k なら、Q3 か、高さがブロック一枚分の Q4 がまたぐ
    by_cases h4 : k < 2 * c + a + a * s - b
    · have hnd : ¬ a ∣ (k - (2 * c + a - b)) := by
        intro h
        apply hndvd
        have h5 : a ∣ 2 * c + a := Nat.dvd_add (Dvd.dvd.mul_left hac 2) (dvd_refl a)
        have e : b = (k - (2 * c + a - b)) - (k - (2 * c + a)) ∨
            b = (k - (2 * c + a - b)) + (2 * c + a - k) := by omega
        rcases e with e | e
        · rw [e]; exact Nat.dvd_sub h (Nat.dvd_sub hd h5)
        · rw [e]; exact Nat.dvd_add h (Nat.dvd_sub h5 hd)
      obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := 2 * c + a - b) (x := b) (p := s) (q := a)
        (k := k) ha (by omega) (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩
    · have hne : k ≠ 2 * c + a + a * s - b := by
        intro h
        apply hndvd
        have e : b = 2 * c + a + a * s - k := by omega
        rw [e]
        exact Nat.dvd_sub (Nat.dvd_add (Nat.dvd_add (Dvd.dvd.mul_left hac 2) (dvd_refl a))
          (dvd_mul_right a s)) hd
      obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := 2 * c + a + a * s - b) (x := b) (p := 1)
        (q := b) (k := k) hb (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseE, hx⟩
  · have hkc : k ≠ c := fun h => hd (h ▸ hac)
    by_cases h1 : k < c
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := 0) (x := 2 * c) (p := b) (q := 1)
        (k := k) Nat.one_pos hk0 (by omega) (by simpa using hd)
      exact ⟨β, by in_baseE, hx⟩
    by_cases h2 : k < c + a
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := c) (x := c) (p := 1) (q := 1) (k := k)
        Nat.one_pos (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseE, hx⟩
    · have hkca : k ≠ c + a := fun h => hd (h ▸ Nat.dvd_add hac (dvd_refl a))
      have hnd : ¬ a ∣ (k - (c + a)) := by
        intro hd'
        apply hd
        have e : k = (k - (c + a)) + (c + a) := by omega
        rw [e]; exact Nat.dvd_add hd' (Nat.dvd_add hac (dvd_refl a))
      obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := c + a) (x := 0) (p := b + s) (q := 1)
        (k := k) Nat.one_pos (by omega) (by omega) hnd
      exact ⟨β, by in_baseE, hx⟩

theorem baseE_faultFree (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (s : ℕ) :
    FaultFree a b (2 * c + a + a * s) (2 * c + b) (baseE a b c s) :=
  ⟨baseE_crossesV ha2 hlt hab hc s, baseE_crossesH ha2 hlt hab hc s⟩

/-- E の右端の `A` の柱 (Q6 の右端の列)。 -/
theorem baseE_right_stack (hlt : a < b) (hc : c = a * b) (s : ℕ) :
    fill a b true c (2 * c + b - a) a 1 ⊆ baseE a b c s := by
  have e : a * (b - 1) = c - a := by rw [Nat.mul_sub_one, ← hc]
  have hac : a ≤ c := by rw [hc]; exact Nat.le_mul_of_pos_right a (by omega)
  intro β hβ
  have : β ∈ fill a b true c (c + b) a b :=
    fillA_subset_fillA (a := a) (b := b) 0 (b - 1) (by omega) (by omega) (by omega) (by omega) hβ
  in_baseE

/-- **場合 II**。`2 ≤ a < b`、`a`, `b` は互いに素のとき、
`a (2b + 1 + s) × b (2a + 1 + t)` の盤面には切れ目のない敷き詰めがある。 -/
theorem hasFaultFreeTiling_caseII (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    (s t : ℕ) : HasFaultFreeTiling a b (a * (2 * b + 1 + s)) (b * (2 * a + 1 + t)) := by
  have hb : 0 < b := by omega
  have e1 : a * (2 * b + 1 + s) = 2 * (a * b) + a + a * s := by ring
  have e2 : b * (2 * a + 1 + t) = 2 * (a * b) + b + b * t := by ring
  have e3 : a * (1 + s) = a + a * s := by ring
  rw [e1, e2]
  have h := widenTimes_spec (by omega) hb hab hlt (r := a * b) (r' := b)
    (q' := 1 + s) (baseE_isTiling ha2 hlt rfl s) (baseE_faultFree ha2 hlt hab rfl s)
    (baseE_right_stack hlt rfl s) (by omega) rfl (by omega) (Or.inl hb) t
  exact ⟨_, h.1, h.2.1⟩

end BrickFaultFree
