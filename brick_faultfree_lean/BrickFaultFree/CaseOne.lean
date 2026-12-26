import BrickFaultFree.BaseD

/-!
# `a = 1` の場合 (`1 × b` の棒、`b ≥ 3`)

`A` = 縦の棒 (横 1・縦 `b`)、`B` = 横の棒 (横 `b`・縦 1)。

* 基本形 F1: `3b × (2b + c)` (`1 ≤ c ≤ b - 1`)、11 個の長方形。論文ではこの `c` を `e` と書く。
* 基本形 F2: `3b × 3b` (`b ≥ 3`)、13 個の長方形。

ここから `widenTimes` で横を `b` ずつ、転置して同じ補題で縦を `b` ずつ伸ばす。
(`b = 2` の場合は `CaseTwo.lean`。このファイルの F1 (`b = 2`, `c = 1`) と `lemma_6_1` を使う。)
-/

namespace BrickFaultFree

variable {b c : ℕ}

/-! ## 基本形

どちらも 180 度回しても変わらない形にしてある。数個の格子と、それらを 180 度回した格子、中央の格子
一つからなり、切れ目がないことは、縦線と横線の前半だけを調べればわかる (`faultFree_of_rot180`)。 -/

/-- 格子を 180 度回した格子。 -/
theorem rot180_mem_fill (m n y' x' : ℕ) {ρ : Bool} {y x p q : ℕ} {β : Brick}
    (h : β ∈ fill 1 b ρ y x p q) (e₁ : y + y' + hgt 1 b ρ * p = m)
    (e₂ : x + x' + wid 1 b ρ * q = n) :
    β.rot180 1 b m n ∈ fill 1 b ρ y' x' p q := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_fill.mp h
  have h1 := mul_succ_le (h := hgt 1 b ρ) hi
  have h2 := mul_succ_le (h := wid 1 b ρ) hj
  have e3 : hgt 1 b ρ * (p - 1 - i) = hgt 1 b ρ * p - (hgt 1 b ρ * i + hgt 1 b ρ) := by
    rw [Nat.sub_sub, Nat.mul_sub, Nat.add_comm 1 i, Nat.mul_succ]
  have e4 : wid 1 b ρ * (q - 1 - j) = wid 1 b ρ * q - (wid 1 b ρ * j + wid 1 b ρ) := by
    rw [Nat.sub_sub, Nat.mul_sub, Nat.add_comm 1 j, Nat.mul_succ]
  refine mk_mem_fill (i := p - 1 - i) (j := q - 1 - j) (by omega) (by omega) ?_ ?_
  · simp only [height_mk]; omega
  · simp only [width_mk]; omega

/-- 基本形 F1: `3b × (2b + c)`。論文の表 4 の `R₁`–`R₆` と、`R₁`–`R₅` を 180 度回したもの。 -/
def baseF1 (b c : ℕ) : Finset Brick :=
  fill 1 b true 0 0 1 c ∪ fill 1 b true (b - 1) (b + c) 1 b ∪ fill 1 b false 0 c (b - 1) 2 ∪
    fill 1 b false (b - 1) c 1 1 ∪ fill 1 b false b 0 1 1 ∪ fill 1 b true b b 1 c ∪
    fill 1 b true (2 * b) (2 * b) 1 c ∪ fill 1 b true (b + 1) 0 1 b ∪
    fill 1 b false (2 * b + 1) 0 (b - 1) 2 ∪ fill 1 b false (2 * b) b 1 1 ∪
    fill 1 b false (2 * b - 1) (b + c) 1 1

theorem baseF1_isTiling (hc1 : 1 ≤ c) (hcb : c < b) :
    IsTiling 1 b (3 * b) (2 * b + c) (baseF1 b c) := by
  have h1 : 0 < 1 := Nat.one_pos
  have hb : 0 < b := by omega
  have t1 : Tiles 1 b (rect 0 0 b c)
      (fill 1 b true 0 0 1 c) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t2 : Tiles 1 b (rect (b - 1) (b + c) b b)
      (fill 1 b true (b - 1) (b + c) 1 b) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t3 : Tiles 1 b (rect 0 c (b - 1) (2 * b))
      (fill 1 b false 0 c (b - 1) 2) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t4 : Tiles 1 b (rect (b - 1) c 1 b)
      (fill 1 b false (b - 1) c 1 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t5 : Tiles 1 b (rect b 0 1 b)
      (fill 1 b false b 0 1 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t6 : Tiles 1 b (rect b b b c)
      (fill 1 b true b b 1 c) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t7 : Tiles 1 b (rect (2 * b) (2 * b) b c)
      (fill 1 b true (2 * b) (2 * b) 1 c) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t8 : Tiles 1 b (rect (b + 1) 0 b b)
      (fill 1 b true (b + 1) 0 1 b) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t9 : Tiles 1 b (rect (2 * b + 1) 0 (b - 1) (2 * b))
      (fill 1 b false (2 * b + 1) 0 (b - 1) 2) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t10 : Tiles 1 b (rect (2 * b) b 1 b)
      (fill 1 b false (2 * b) b 1 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t11 : Tiles 1 b (rect (2 * b - 1) (b + c) 1 b)
      (fill 1 b false (2 * b - 1) (b + c) 1 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have u2 := t1.union t2 (by rect_disjoint)
  have u3 := u2.union t3 (by rect_disjoint)
  have u4 := u3.union t4 (by rect_disjoint)
  have u5 := u4.union t5 (by rect_disjoint)
  have u6 := u5.union t6 (by rect_disjoint)
  have u7 := u6.union t7 (by rect_disjoint)
  have u8 := u7.union t8 (by rect_disjoint)
  have u9 := u8.union t9 (by rect_disjoint)
  have u10 := u9.union t10 (by rect_disjoint)
  have u11 := u10.union t11 (by rect_disjoint)
  rw [isTiling_iff_tiles]
  apply u11.congr
  ext ⟨i, j⟩
  simp only [Finset.mem_union, mem_board, mem_rect]
  omega

/-- `β` が基本形 F1 の部分のどれかに入っていれば、F1 に入っている。 -/
local macro "in_baseF1" : tactic =>
  `(tactic| simp only [baseF1, Finset.mem_union, *, true_or, or_true])

theorem baseF1_rot180 (hc1 : 1 ≤ c) (hcb : c < b) {β : Brick} (hβ : β ∈ baseF1 b c) :
    β.rot180 1 b (3 * b) (2 * b + c) ∈ baseF1 b c := by
  have t1 : hgt 1 b true = b := rfl
  have t2 : wid 1 b true = 1 := rfl
  have t3 : hgt 1 b false = 1 := rfl
  have t4 : wid 1 b false = b := rfl
  simp only [baseF1, Finset.mem_union] at hβ
  rcases hβ with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · have := rot180_mem_fill (3 * b) (2 * b + c) (2 * b) (2 * b) h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) (b + 1) 0 h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) (2 * b + 1) 0 h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) (2 * b) b h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) (2 * b - 1) (b + c) h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) b b h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) 0 0 h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) (b - 1) (b + c) h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) 0 c h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) (b - 1) c h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF1
  · have := rot180_mem_fill (3 * b) (2 * b + c) b 0 h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF1

theorem baseF1_faultFree (hc1 : 1 ≤ c) (hcb : c < b) :
    FaultFree 1 b (3 * b) (2 * b + c) (baseF1 b c) := by
  have h1 : 0 < 1 := Nat.one_pos
  have hb : 0 < b := by omega
  refine faultFree_of_rot180 (fun β hβ => (baseF1_isTiling hc1 hcb).inside h1 hb hβ)
    (fun β hβ => baseF1_rot180 hc1 hcb hβ) ?_ ?_
  · -- 縦線 (横の棒がまたぐ)
    intro k hk0 hk
    by_cases c1 : k < b
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesV h1 hb (y := b) (x := 0) (p := 1) (q := 1) (k := k)
        h1 hk0 (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF1, hx⟩
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesV h1 hb (y := b - 1) (x := c) (p := 1) (q := 1) (k := k)
        h1 (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF1, hx⟩
  · -- 横線 (縦の棒がまたぐ)
    intro k hk0 hk
    by_cases c1 : k < b
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesH h1 hb (y := 0) (x := 0) (p := 1) (q := c) (k := k)
        hc1 hk0 (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF1, hx⟩
    by_cases c2 : k = b
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesH h1 hb (y := b - 1) (x := b + c) (p := 1) (q := b)
        (k := k) hb (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF1, hx⟩
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesH h1 hb (y := b) (x := b) (p := 1) (q := c) (k := k)
        hc1 (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF1, hx⟩

/-- F1 の右端にある縦の棒。 -/
theorem baseF1_right (hb : 0 < b) :
    fill 1 b true (b - 1) (2 * b + c - 1) 1 1 ⊆ baseF1 b c := by
  intro β hβ
  have : β ∈ fill 1 b true (b - 1) (b + c) 1 b :=
    fillA_subset_fillA (a := 1) (b := b) 0 (b - 1) (by omega) (by omega) (by omega) (by omega) hβ
  in_baseF1

/-- F1 の左下の横の棒。 -/
theorem baseF1_bottom (hb2 : 2 ≤ b) :
    (⟨3 * b - 1, 0, false⟩ : Brick) ∈ baseF1 b c := by
  have : (⟨3 * b - 1, 0, false⟩ : Brick) ∈ fill 1 b false (2 * b + 1) 0 (b - 1) 2 :=
    mkB_mem_fill (i := b - 2) (j := 0) (by omega) (by omega) (by omega) (by omega)
  in_baseF1

/-- 基本形 F2: `3b × 3b` (`b ≥ 3`)。論文の表 5 の `S₁`–`S₇` と、`S₁`–`S₆` を 180 度回したもの。 -/
def baseF2 (b : ℕ) : Finset Brick :=
  fill 1 b true 0 0 1 (b - 1) ∪ fill 1 b true 0 (2 * b - 1) 2 1 ∪
    fill 1 b true (b - 1) (2 * b) 1 b ∪ fill 1 b false 0 (b - 1) b 1 ∪
    fill 1 b false 0 (2 * b) (b - 1) 1 ∪ fill 1 b false (2 * b - 1) (2 * b) 1 1 ∪
    fill 1 b true b (b + 1) 1 (b - 2) ∪ fill 1 b true (2 * b) (2 * b + 1) 1 (b - 1) ∪
    fill 1 b true b b 2 1 ∪ fill 1 b true (b + 1) 0 1 b ∪ fill 1 b false (2 * b) (b + 1) b 1 ∪
    fill 1 b false (2 * b + 1) 0 (b - 1) 1 ∪ fill 1 b false b 0 1 1

/-- 長方形の並び `(… ∨ …) ∨ …` のうち、`omega` で示せるものを後ろから探す。 -/
local macro "find_rect" : tactic =>
  `(tactic| ((repeat first | exact Or.inr (by omega) | refine Or.inl ?_); all_goals omega))

theorem baseF2_isTiling (hb3 : 3 ≤ b) : IsTiling 1 b (3 * b) (3 * b) (baseF2 b) := by
  have h1 : 0 < 1 := Nat.one_pos
  have hb : 0 < b := by omega
  have t1 : Tiles 1 b (rect 0 0 b (b - 1))
      (fill 1 b true 0 0 1 (b - 1)) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t2 : Tiles 1 b (rect 0 (2 * b - 1) (2 * b) 1)
      (fill 1 b true 0 (2 * b - 1) 2 1) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t3 : Tiles 1 b (rect (b - 1) (2 * b) b b)
      (fill 1 b true (b - 1) (2 * b) 1 b) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t4 : Tiles 1 b (rect 0 (b - 1) b b)
      (fill 1 b false 0 (b - 1) b 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t5 : Tiles 1 b (rect 0 (2 * b) (b - 1) b)
      (fill 1 b false 0 (2 * b) (b - 1) 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t6 : Tiles 1 b (rect (2 * b - 1) (2 * b) 1 b)
      (fill 1 b false (2 * b - 1) (2 * b) 1 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t7 : Tiles 1 b (rect b (b + 1) b (b - 2))
      (fill 1 b true b (b + 1) 1 (b - 2)) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t8 : Tiles 1 b (rect (2 * b) (2 * b + 1) b (b - 1))
      (fill 1 b true (2 * b) (2 * b + 1) 1 (b - 1)) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t9 : Tiles 1 b (rect b b (2 * b) 1)
      (fill 1 b true b b 2 1) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t10 : Tiles 1 b (rect (b + 1) 0 b b)
      (fill 1 b true (b + 1) 0 1 b) :=
    tiles_fillA h1 hb (by omega) (by omega)
  have t11 : Tiles 1 b (rect (2 * b) (b + 1) b b)
      (fill 1 b false (2 * b) (b + 1) b 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t12 : Tiles 1 b (rect (2 * b + 1) 0 (b - 1) b)
      (fill 1 b false (2 * b + 1) 0 (b - 1) 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have t13 : Tiles 1 b (rect b 0 1 b)
      (fill 1 b false b 0 1 1) :=
    tiles_fillB h1 hb (by omega) (by omega)
  have u2 := t1.union t2 (by rect_disjoint)
  have u3 := u2.union t3 (by rect_disjoint)
  have u4 := u3.union t4 (by rect_disjoint)
  have u5 := u4.union t5 (by rect_disjoint)
  have u6 := u5.union t6 (by rect_disjoint)
  have u7 := u6.union t7 (by rect_disjoint)
  have u8 := u7.union t8 (by rect_disjoint)
  have u9 := u8.union t9 (by rect_disjoint)
  have u10 := u9.union t10 (by rect_disjoint)
  have u11 := u10.union t11 (by rect_disjoint)
  have u12 := u11.union t12 (by rect_disjoint)
  have u13 := u12.union t13 (by rect_disjoint)
  rw [isTiling_iff_tiles]
  apply u13.congr
  ext ⟨i, j⟩
  simp only [Finset.mem_union, mem_board, mem_rect]
  constructor
  · -- 行の範囲と列の範囲ごとに、マス (i, j) を含む長方形を示す
    rintro ⟨hi, hj⟩
    by_cases r₁ : i < b
    · by_cases r₂ : i < b - 1 <;> by_cases c₁ : j < b - 1 <;> by_cases c₂ : j < 2 * b - 1 <;>
        by_cases c₃ : j < 2 * b <;> find_rect
    by_cases r₂ : i < 2 * b
    · by_cases r₃ : i < b + 1 <;> by_cases r₄ : i < 2 * b - 1 <;> by_cases c₁ : j < b <;>
        by_cases c₂ : j < b + 1 <;> by_cases c₃ : j < 2 * b - 1 <;> by_cases c₄ : j < 2 * b <;>
        find_rect
    · by_cases r₃ : i < 2 * b + 1 <;> by_cases c₁ : j < b <;> by_cases c₂ : j < b + 1 <;>
        by_cases c₃ : j < 2 * b + 1 <;> find_rect
  · rintro ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega

/-- `β` が基本形 F2 の部分のどれかに入っていれば、F2 に入っている。 -/
local macro "in_baseF2" : tactic =>
  `(tactic| simp only [baseF2, Finset.mem_union, *, true_or, or_true])

theorem baseF2_rot180 (hb3 : 3 ≤ b) {β : Brick} (hβ : β ∈ baseF2 b) :
    β.rot180 1 b (3 * b) (3 * b) ∈ baseF2 b := by
  have t1 : hgt 1 b true = b := rfl
  have t2 : wid 1 b true = 1 := rfl
  have t3 : hgt 1 b false = 1 := rfl
  have t4 : wid 1 b false = b := rfl
  simp only [baseF2, Finset.mem_union] at hβ
  rcases hβ with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · have := rot180_mem_fill (3 * b) (3 * b) (2 * b) (2 * b + 1) h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) b b h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) (b + 1) 0 h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) (2 * b) (b + 1) h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) (2 * b + 1) 0 h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) b 0 h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) b (b + 1) h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) 0 0 h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) 0 (2 * b - 1) h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) (b - 1) (2 * b) h
      (by rw [t1]; omega) (by rw [t2]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) 0 (b - 1) h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) 0 (2 * b) h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF2
  · have := rot180_mem_fill (3 * b) (3 * b) (2 * b - 1) (2 * b) h
      (by rw [t3]; omega) (by rw [t4]; omega)
    in_baseF2

theorem baseF2_faultFree (hb3 : 3 ≤ b) : FaultFree 1 b (3 * b) (3 * b) (baseF2 b) := by
  have h1 : 0 < 1 := Nat.one_pos
  have hb : 0 < b := by omega
  refine faultFree_of_rot180 (fun β hβ => (baseF2_isTiling hb3).inside h1 hb hβ)
    (fun β hβ => baseF2_rot180 hb3 hβ) ?_ ?_
  · -- 縦線
    intro k hk0 hk
    by_cases c1 : k < b
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesV h1 hb (y := b) (x := 0) (p := 1) (q := 1) (k := k)
        h1 hk0 (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF2, hx⟩
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesV h1 hb (y := 0) (x := b - 1) (p := b) (q := 1) (k := k)
        hb (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF2, hx⟩
  · -- 横線
    intro k hk0 hk
    by_cases c1 : k < b
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesH h1 hb (y := 0) (x := 0) (p := 1) (q := b - 1) (k := k)
        (by omega) hk0 (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF2, hx⟩
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesH h1 hb (y := b - 1) (x := 2 * b) (p := 1) (q := b)
        (k := k) hb (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by in_baseF2, hx⟩

/-- F2 の右端にある縦の棒。 -/
theorem baseF2_right (hb3 : 3 ≤ b) : fill 1 b true (b - 1) (2 * b + b - 1) 1 1 ⊆ baseF2 b := by
  intro β hβ
  have : β ∈ fill 1 b true (b - 1) (2 * b) 1 b :=
    fillA_subset_fillA (a := 1) (b := b) 0 (b - 1) (by omega) (by omega) (by omega) (by omega) hβ
  in_baseF2

/-- F2 の左下の横の棒。 -/
theorem baseF2_bottom (hb3 : 3 ≤ b) : (⟨3 * b - 1, 0, false⟩ : Brick) ∈ baseF2 b := by
  have : (⟨3 * b - 1, 0, false⟩ : Brick) ∈ fill 1 b false (2 * b + 1) 0 (b - 1) 1 :=
    mkB_mem_fill (i := b - 2) (j := 0) (by omega) (by omega) (by omega) (by omega)
  in_baseF2

/-! ## 補題 6.1 (`a = 1` のとき、縦も横も `b` ずつ広げる) -/

/-- 横を `j` 回、転置して縦を `i` 回広げる。`r` は、右端の列にある縦の棒の上端の行。 -/
def grow (b m₀ n₀ r i j : ℕ) (T : Finset Brick) : Finset Brick :=
  transposeT (widenTimes 1 b 0 (n₀ + b * j - b) m₀ i
    (transposeT (widenTimes 1 b r (m₀ - (r + b)) n₀ j T)))

/-- 縦の棒 1 本は、`a = 1` のときの柱である。 -/
theorem fill_one_subset {T : Finset Brick} {y x : ℕ} (h : (⟨y, x, true⟩ : Brick) ∈ T) :
    fill 1 b true y x 1 1 ⊆ T := by
  intro γ hγ
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_fill.mp hγ
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  simpa using h

/-- `grow` の正しさ。 -/
theorem grow_spec {T : Finset Brick} (hb2 : 2 ≤ b) {m₀ n₀ r : ℕ} (hm : b < m₀) (hn : b < n₀)
    (hT : IsTiling 1 b m₀ n₀ T) (hF : FaultFree 1 b m₀ n₀ T) (hr : r + b ≤ m₀)
    (hright : (⟨r, n₀ - 1, true⟩ : Brick) ∈ T) (hcorner : (⟨m₀ - 1, 0, false⟩ : Brick) ∈ T)
    (i j : ℕ) :
    IsTiling 1 b (m₀ + b * i) (n₀ + b * j) (grow b m₀ n₀ r i j T) ∧
      FaultFree 1 b (m₀ + b * i) (n₀ + b * j) (grow b m₀ n₀ r i j T) := by
  have h1 : 0 < 1 := Nat.one_pos
  have hb : 0 < b := by omega
  have hco : Nat.Coprime 1 b := Nat.coprime_one_left b
  -- 横を b j 広げる。左下隅の横の棒は残る
  obtain ⟨hT', hF', -, hpres⟩ := widenTimes_spec h1 hb hco (by omega) (r := r) (r' := r)
    (q' := m₀ - (r + b)) hT hF (fill_one_subset hright) (by omega) (by omega) (by omega)
    (by omega) j
  -- 転置すると、左下隅の横の棒は右上隅の縦の棒になる。縦を b i 広げる
  have hbot : (⟨0, m₀ - 1, true⟩ : Brick) ∈
      transposeT (widenTimes 1 b r (m₀ - (r + b)) n₀ j T) := by
    rw [mem_transposeT]
    exact hpres _ hcorner rfl
  obtain ⟨hT3, hF3, -, -⟩ := widenTimes_spec h1 hb hco (by omega) (r := 0) (r' := 0)
    (q' := n₀ + b * j - b) hT'.transpose hF'.transpose (fill_one_subset hbot) (by omega)
    (by omega) (by omega) (Or.inr (by omega)) i
  exact ⟨hT3.transpose, hF3.transpose⟩

/-- **補題 6.1**。`m₀ > b`, `n₀ > b` とし、`m₀ × n₀` の盤面の `1×b` の棒による切れ目のない敷き詰めが、
右端の列に縦の棒を含み、左下隅のマスを横の棒で覆うとする。
このとき、すべての `i`, `j` について `(m₀ + b i) × (n₀ + b j)` の盤面に切れ目のない敷き詰めがある。 -/
theorem lemma_6_1 {T : Finset Brick} (hb2 : 2 ≤ b) {m₀ n₀ : ℕ} (hm : b < m₀) (hn : b < n₀)
    (hT : IsTiling 1 b m₀ n₀ T) (hF : FaultFree 1 b m₀ n₀ T)
    (hright : ∃ β ∈ T, β.rot = true ∧ β.col + 1 = n₀)
    (hcorner : ∃ β ∈ T, β.rot = false ∧ (m₀ - 1, 0) ∈ β.cells 1 b) (i j : ℕ) :
    HasFaultFreeTiling 1 b (m₀ + b * i) (n₀ + b * j) := by
  have h1 : 0 < 1 := Nat.one_pos
  have hb : 0 < b := by omega
  obtain ⟨⟨r, c, ρ⟩, hβ, hρ, hc⟩ := hright
  simp only at hρ hc
  subst hρ
  have hin := (hT.inside h1 hb hβ).1
  have hh : (Brick.mk r c true).height 1 b = b := rfl
  rw [hh] at hin
  simp only at hin
  obtain ⟨⟨r2, c2, ρ2⟩, hγ, hρ2, hcell⟩ := hcorner
  simp only at hρ2
  subst hρ2
  rw [mem_cells] at hcell
  have hh2 : (Brick.mk r2 c2 false).height 1 b = 1 := rfl
  rw [hh2] at hcell
  simp only at hcell
  obtain rfl : c = n₀ - 1 := by omega
  obtain rfl : r2 = m₀ - 1 := by omega
  obtain rfl : c2 = 0 := by omega
  exact ⟨_, grow_spec hb2 hm hn hT hF (by omega) hβ hγ i j⟩

/-- 左下隅のマスは横の棒 `(3b - 1, 0)` が覆う。 -/
theorem corner_mem (hb : 0 < b) : (3 * b - 1, 0) ∈ (⟨3 * b - 1, 0, false⟩ : Brick).cells 1 b := by
  rw [mem_cells]
  have hh : (Brick.mk (3 * b - 1) 0 false).height 1 b = 1 := rfl
  have hw : (Brick.mk (3 * b - 1) 0 false).width 1 b = b := rfl
  rw [hh, hw]; simp only; omega

/-- 基本形 F1 を広げた盤面。`b = 2` でも使う。 -/
theorem hasFaultFreeTiling_F1 (hc1 : 1 ≤ c) (hcb : c < b) (i j : ℕ) :
    HasFaultFreeTiling 1 b (3 * b + b * i) (2 * b + c + b * j) :=
  lemma_6_1 (by omega) (by omega) (by omega) (baseF1_isTiling hc1 hcb) (baseF1_faultFree hc1 hcb)
    ⟨⟨b - 1, 2 * b + c - 1, true⟩, baseF1_right (by omega) (mkA_mem_fill (i := 0) (j := 0)
      Nat.one_pos Nat.one_pos (by omega) (by omega)), rfl, by simp only; omega⟩
    ⟨_, baseF1_bottom (by omega), rfl, corner_mem (by omega)⟩ i j

/-- **`a = 1` の場合**。`b ≥ 3`, `k ≥ 3`, `n ≥ 2b + 1` のとき、
`b k × n` の盤面には `1 × b` の棒による切れ目のない敷き詰めがある。 -/
theorem hasFaultFreeTiling_one (hb3 : 3 ≤ b) {k n : ℕ} (hk : 3 ≤ k) (hn : 2 * b + 1 ≤ n) :
    HasFaultFreeTiling 1 b (b * k) n := by
  have hb : 0 < b := by omega
  -- n = 2b + c + b j (1 ≤ c ≤ b)
  obtain ⟨c, j, hc1, hcb, rfl⟩ : ∃ c j, 1 ≤ c ∧ c ≤ b ∧ n = 2 * b + c + b * j := by
    refine ⟨(n - 2 * b - 1) % b + 1, (n - 2 * b - 1) / b, by omega, ?_, ?_⟩
    · have := Nat.mod_lt (n - 2 * b - 1) hb; omega
    · have := Nat.div_add_mod (n - 2 * b - 1) b; omega
  have e : b * k = 3 * b + b * (k - 3) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]; ring
  rw [e]
  rcases Nat.lt_or_ge c b with h | h
  · exact hasFaultFreeTiling_F1 hc1 h _ _
  · -- 基本形 F2
    obtain rfl : c = b := by omega
    have e2 : 2 * c + c = 3 * c := by omega
    rw [e2]
    exact lemma_6_1 (by omega) (by omega) (by omega) (baseF2_isTiling hb3) (baseF2_faultFree hb3)
      ⟨⟨c - 1, 2 * c + c - 1, true⟩, baseF2_right hb3 (mkA_mem_fill (i := 0) (j := 0) Nat.one_pos
        Nat.one_pos (by omega) (by omega)), rfl, by simp only; omega⟩
      ⟨_, baseF2_bottom hb3, rfl, corner_mem hb⟩ _ _

end BrickFaultFree
