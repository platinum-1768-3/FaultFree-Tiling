import Twsf030407.OneB

/-!
# 第五節: `a×b` のブロックの検討 (定理 7〜10、補題 4〜14、表六、結論)、討論、摘要

作品の前提 (定義の節): `a ≥ 2`, `b ≥ 3`、`a` と `b` は互いに素、`a < b`。
ここでは `2 ≤ a`, `a < b`, `Nat.Coprime a b` と書く (`b ≥ 3` はここから出る)。もっと弱い仮定で成り立つものは、
その仮定で書いた。

定理 7 と補題 4 は、作品と同じく長方形の左端に並ぶブロックの数から示す。
補題 5 以降の「敷き詰められない」「敷き詰められる」は、`BrickFaultFree` の定理 (Graham の条件が必要十分で
あること) から導く。作品の証明 (図による議論と、階段形の線に沿ってブロックを差し込む構成) とは筋が違う。
作品の構成そのものは `Construction.lean` で別に形式化する。
-/

namespace Twsf

open BrickFaultFree

variable {a b m n : ℕ} {T : Finset Brick}

/-! ## 左端に並ぶブロックの数 -/

/-- 長方形の左端に横置きのブロックが `x` 個、縦置きのブロックが `y` 個並ぶなら、`m = xa + yb`
(定理 7 と補題 4, 5, 9 の証明の出発点)。 -/
theorem left_edge_eq (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hT : IsTiling a b m n T) :
    leftH T * a + leftV T * b = m := by
  have h := row_eq ha hb hT.transpose hn
  have e1 : (rowSet a b (transposeT T) true 0).card = leftH T := by
    unfold rowSet leftH transposeT
    rw [Finset.filter_image, Finset.card_image_of_injective _ Brick.transpose_injective]
    refine congrArg Finset.card (Finset.filter_congr ?_)
    intro β _
    have := hgt_pos ha hb true
    simp only [Brick.transpose, Bool.not_eq_true', Nat.le_zero_eq]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by omega⟩
  have e2 : (rowSet a b (transposeT T) false 0).card = leftV T := by
    unfold rowSet leftV transposeT
    rw [Finset.filter_image, Finset.card_image_of_injective _ Brick.transpose_injective]
    refine congrArg Finset.card (Finset.filter_congr ?_)
    intro β _
    have := hgt_pos ha hb false
    simp only [Brick.transpose, Bool.not_eq_false', Nat.le_zero_eq]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by omega⟩
  rw [e1, e2] at h
  rw [Nat.mul_comm (leftH T), Nat.mul_comm (leftV T)]
  exact h

/-! ## 定理 7 -/

/-- **定理 7**。`a×b` のブロックで `m × n` の長方形を完全に覆えるなら、
(1) `a ∣ m`, `b ∣ n` (または `a ∣ n`, `b ∣ m`) であるか、
(2) `a ∣ n`, `b ∣ n` かつ `m = ax + by` (または `a ∣ m`, `b ∣ m` かつ `n = ax + by`、`x`, `y` は正の整数)。
`a`, `b` が互いに素であることは使わない。 -/
theorem thm7 (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (h : Covers a b m n) :
    (a ∣ m ∧ b ∣ n) ∨ (a ∣ n ∧ b ∣ m) ∨
      (a ∣ n ∧ b ∣ n ∧ ∃ x y, 0 < x ∧ 0 < y ∧ m = a * x + b * y) ∨
      (a ∣ m ∧ b ∣ m ∧ ∃ x y, 0 < x ∧ 0 < y ∧ n = a * x + b * y) := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨h1, h2⟩ := dvd_of_isTiling ha hb hT
  have key : ∀ {m n : ℕ} {T : Finset Brick}, 0 < n → IsTiling a b m n T → ¬ a ∣ m → ¬ b ∣ m →
      ∃ x y, 0 < x ∧ 0 < y ∧ m = a * x + b * y := by
    intro m n T hn hT ham hbm
    have e := left_edge_eq ha hb hn hT
    refine ⟨leftH T, leftV T, ?_, ?_, by rw [← e]; ring⟩
    · rcases Nat.eq_zero_or_pos (leftH T) with h0 | h0
      · exact absurd ⟨leftV T, by rw [← e, h0]; ring⟩ hbm
      · exact h0
    · rcases Nat.eq_zero_or_pos (leftV T) with h0 | h0
      · exact absurd ⟨leftH T, by rw [← e, h0]; ring⟩ ham
      · exact h0
  by_cases ham : a ∣ m <;> by_cases hbn : b ∣ n
  · exact Or.inl ⟨ham, hbn⟩
  · have hbm : b ∣ m := h2.resolve_right hbn
    by_cases han : a ∣ n
    · exact Or.inr (Or.inl ⟨han, hbm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨ham, hbm, key hm hT.transpose han hbn⟩))
  · have han : a ∣ n := h1.resolve_left ham
    by_cases hbm : b ∣ m
    · exact Or.inr (Or.inl ⟨han, hbm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨han, hbn, key hn hT ham hbm⟩))
  · exact Or.inr (Or.inl ⟨h1.resolve_left ham, h2.resolve_right hbn⟩)

/-! ## 補題 4 -/

/-- **補題 4**。`a×b` のブロックで `m × n` の長方形を敷き詰めるとき、`m = ab` なら、長方形の左端には
`a` 個の縦置きのブロックだけか、`b` 個の横置きのブロックだけが並ぶ。 -/
theorem lemma4 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hn : 0 < n)
    (hT : IsTiling a b (a * b) n T) :
    (leftH T = 0 ∧ leftV T = a) ∨ (leftH T = b ∧ leftV T = 0) := by
  have e := left_edge_eq ha hb hn hT
  have e' : a * leftH T + b * leftV T = a * b := by rw [← e]; ring
  rcases eq_zero_or_eq_zero_of_width ha hb hab (le_refl _) (Or.inl ⟨b, rfl⟩) e' with h0 | h0
  · refine Or.inl ⟨h0, ?_⟩
    rw [h0] at e'
    have : b * leftV T = b * a := by rw [Nat.mul_comm b a]; omega
    exact Nat.eq_of_mul_eq_mul_left hb this
  · refine Or.inr ⟨?_, h0⟩
    rw [h0] at e'
    have : a * leftH T = a * b := by omega
    exact Nat.eq_of_mul_eq_mul_left ha this

/-- 補題 4 の証明の式: `ab = sa + tb` (`s, t ≥ 0`) なら、`(s, t)` は `(0, a)` か `(b, 0)`。 -/
theorem lemma4_numeric (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) {s t : ℕ}
    (h : a * b = s * a + t * b) : (s = 0 ∧ t = a) ∨ (s = b ∧ t = 0) := by
  have e' : a * s + b * t = a * b := by rw [h]; ring
  rcases eq_zero_or_eq_zero_of_width ha hb hab (le_refl _) (Or.inl ⟨b, rfl⟩) e' with h0 | h0
  · refine Or.inl ⟨h0, ?_⟩
    rw [h0] at e'
    have : b * t = b * a := by rw [Nat.mul_comm b a]; omega
    exact Nat.eq_of_mul_eq_mul_left hb this
  · refine Or.inr ⟨?_, h0⟩
    rw [h0] at e'
    have : a * s = a * b := by omega
    exact Nat.eq_of_mul_eq_mul_left ha this

/-! ## 補題 5〜補題 7、補題 9 (必要条件) -/

/-- `m = sa + tb` (`0 ≤ s ≤ b`, `0 ≤ t ≤ a`) と書ける数は、「`ab + xa + yb`」の形 (`x, y ≥ 1`) では書けない。 -/
theorem not_ofForm_of_small (hb : 0 < b) (hab : Nat.Coprime a b) {s t : ℕ}
    (hs : s ≤ b) (ht : t ≤ a) (h : m = s * a + t * b) : ¬ OfForm a b m := by
  rintro ⟨x, y, hx, hy, hxy⟩
  obtain ⟨u, hu⟩ : ∃ u, x + b = s + u := ⟨x + b - s, by omega⟩
  have hu0 : 0 < u := by omega
  -- a u + b y = t b
  have h1 : a * u + b * y = t * b := by
    have e1 : a * (x + b) = a * (s + u) := by rw [hu]
    have e2 : a * b + x * a + y * b = s * a + t * b := by rw [← hxy, h]
    nlinarith [e1, e2]
  have h2 : b ∣ a * u := by
    have : b ∣ a * u + b * y := ⟨t, by rw [h1]; ring⟩
    exact (Nat.dvd_add_left (dvd_mul_right b y)).mp this
  have h3 : b ∣ u := hab.symm.dvd_of_dvd_mul_left h2
  obtain ⟨w, rfl⟩ := h3
  have hw : 0 < w := Nat.pos_of_mul_pos_left hu0
  -- a w + y = t
  have h4 : b * (a * w + y) = b * t := by nlinarith [h1]
  have h5 := Nat.eq_of_mul_eq_mul_left hb h4
  have : a ≤ a * w := Nat.le_mul_of_pos_right a hw
  omega

/-- **補題 5**。`m = sa + tb` (`s ≤ b` かつ `t ≤ a`) なら、`a×b` のブロックでは `m × n` の貫通線のない長方形
(ブロック 2 個以上) を敷き詰められない。`s`, `t` は `0` でもよい。 -/
theorem lemma5 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) {s t : ℕ}
    (hs : s ≤ b) (ht : t ≤ a) (h : m = s * a + t * b) : ¬ HasNontrivialTiling a b m n := by
  intro hT
  obtain ⟨-, -, h1, -⟩ := hnt_conds ha hb hab hT
  exact not_ofForm_of_small hb hab hs ht h ((ofForm_iff ha hb hab).mpr h1)

/-- 補題 5 の証明の 1. (1): `s < b`, `t < a` なら、`m = sa + tb` の表し方は一通りしかない
(左端の横置き・縦置きのブロックの数は `s`, `t` に決まる)。 -/
theorem rep_unique (hb : 0 < b) (hab : Nat.Coprime a b) {s t x y : ℕ}
    (hs : s < b) (ht : t < a) (h : x * a + y * b = s * a + t * b) : x = s ∧ y = t := by
  rcases Nat.le_total x s with hx | hx
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hx
    have h1 : b * y = a * u + b * t := by nlinarith [h]
    have h2 : b ∣ a * u := by
      have : b ∣ a * u + b * t := ⟨y, h1.symm⟩
      exact (Nat.dvd_add_left (dvd_mul_right b t)).mp this
    have h3 : b ∣ u := hab.symm.dvd_of_dvd_mul_left h2
    have hu : u = 0 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    subst hu
    have h4 : b * y = b * t := by omega
    exact ⟨by omega, Nat.eq_of_mul_eq_mul_left hb h4⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hx
    have h1 : a * u + b * y = b * t := by nlinarith [h]
    have h2 : b ∣ a * u := by
      have : b ∣ a * u + b * y := ⟨t, h1⟩
      exact (Nat.dvd_add_left (dvd_mul_right b y)).mp this
    have h3 : b ∣ u := hab.symm.dvd_of_dvd_mul_left h2
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst hu
      have h4 : b * y = b * t := by omega
      exact ⟨by omega, Nat.eq_of_mul_eq_mul_left hb h4⟩
    · exfalso
      have h5 : b ≤ u := Nat.le_of_dvd hu h3
      have h6 : a * b ≤ a * u := Nat.mul_le_mul_left a h5
      have h7 : b * t < b * a := Nat.mul_lt_mul_of_pos_left ht hb
      have h8 : b * a = a * b := Nat.mul_comm b a
      omega

/-- **補題 6**。`a×b` のブロックで `m × n` の貫通線のない長方形を敷き詰めるなら、
`m ≥ ab + a + b`、`n ≥ ab + a + b`。 -/
theorem lemma6 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : HasNontrivialTiling a b m n) : a * b + a + b ≤ m ∧ a * b + a + b ≤ n := by
  obtain ⟨-, -, h1, h2⟩ := hnt_conds ha hb hab h
  exact (lemma_2_3 ha hb hab h1 h2).1

/-- **補題 7**。長方形の一辺の長さが `2ab` なら、貫通線のない長方形は敷き詰められない。 -/
theorem lemma7 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : HasNontrivialTiling a b m n) : m ≠ 2 * (a * b) ∧ n ≠ 2 * (a * b) := by
  obtain ⟨-, -, h1, h2⟩ := hnt_conds ha hb hab h
  constructor
  · rintro rfl; exact not_twoPosReps_two_mul ha hb hab h1
  · rintro rfl; exact not_twoPosReps_two_mul ha hb hab h2

/-- **補題 9**。`a×b` のブロックで `m × n` の貫通線のない長方形を敷き詰められるなら、`m`, `n` はどちらも
「`ab + sa + tb`」の形で表せる (`s`, `t` は正の整数)。 -/
theorem lemma9 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : HasNontrivialTiling a b m n) : OfForm a b m ∧ OfForm a b n := by
  obtain ⟨-, -, h1, h2⟩ := hnt_conds ha hb hab h
  exact ⟨(ofForm_iff ha hb hab).mpr h1, (ofForm_iff ha hb hab).mpr h2⟩

/-! ## 判定 (結論十二) -/

/-- **結論十二** (と定理 10、補題 9)。`2 ≤ a < b`、`a` と `b` は互いに素とする。`a×b` のブロックで
`m × n` の貫通線のない長方形 (ブロック 2 個以上) を敷き詰められる ⇔ `a`, `b` がそれぞれ `m` または `n` の
約数で、`m`, `n` がどちらも「`ab + sa + tb`」の形 (`s`, `t` は正の整数) で表せる。 -/
theorem concl12 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    HasNontrivialTiling a b m n ↔
      (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧ OfForm a b m ∧ OfForm a b n := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  rw [ofForm_iff ha hb hab, ofForm_iff ha hb hab]
  unfold HasNontrivialTiling
  rw [exists_nontrivial_faultFree_iff ha hb hab (by omega)]
  unfold GrahamCondition
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rintro ⟨(⟨h, -⟩ | ⟨-, h⟩), -⟩ <;> omega

/-- **定理 10**。`a`, `b` が `m` または `n` の約数で、`m`, `n` がどちらも「`ab + sa + tb`」の形
(`s`, `t` は正の整数) で表せるなら、`m × n` の貫通線のない長方形を敷き詰められる。 -/
theorem thm10 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    (h1 : a ∣ m ∨ a ∣ n) (h2 : b ∣ m ∨ b ∣ n) (h3 : OfForm a b m) (h4 : OfForm a b n) :
    HasNontrivialTiling a b m n :=
  (concl12 ha2 hlt hab).mpr ⟨h1, h2, h3, h4⟩

/-- **(五) の最初の文は、原文どおりでは成り立たない**:「`m`, `n` がどちらも `ab + sa + tb` の形で表せさえすれば
敷き詰められる」に対し、`2×3` のブロックと `11×11` が反例 (`11 = 6 + 2 + 3` だが、`2` も `3` も `11` を割り切らない)。 -/
theorem sec5_5_counterexample : OfForm 2 3 11 ∧ ¬ HasFaultFreeTiling 2 3 11 11 := by
  refine ⟨⟨1, 1, one_pos, one_pos, rfl⟩, ?_⟩
  rintro ⟨T, hT, -⟩
  have := (dvd_of_isTiling (by omega) (by omega) hT).1
  omega

/-- **定理 10 は、`N` に `0` を含めて読むと成り立たない**: `2×3` のブロックと `6×6` では、`2`, `3` は `6` の約数で
`6 = 2·3 + 0·2 + 0·3` だが、貫通線のない長方形は敷き詰められない。`N` は正の整数と読む必要がある。 -/
theorem thm10_zero_counterexample :
    2 ∣ 6 ∧ 3 ∣ 6 ∧ 6 = 2 * 3 + 0 * 2 + 0 * 3 ∧ ¬ HasFaultFreeTiling 2 3 6 6 := by
  refine ⟨by decide, by decide, rfl, fun h => ?_⟩
  have h1 := hnt_of_ff (by omega) (by omega) (by omega) (by omega) h (by omega)
  have := (lemma6 (by omega) (by omega) (by decide) h1).1
  omega

/-! ## 補題 8、補題 10、定理 8 (最小の貫通線のない長方形) -/

theorem ofForm_min (a b : ℕ) : OfForm a b (a * b + a + b) :=
  ⟨1, 1, one_pos, one_pos, by ring⟩

theorem ofForm_add {k : ℕ} (h : OfForm a b k) (s t : ℕ) : OfForm a b (k + s * a + t * b) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  exact ⟨x + s, y + t, by omega, by omega, by ring⟩

theorem ofForm_mul (ha : 0 < a) (hb : 0 < b) (k : ℕ) : OfForm a b (3 * (a * b) + k * (a * b)) :=
  ⟨b * (k + 1), a, Nat.mul_pos hb (by omega), ha, by ring⟩

/-- **補題 8**。`a ∣ n` かつ `b ∣ n` のとき、`m`, `n` の最小値は `m = ab + a + b`、`n = 3ab`:
この大きさの貫通線のない長方形があり、`a ∣ n`, `b ∣ n` である貫通線のない長方形はどれも
`m ≥ ab + a + b`、`n ≥ 3ab`。 -/
theorem lemma8 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    HasNontrivialTiling a b (a * b + a + b) (3 * (a * b)) ∧
      ∀ m n, HasNontrivialTiling a b m n → a ∣ n → b ∣ n →
        a * b + a + b ≤ m ∧ 3 * (a * b) ≤ n := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  refine ⟨exists_minimal_transpose ha hb hab (by omega), ?_⟩
  intro m n h han hbn
  obtain ⟨-, -, h1, h2⟩ := hnt_conds ha hb hab h
  exact ⟨(lemma_2_3 ha hb hab h1 h2).1.1,
    three_mul_le_of_dvd ha hb hab (hab.mul_dvd_of_dvd_of_dvd han hbn) h2⟩

/-- 補題 8 の証明の 1.: `m = ab + a + b` は `a` でも `b` でも割り切れない (`a, b ≥ 2` で互いに素)。 -/
theorem lemma8_not_dvd (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    ¬ a ∣ a * b + a + b ∧ ¬ b ∣ a * b + a + b := by
  constructor
  · intro h
    have h1 : a ∣ b := (Nat.dvd_add_right (Dvd.dvd.add (dvd_mul_right a b) (dvd_refl a))).mp h
    have := Nat.Coprime.eq_one_of_dvd hab h1
    omega
  · intro h
    have e : a * b + a + b = a * b + b + a := by ring
    rw [e] at h
    have h1 : b ∣ a := (Nat.dvd_add_right (Dvd.dvd.add (dvd_mul_left b a) (dvd_refl b))).mp h
    have := Nat.le_of_dvd (by omega) h1
    omega

/-- **補題 10**。`a ∣ m` かつ `b ∣ n` のとき、最小の貫通線のない長方形は `m = 2ab + a`、`n = 2ab + b`:
この大きさの貫通線のない長方形があり、`a ∣ m`, `b ∣ n` である貫通線のない長方形はどれも
`m ≥ 2ab + a`、`n ≥ 2ab + b`。 -/
theorem lemma10 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    HasNontrivialTiling a b (2 * (a * b) + a) (2 * (a * b) + b) ∧
      ∀ m n, HasNontrivialTiling a b m n → a ∣ m → b ∣ n →
        2 * (a * b) + a ≤ m ∧ 2 * (a * b) + b ≤ n := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  constructor
  · refine thm10 ha2 hlt hab (Or.inl ⟨2 * b + 1, by ring⟩) (Or.inr ⟨2 * a + 1, by ring⟩) ?_ ?_
    · exact ⟨1, a, one_pos, ha, by ring⟩
    · exact ⟨b, 1, hb, one_pos, by ring⟩
  · intro m n h ham hbn
    obtain ⟨-, -, h1, h2⟩ := hnt_conds ha hb hab h
    have := (lemma_2_3 ha hb hab h1 h2).2.2
    exact ⟨this.1 ham, this.2 hbn⟩

/-- **定理 8**。`a×b` のブロックで敷き詰める最小の貫通線のない長方形は、
(1) `a ∤ m`, `b ∤ m` かつ `a ∣ n`, `b ∣ n` なら `m = ab + a + b`, `n = 3ab`、
(2) `a ∣ m` かつ `b ∣ n` なら `m = 2ab + a`, `n = 2ab + b`。 -/
theorem thm8 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    (HasNontrivialTiling a b (a * b + a + b) (3 * (a * b)) ∧
      (¬ a ∣ a * b + a + b ∧ ¬ b ∣ a * b + a + b) ∧
      ∀ m n, HasNontrivialTiling a b m n → a ∣ n → b ∣ n →
        a * b + a + b ≤ m ∧ 3 * (a * b) ≤ n) ∧
    (HasNontrivialTiling a b (2 * (a * b) + a) (2 * (a * b) + b) ∧
      ∀ m n, HasNontrivialTiling a b m n → a ∣ m → b ∣ n →
        2 * (a * b) + a ≤ m ∧ 2 * (a * b) + b ≤ n) :=
  ⟨⟨(lemma8 ha2 hlt hab).1, lemma8_not_dvd ha2 hlt hab, (lemma8 ha2 hlt hab).2⟩, lemma10 ha2 hlt hab⟩

/-- 四つの場合のうち、面積が最も小さいのは `(ab + a + b) × 3ab` (とその転置) である。 -/
theorem thm8_area (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    (h : HasNontrivialTiling a b m n) :
    3 * (a * b) * (a * b + a + b) ≤ m * n ∧
      (m * n = 3 * (a * b) * (a * b + a + b) →
        (m = a * b + a + b ∧ n = 3 * (a * b)) ∨ (m = 3 * (a * b) ∧ n = a * b + a + b)) := by
  have h1 := minimal_area (by omega) (by omega) hab (by omega) h
  exact ⟨h1.1, fun e => (h1.2 e).symm⟩

/-- **定理 8 から、面積が最小の長方形が (縦横の入れ替えを除いて) 一つに決まること** (性質だけを取り出した形)。
`P m n` を「`m × n` は貫通線のない長方形である」と読む。使うのは、縦横を入れ替えてよいこと、約数の条件
(定理 7、Graham の条件 1)、定理 8 の二つの場合の「両辺の最小値」(原文のとおり、場合 (1) には `a ∤ m`, `b ∤ m` を
つけたまま) だけで、敷き詰めの性質はほかに使わない。場合 (1) の面積は `3ab(ab + a + b)` 以上、場合 (2) の面積は
`(2ab + a)(2ab + b)` 以上で、`a, b ≥ 2` なら後者のほうが真に大きい。作品はこの比較を述べていない。 -/
theorem minimal_of_thm8_abstract {P : ℕ → ℕ → Prop} (ha2 : 2 ≤ a) (hb2 : 2 ≤ b)
    (hsymm : ∀ m n, P m n → P n m)
    (hdvd : ∀ m n, P m n → (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n))
    (h8a : ∀ m n, P m n → ¬ a ∣ m → ¬ b ∣ m → a ∣ n → b ∣ n →
      a * b + a + b ≤ m ∧ 3 * (a * b) ≤ n)
    (h8b : ∀ m n, P m n → a ∣ m → b ∣ n → 2 * (a * b) + a ≤ m ∧ 2 * (a * b) + b ≤ n)
    (h : P m n) :
    3 * (a * b) * (a * b + a + b) ≤ m * n ∧
      (m * n = 3 * (a * b) * (a * b + a + b) →
        (m = a * b + a + b ∧ n = 3 * (a * b)) ∨ (m = 3 * (a * b) ∧ n = a * b + a + b)) := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = a * b := ⟨_, rfl⟩
  rw [← hc] at h8a h8b ⊢
  have hcab : a + b ≤ c := by subst hc; nlinarith
  have e0 : 3 * c * (c + a + b) = (c + a + b) * (3 * c) := by ring
  rw [e0]
  -- 場合 (2): `a ∣ m`, `b ∣ n`。面積は場合 (1) の最小値より真に大きい
  have c2 : ∀ {m n : ℕ}, P m n → a ∣ m → b ∣ n → (c + a + b) * (3 * c) < m * n := by
    intro m n h h1 h2
    obtain ⟨hm, hn⟩ := h8b m n h h1 h2
    have h3 : (2 * c + a) * (2 * c + b) ≤ m * n := Nat.mul_le_mul hm hn
    have h4 : (c + a + b) * (3 * c) < (2 * c + a) * (2 * c + b) := by
      nlinarith [Nat.mul_le_mul_left c hcab, Nat.mul_pos ha hb]
    omega
  -- `a ∣ n`, `b ∣ n` のとき。`a ∣ m` か `b ∣ m` なら場合 (2) (またはその縦横の入れ替え)、そうでなければ場合 (1)
  have c1 : ∀ {m n : ℕ}, P m n → a ∣ n → b ∣ n →
      (c + a + b) * (3 * c) ≤ m * n ∧ (m * n = (c + a + b) * (3 * c) → m = c + a + b ∧ n = 3 * c) := by
    intro m n h h1 h2
    by_cases k1 : a ∣ m
    · have h5 := c2 h k1 h2
      exact ⟨h5.le, fun e => absurd e h5.ne'⟩
    by_cases k2 : b ∣ m
    · have h5 := c2 (hsymm m n h) h1 k2
      rw [Nat.mul_comm n m] at h5
      exact ⟨h5.le, fun e => absurd e h5.ne'⟩
    obtain ⟨hm, hn⟩ := h8a m n h k1 k2 h1 h2
    refine ⟨Nat.mul_le_mul hm hn, fun e => ?_⟩
    by_contra hne
    have hlt' : (c + a + b) * (3 * c) < m * n := by
      rcases Nat.lt_or_ge (c + a + b) m with h' | h'
      · exact Nat.mul_lt_mul_of_lt_of_le h' hn (by omega)
      · have hm' : m = c + a + b := by omega
        have hn' : 3 * c < n := by omega
        rw [hm']
        exact Nat.mul_lt_mul_of_pos_left hn' (by omega)
    omega
  obtain ⟨h1, h2⟩ := hdvd m n h
  have h' := hsymm m n h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨k1, k2⟩ := c1 h' h1 h2
    rw [Nat.mul_comm n m] at k1 k2
    exact ⟨k1, fun e => Or.inr ((k2 e).symm)⟩
  · have h5 := c2 h h1 h2
    exact ⟨h5.le, fun e => absurd e h5.ne'⟩
  · have h5 := c2 h' h1 h2
    rw [Nat.mul_comm n m] at h5
    exact ⟨h5.le, fun e => absurd e h5.ne'⟩
  · obtain ⟨k1, k2⟩ := c1 h h1 h2
    exact ⟨k1, fun e => Or.inl (k2 e)⟩

/-- 上の定理を、貫通線のない長方形にあてはめたもの。定理 8 (`thm8`)、約数の条件 (`hnt_conds`)、縦横の入れ替え
(`hnt_transpose`) から、面積が最小の長方形は `(ab + a + b) × 3ab` とその縦横の入れ替えだけである。 -/
theorem minimal_of_thm8 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    (h : HasNontrivialTiling a b m n) :
    3 * (a * b) * (a * b + a + b) ≤ m * n ∧
      (m * n = 3 * (a * b) * (a * b + a + b) →
        (m = a * b + a + b ∧ n = 3 * (a * b)) ∨ (m = 3 * (a * b) ∧ n = a * b + a + b)) := by
  obtain ⟨⟨-, -, h8a⟩, -, h8b⟩ := thm8 ha2 hlt hab
  exact minimal_of_thm8_abstract (P := HasNontrivialTiling a b) ha2 (by omega)
    (fun _ _ => hnt_transpose)
    (fun _ _ h => let ⟨h1, h2, _, _⟩ := hnt_conds (by omega) (by omega) hab h; ⟨h1, h2⟩)
    (fun m n h _ _ => h8a m n h) h8b h

/-! ## 補題 11〜14、定理 9 (拡大) -/

/-- **補題 11**。最小の貫通線のない長方形 (`m = ab + a + b`, `n = 3ab`) の横方向に `kab` の長さを
増やした長方形も、貫通線のない長方形である。 -/
theorem lemma11 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (k : ℕ) :
    HasNontrivialTiling a b (a * b + a + b) (3 * (a * b) + k * (a * b)) :=
  thm10 ha2 hlt hab (Or.inr ⟨b * (3 + k), by ring⟩) (Or.inr ⟨a * (3 + k), by ring⟩)
    (ofForm_min a b) (ofForm_mul (by omega) (by omega) k)

/-- **補題 12**。最小の貫通線のない長方形 (`m = ab + a + b`, `n = 3ab`) の縦方向に `sa + tb` の長さを
増やした長方形も、貫通線のない長方形である (`s`, `t` は `0` でもよい)。 -/
theorem lemma12 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (s t : ℕ) :
    HasNontrivialTiling a b (a * b + a + b + s * a + t * b) (3 * (a * b)) := by
  have := thm10 ha2 hlt hab (m := a * b + a + b + s * a + t * b) (n := 3 * (a * b) + 0 * (a * b))
    (Or.inr ⟨b * 3, by ring⟩) (Or.inr ⟨a * 3, by ring⟩) (ofForm_add (ofForm_min a b) s t)
    (ofForm_mul (by omega) (by omega) 0)
  simpa using this

/-- **補題 13**。最小の貫通線のない長方形 (`m = 2ab + a`, `n = 2ab + b`) の横方向に `kb` の長さを
増やした長方形も、貫通線のない長方形である。 -/
theorem lemma13 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (k : ℕ) :
    HasNontrivialTiling a b (2 * (a * b) + a) (2 * (a * b) + b + k * b) :=
  thm10 ha2 hlt hab (Or.inl ⟨2 * b + 1, by ring⟩) (Or.inr ⟨2 * a + 1 + k, by ring⟩)
    ⟨1, a, one_pos, by omega, by ring⟩ ⟨b, 1 + k, by omega, by omega, by ring⟩

/-- **補題 14**。最小の貫通線のない長方形 (`m = 2ab + a`, `n = 2ab + b`) の縦方向に `ka` の長さを
増やした長方形も、貫通線のない長方形である。 -/
theorem lemma14 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (k : ℕ) :
    HasNontrivialTiling a b (2 * (a * b) + a + k * a) (2 * (a * b) + b) :=
  thm10 ha2 hlt hab (Or.inl ⟨2 * b + 1 + k, by ring⟩) (Or.inr ⟨2 * a + 1, by ring⟩)
    ⟨1 + k, a, by omega, by omega, by ring⟩ ⟨b, 1, by omega, one_pos, by ring⟩

/-- **定理 9**。`m × n` を、`a×b` のブロックで敷き詰めた最小の貫通線のない長方形とする。
1. `a ∣ n` かつ `b ∣ n` (`m = ab + a + b`, `n = 3ab`) なら、`m × (n + kab)` と `(m + sa + tb) × n` も
   貫通線のない長方形 (`k`, `s`, `t` は `0` でもよい)。
2. `a ∣ m` かつ `b ∣ n` (`m = 2ab + a`, `n = 2ab + b`) なら、`m × (n + tb)` と `(m + sa) × n` も
   貫通線のない長方形 (`s`, `t` は `0` でもよい)。 -/
theorem thm9 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    (∀ k s t, HasNontrivialTiling a b (a * b + a + b) (3 * (a * b) + k * (a * b)) ∧
      HasNontrivialTiling a b (a * b + a + b + s * a + t * b) (3 * (a * b))) ∧
    (∀ s t, HasNontrivialTiling a b (2 * (a * b) + a) (2 * (a * b) + b + t * b) ∧
      HasNontrivialTiling a b (2 * (a * b) + a + s * a) (2 * (a * b) + b)) :=
  ⟨fun k s t => ⟨lemma11 ha2 hlt hab k, lemma12 ha2 hlt hab s t⟩,
    fun s t => ⟨lemma13 ha2 hlt hab t, lemma14 ha2 hlt hab s⟩⟩

/-- 定理 10 の証明で使う形: 横と縦の拡大は同時にできる。 -/
theorem thm9_both (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (k s t : ℕ) :
    HasNontrivialTiling a b (a * b + a + b + s * a + t * b) (3 * (a * b) + k * (a * b)) ∧
      HasNontrivialTiling a b (2 * (a * b) + a + s * a) (2 * (a * b) + b + t * b) :=
  ⟨thm10 ha2 hlt hab (Or.inr ⟨b * (3 + k), by ring⟩) (Or.inr ⟨a * (3 + k), by ring⟩)
      (ofForm_add (ofForm_min a b) s t) (ofForm_mul (by omega) (by omega) k),
    thm10 ha2 hlt hab (Or.inl ⟨2 * b + 1 + s, by ring⟩) (Or.inr ⟨2 * a + 1 + t, by ring⟩)
      ⟨1 + s, a, by omega, by omega, by ring⟩ ⟨b, 1 + t, by omega, by omega, by ring⟩⟩

/-- 定理 10 の証明の ①: `a ∣ n`, `b ∣ n` で `n` が「`ab + sa + tb`」の形なら、`n = kab` (`k ≥ 3`)。 -/
theorem thm10_case1 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (han : a ∣ n) (hbn : b ∣ n)
    (h : OfForm a b n) : ∃ k, 3 ≤ k ∧ n = k * (a * b) := by
  have h1 := three_mul_le_of_dvd ha hb hab (hab.mul_dvd_of_dvd_of_dvd han hbn)
    ((ofForm_iff ha hb hab).mp h)
  obtain ⟨k, rfl⟩ := hab.mul_dvd_of_dvd_of_dvd han hbn
  refine ⟨k, ?_, Nat.mul_comm _ _⟩
  by_contra hlt
  have : a * b * k ≤ a * b * 2 := Nat.mul_le_mul_left _ (by omega)
  have : 0 < a * b := Nat.mul_pos ha hb
  omega

/-- 定理 10 の証明の ②: `a ∣ m` で `m` が「`ab + sa + tb`」の形なら `m = 2ab + a + s'a`、
`b ∣ n` で `n` がその形なら `n = 2ab + b + t'b` (`s'`, `t'` は `0` 以上)。 -/
theorem thm10_case2 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (ham : a ∣ m) (hbn : b ∣ n)
    (h1 : OfForm a b m) (h2 : OfForm a b n) :
    (∃ s, m = 2 * (a * b) + a + s * a) ∧ (∃ t, n = 2 * (a * b) + b + t * b) := by
  have h := (lemma_2_3 ha hb hab ((ofForm_iff ha hb hab).mp h1) ((ofForm_iff ha hb hab).mp h2)).2.2
  have hm := h.1 ham
  have hn := h.2 hbn
  obtain ⟨p, rfl⟩ := ham
  obtain ⟨q, rfl⟩ := hbn
  constructor
  · have hp : 2 * b + 1 ≤ p := by
      have e : 2 * (a * b) + a = a * (2 * b + 1) := by ring
      rw [e] at hm
      exact Nat.le_of_mul_le_mul_left hm ha
    exact ⟨p - (2 * b + 1), by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [Nat.add_sub_cancel_left]; ring⟩
  · have hq : 2 * a + 1 ≤ q := by
      have e : 2 * (a * b) + b = b * (2 * a + 1) := by ring
      rw [e] at hn
      exact Nat.le_of_mul_le_mul_left hn hb
    exact ⟨q - (2 * a + 1), by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [Nat.add_sub_cancel_left]; ring⟩

/-! ## 表六 -/

/-- 表六 (`2×3`) の大きさは、どれも結論十二の条件を満たす。 -/
theorem table6_cond : ∀ e ∈ table6,
    (2 ∣ e.1 ∨ 2 ∣ e.2.1) ∧ (3 ∣ e.1 ∨ 3 ∣ e.2.1) ∧ 11 ≤ e.1 ∧ 11 ≤ e.2.1 ∧ e.1 ≠ 12 ∧
      e.2.1 ≠ 12 := by
  decide +kernel

/-! ## 討論 (Graham の二つの条件) -/

/-- 討論 (二) 1. の式: `m = sa + tb` で `s > b` なら `m = (s - b)a + (t + a)b` で、表し方が二通りある。
`t > a` のときも同様。 -/
theorem discussion_two_reps (ha : 0 < a) (hb : 0 < b) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : b < s ∨ a < t) : TwoPosReps a b (s * a + t * b) := by
  rcases h with h | h
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact ⟨b + u + 1, t, u + 1, t + a, by omega, ht, by omega, by omega, Or.inl (by omega),
      by ring, by ring⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact ⟨s, a + u + 1, s + b, u + 1, hs, by omega, by omega, by omega, Or.inl (by omega),
      by ring, by ring⟩

/-- 討論 (二) 1.: `m` (または `n`) に `a`, `b` の組み合わせが一通りしかなければ、貫通線のない長方形は
敷き詰められない。言いかえると、敷き詰められるなら `m`, `n` はどちらも二通りに表せる
(Graham の条件 2′ が必要であること)。 -/
theorem discussion_1 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : HasNontrivialTiling a b m n) : TwoPosReps a b m ∧ TwoPosReps a b n :=
  (hnt_conds ha hb hab h).2.2

/-- 討論 (一): Graham の条件 1′ が必要であること (定理 7 による)。 -/
theorem discussion_0 (ha : 0 < a) (hb : 0 < b) (h : Covers a b m n) :
    (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) := by
  obtain ⟨T, hT⟩ := h
  exact dvd_of_isTiling ha hb hT

/-- 討論 (二) 2. の式: 二通りに表せる数は `r·ab + s·a + t·b` (`r`, `s`, `t` は正の整数) と書ける。 -/
theorem discussion_form (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : TwoPosReps a b m) : ∃ r s t, 0 < r ∧ 0 < s ∧ 0 < t ∧ m = r * (a * b) + s * a + t * b := by
  obtain ⟨s, t, hs, ht, e⟩ := (ofForm_iff ha hb hab).mpr h
  exact ⟨1, s, t, one_pos, hs, ht, by rw [e]; ring⟩

/-- 討論 (二) 2.: `a`, `b` が `m` または `n` の約数で、`m`, `n` に二通りの `a`, `b` の組み合わせがあれば、
貫通線のない長方形を敷き詰められる (Graham の条件 1′, 2′ が十分であること。`2 ≤ a < b`)。 -/
theorem discussion_2 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    (h1 : a ∣ m ∨ a ∣ n) (h2 : b ∣ m ∨ b ∣ n) (h3 : TwoPosReps a b m) (h4 : TwoPosReps a b n) :
    HasNontrivialTiling a b m n :=
  thm10 ha2 hlt hab h1 h2 ((ofForm_iff (by omega) (by omega) hab).mpr h3)
    ((ofForm_iff (by omega) (by omega) hab).mpr h4)

/-! ## 摘要 -/

/-- **摘要の条件は、`1×2` のブロックでは `6×6` を除かないと成り立たない**: `1`, `2` は `6` の約数で、
`6 = 1·2 + 2·1 + 1·2` だが、`6×6` の貫通線のない長方形は敷き詰められない。 -/
theorem abstract_counterexample :
    (1 ∣ 6 ∨ 1 ∣ 6) ∧ (2 ∣ 6 ∨ 2 ∣ 6) ∧ OfForm 1 2 6 ∧ ¬ HasFaultFreeTiling 1 2 6 6 :=
  ⟨Or.inl (one_dvd 6), Or.inl (by decide), ⟨2, 1, by omega, one_pos, rfl⟩, not_six_six⟩

/-- **摘要の正しい形**。`a`, `b` が互いに素で `a ≠ b` のとき (`1×2`, `1×b`, `a×b` の三種類を含む)、
`a×b` のブロックで `m × n` の貫通線のない長方形 (ブロック 2 個以上) を敷き詰められる ⇔
`a`, `b` が `m` または `n` の約数で、`m`, `n` がどちらも「`ab + sa + tb`」の形 (`s`, `t` は正の整数) で表せ、
`1×2` のブロックの `6×6` ではない。 -/
theorem abstract_fixed (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b) :
    HasNontrivialTiling a b m n ↔
      (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧ OfForm a b m ∧ OfForm a b n ∧
        ¬(((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ m = 6 ∧ n = 6) := by
  rw [ofForm_iff ha hb hab, ofForm_iff ha hb hab]
  exact exists_nontrivial_faultFree_iff ha hb hab hne

end Twsf
