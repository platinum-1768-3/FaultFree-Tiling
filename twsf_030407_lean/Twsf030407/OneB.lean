import Twsf030407.Domino

/-!
# 第四節: `1×b` のブロックの検討 (定理 4〜6、補題 3、表四・表五、結論)

この節の主張は、`BrickFaultFree` の定理 (Graham の条件が必要十分であること) から導く。
作品の証明 (マスに番号をつける議論、左端の並べ方の場合分け、図による構成) とは筋が違う。
-/

namespace Twsf

open BrickFaultFree

variable {b m n : ℕ} {T : Finset Brick}

/-! ## 定理 4 -/

/-- **定理 4**。`1×b` のブロックで `m × n` の長方形を完全に覆えるなら、`b ∣ m` または `b ∣ n`。 -/
theorem thm4 (hb : 0 < b) (h : Covers 1 b m n) : b ∣ m ∨ b ∣ n := by
  obtain ⟨T, hT⟩ := h
  exact (dvd_of_isTiling one_pos hb hT).2

/-! ## `1×b` の判定 -/

/-- `x + b y` (`x, y ≥ 1`) の形に 2 通りに表せるのは、`2b + 1` 以上の数。 -/
theorem twoPosReps_one_iff (hb : 0 < b) : TwoPosReps 1 b n ↔ 2 * b + 1 ≤ n := by
  rw [twoPosReps_iff one_pos hb (Nat.coprime_one_left b)]
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    have : b ≤ b * y := Nat.le_mul_of_pos_right b hy
    omega
  · intro h
    exact ⟨n - 2 * b, 1, by omega, one_pos, by omega⟩

/-- `b ≥ 3` のとき、`1×b` のブロックを 2 個以上使う貫通線のない長方形がある ⇔
`b` が `m` か `n` を割り切り、`m, n ≥ 2b + 1`。 -/
theorem oneB_iff (hb : 3 ≤ b) :
    HasNontrivialTiling 1 b m n ↔ (b ∣ m ∨ b ∣ n) ∧ 2 * b + 1 ≤ m ∧ 2 * b + 1 ≤ n := by
  unfold HasNontrivialTiling
  rw [exists_nontrivial_faultFree_iff one_pos (by omega) (Nat.coprime_one_left b) (by omega)]
  unfold GrahamCondition
  rw [twoPosReps_one_iff (by omega), twoPosReps_one_iff (by omega)]
  constructor
  · rintro ⟨-, h2, h3, h4, -⟩
    exact ⟨h2, h3, h4⟩
  · rintro ⟨h2, h3, h4⟩
    refine ⟨Or.inl (one_dvd m), h2, h3, h4, ?_⟩
    rintro ⟨(⟨-, h⟩ | ⟨h, -⟩), -⟩ <;> omega

/-! ## 補題 3 -/

/-- **補題 3**。`1×b` のブロックで `m × n` の貫通線のない長方形 (ブロック 2 個以上) を敷き詰められるなら、
`m ≥ 2b + 1` かつ `n ≥ 2b + 1`。 -/
theorem lemma3 (hb : 0 < b) (h : HasNontrivialTiling 1 b m n) : 2 * b + 1 ≤ m ∧ 2 * b + 1 ≤ n := by
  obtain ⟨-, -, h1, h2⟩ := hnt_conds one_pos hb (Nat.coprime_one_left b) h
  exact ⟨(twoPosReps_one_iff hb).mp h1, (twoPosReps_one_iff hb).mp h2⟩

/-- 補題 3 の証明の場合分け (`m < b`, `m = b`, `b < m < 2b`, `m = 2b`) をまとめた形:
`m ≤ 2b` なら敷き詰められない。 -/
theorem lemma3_cases (hb : 0 < b) (hm : m ≤ 2 * b) : ¬ HasNontrivialTiling 1 b m n := by
  intro h
  have := (lemma3 hb h).1
  omega

/-- 定義どおりに読む (ブロック 1 個だけの長方形も数える) と、補題 3 は成り立たない:
`1×b` そのものが貫通線のない長方形になる。 -/
theorem lemma3_literal_counterexample (hb : 0 < b) :
    HasFaultFreeTiling 1 b 1 b ∧ ¬(2 * b + 1 ≤ 1) :=
  ⟨hasFaultFreeTiling_single one_pos hb, by omega⟩

/-! ## 定理 5 -/

/-- **定理 5 (存在)**。`(2b+1) × 3b` と `3b × (2b+1)` は、`1×b` のブロックによる貫通線のない長方形である
(`b ≥ 2`)。 -/
theorem thm5_exists (hb : 2 ≤ b) :
    HasNontrivialTiling 1 b (2 * b + 1) (3 * b) ∧ HasNontrivialTiling 1 b (3 * b) (2 * b + 1) := by
  have h := exists_minimal_transpose one_pos (show 0 < b by omega) (Nat.coprime_one_left b)
    (show 1 ≠ b by omega)
  rw [show 1 * b + 1 + b = 2 * b + 1 by omega, show 3 * (1 * b) = 3 * b by omega] at h
  exact ⟨h, hnt_transpose h⟩

/-- **定理 5 (最小)**。`1×b` のブロックによる貫通線のない長方形の面積は `3b(2b+1)` 以上で、
等しくなるのは `(2b+1) × 3b` と `3b × (2b+1)` だけ (`b ≥ 2`)。 -/
theorem thm5_min (hb : 2 ≤ b) (h : HasNontrivialTiling 1 b m n) :
    3 * b * (2 * b + 1) ≤ m * n ∧
      (m * n = 3 * b * (2 * b + 1) →
        (m = 2 * b + 1 ∧ n = 3 * b) ∨ (m = 3 * b ∧ n = 2 * b + 1)) := by
  have h1 := minimal_area one_pos (show 0 < b by omega) (Nat.coprime_one_left b)
    (show 1 ≠ b by omega) h
  rw [show 1 * b + 1 + b = 2 * b + 1 by omega, show 3 * (1 * b) = 3 * b by omega] at h1
  exact ⟨h1.1, fun e => (h1.2 e).symm⟩

/-- 定理 5 の証明の 1.: `b ∤ m` かつ `b ∣ n` なら、`m ≥ 2b + 1`、`n ≥ 3b`。 -/
theorem thm5_case1 (hb : 0 < b) (h : HasNontrivialTiling 1 b m n) (hn : b ∣ n) :
    2 * b + 1 ≤ m ∧ 3 * b ≤ n := by
  obtain ⟨h1, h2⟩ := lemma3 hb h
  refine ⟨h1, ?_⟩
  obtain ⟨k, rfl⟩ := hn
  have hk : 3 ≤ k := by
    by_contra hlt
    have : b * k ≤ b * 2 := Nat.mul_le_mul_left b (by omega)
    omega
  have := Nat.mul_le_mul_left b hk
  omega

/-- 定理 5 の証明の 3.: `b ∣ m` かつ `b ∣ n` なら `m, n ≥ 3b` で、`3b × 3b` は最小ではない
(面積が `3b(2b+1)` より大きい)。 -/
theorem thm5_case3 (hb : 2 ≤ b) (h : HasNontrivialTiling 1 b m n) (hm : b ∣ m) (hn : b ∣ n) :
    3 * b ≤ m ∧ 3 * b ≤ n ∧ 3 * b * (2 * b + 1) < m * n := by
  have h1 := (thm5_case1 (by omega) h hn).2
  have h2 := (thm5_case1 (by omega) (hnt_transpose h) hm).2
  refine ⟨h2, h1, ?_⟩
  have h3 : 3 * b * (3 * b) ≤ m * n := Nat.mul_le_mul h2 h1
  have h4 : 3 * b * (2 * b + 1) < 3 * b * (3 * b) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-! ## 定理 6 -/

/-- **定理 6 の正しい形** (`b ≥ 3`)。`1×b` のブロックで、`m × n` が貫通線のない長方形 (ブロック 2 個以上) で
`b ∣ n` なら、`m × (n + b)` と `(m + 1) × n` も貫通線のない長方形である。 -/
theorem thm6 (hb : 3 ≤ b) (h : HasNontrivialTiling 1 b m n) (hn : b ∣ n) :
    HasNontrivialTiling 1 b m (n + b) ∧ HasNontrivialTiling 1 b (m + 1) n := by
  rw [oneB_iff hb] at h ⊢
  rw [oneB_iff hb]
  obtain ⟨-, h2, h3⟩ := h
  exact ⟨⟨Or.inr (Dvd.dvd.add hn (dvd_refl b)), h2, by omega⟩, ⟨Or.inr hn, by omega, h3⟩⟩

/-- **定理 6 は `b = 2` では成り立たない**: `5×6` は `1×2` のブロックによる貫通線のない長方形で `2 ∣ 6` だが、
`(5+1) × 6 = 6×6` は貫通線のない長方形にならない。 -/
theorem thm6_counterexample :
    HasNontrivialTiling 1 2 5 6 ∧ 2 ∣ 6 ∧ ¬ HasFaultFreeTiling 1 2 (5 + 1) 6 :=
  ⟨hnt_5_6, by decide, not_six_six⟩

/-- `b = 2` のときの定理 6 の正しい形: 横方向の拡大はいつでもでき、縦方向の拡大は `5×6` のときだけできない。 -/
theorem thm6_two (h : HasNontrivialTiling 1 2 m n) (hn : 2 ∣ n) :
    HasNontrivialTiling 1 2 m (n + 2) ∧
      (HasNontrivialTiling 1 2 (m + 1) n ↔ ¬(m = 5 ∧ n = 6)) := by
  refine ⟨(thm3 h).1, ?_⟩
  rw [domino_iff] at h ⊢
  obtain ⟨-, h2, h3, h4⟩ := h
  constructor
  · rintro ⟨-, -, -, h5⟩ ⟨rfl, rfl⟩
    exact h5 ⟨rfl, rfl⟩
  · intro h5
    exact ⟨Dvd.dvd.mul_left hn (m + 1), by omega, h3, by omega⟩

/-- 定義どおりに読む (ブロック 1 個だけの長方形も数える) と、定理 6 は `b ≥ 3` でも成り立たない:
`1×3` は貫通線のない長方形で `3 ∣ 3` だが、`2×3` はそうではない。 -/
theorem thm6_literal_counterexample :
    HasFaultFreeTiling 1 3 1 3 ∧ 3 ∣ 3 ∧ ¬ HasFaultFreeTiling 1 3 (1 + 1) 3 := by
  refine ⟨hasFaultFreeTiling_single one_pos (by omega), dvd_refl 3, fun h => ?_⟩
  have := lemma3 (by omega) (hnt_of_ff one_pos (by omega) (by omega) (by omega) h (by omega))
  omega

/-! ## (五) の結論、結論八、文献の分析表の「本稿」の行 -/

/-- **結論八の正しい形** (`b ≥ 3`)。`1×b` のブロックで `m × n` の貫通線のない長方形を敷き詰められる ⇔
`m × n` か `n × m` が「`m × kb`」の形 (`k ≥ 3`, `m ≥ 2b + 1`)。 -/
theorem concl8_fixed (hb : 3 ≤ b) :
    HasNontrivialTiling 1 b m n ↔
      (∃ k, 3 ≤ k ∧ n = k * b ∧ 2 * b + 1 ≤ m) ∨ (∃ k, 3 ≤ k ∧ m = k * b ∧ 2 * b + 1 ≤ n) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := (oneB_iff hb).mp h
    rcases h1 with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have := (thm5_case1 (by omega) (hnt_transpose h) ⟨k, rfl⟩).2
      refine Or.inr ⟨k, ?_, Nat.mul_comm b k, h3⟩
      by_contra hlt
      have : b * k ≤ b * 2 := Nat.mul_le_mul_left b (by omega)
      omega
    · have := (thm5_case1 (by omega) h ⟨k, rfl⟩).2
      refine Or.inl ⟨k, ?_, Nat.mul_comm b k, h2⟩
      by_contra hlt
      have : b * k ≤ b * 2 := Nat.mul_le_mul_left b (by omega)
      omega
  · rw [oneB_iff hb]
    rintro (⟨k, hk, rfl, h⟩ | ⟨k, hk, rfl, h⟩)
    · have := Nat.mul_le_mul_right b hk
      exact ⟨Or.inr (dvd_mul_left b k), h, by omega⟩
    · have := Nat.mul_le_mul_right b hk
      exact ⟨Or.inl (dvd_mul_left b k), by omega, h⟩

/-- **結論八は、`m` と `n` を入れ替えたものを含めないと成り立たない**: `9×7` は `1×3` のブロックによる
貫通線のない長方形 (定理 5 の `3b × (2b+1)`) だが、`7` は `3` の倍数ではない。 -/
theorem concl8_literal_counterexample_swap :
    HasNontrivialTiling 1 3 9 7 ∧ ¬ ∃ k, 3 ≤ k ∧ 7 = k * 3 ∧ 2 * 3 + 1 ≤ 9 := by
  refine ⟨(thm5_exists (by omega)).2, ?_⟩
  rintro ⟨k, -, hk, -⟩
  omega

/-- **結論八は `b = 2` では成り立たない**: `6×6` は「`m × kb`」の形 (`k = 3`, `m = 6 ≥ 2b + 1`) だが、
貫通線のない長方形にならない。 -/
theorem concl8_literal_counterexample_two :
    (∃ k, 3 ≤ k ∧ 6 = k * 2 ∧ 2 * 2 + 1 ≤ 6) ∧ ¬ HasFaultFreeTiling 1 2 6 6 :=
  ⟨⟨3, le_refl 3, rfl, by omega⟩, not_six_six⟩

/-- **文献の分析表の「本稿」の行は、原文どおりでは成り立たない**:
「`b` が `n` の約数のとき、`m > 2b` であれば敷き詰められる」に対し、`b = 3`, `n = 3`, `m = 7` が反例。 -/
theorem litreview_oneB_counterexample : 3 ∣ 3 ∧ 2 * 3 < 7 ∧ ¬ HasFaultFreeTiling 1 3 7 3 := by
  refine ⟨dvd_refl 3, by omega, fun h => ?_⟩
  have := lemma3 (by omega) (hnt_of_ff one_pos (by omega) (by omega) (by omega) h (by omega))
  omega

/-- 上の行の正しい形 (`b ≥ 3`): `b ∣ n`、`m > 2b`、`n ≥ 3b` なら敷き詰められる。 -/
theorem litreview_oneB_fixed (hb : 3 ≤ b) (hn : b ∣ n) (hm : 2 * b < m) (hn3 : 3 * b ≤ n) :
    HasNontrivialTiling 1 b m n :=
  (oneB_iff hb).mpr ⟨Or.inr hn, by omega, by omega⟩

/-! ## 表四・表五 -/

/-- 表四 (`1×3`) の大きさは、どれも判定の条件を満たす。 -/
theorem table4_cond : ∀ e ∈ table4, (3 ∣ e.1 ∨ 3 ∣ e.2.1) ∧ 7 ≤ e.1 ∧ 7 ≤ e.2.1 := by
  decide +kernel

/-- 表五 (`1×4`) の大きさは、どれも判定の条件を満たす。 -/
theorem table5_cond : ∀ e ∈ table5, (4 ∣ e.1 ∨ 4 ∣ e.2.1) ∧ 9 ≤ e.1 ∧ 9 ≤ e.2.1 := by
  decide +kernel

end Twsf
