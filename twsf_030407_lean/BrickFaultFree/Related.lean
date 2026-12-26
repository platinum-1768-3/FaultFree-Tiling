import BrickFaultFree.Algorithm
import Mathlib.Order.Bounds.Basic

/-!
# 先行研究と関係する主張 (注意 2.6、第 7.2 節の終わり、第 9 節)

* `isGreatest_not_twoPosReps`: `a x + b y = n` が正の整数解を 2 組以上もたない最大の `n` は `2ab`。
* `exists_isTiling_iff`: 切れ目を許す場合の判定 (Klarner の系)。
* `exists_fault_of_two_le_card`: 2 枚以上で敷き詰められる盤面には、切れ目のある敷き詰めが必ずある。
* `graham_original`: 原論文の定理の形 (`m n > a b` を仮定)。
* `minimal_baseD`, `minimal_baseF1`: 面積が最小の盤面は基本形の盤面。
* `robinson_lemma_2`, `robinson_lemma_3`: Robinson の論文の Lemma 2 と 3 (証明は (G1) と (G2) からで、Robinson のものとは違う)。
-/

namespace BrickFaultFree

variable {a b m n : ℕ} {T : Finset Brick}

/-! ## 注意 2.6: (G2) が成り立つ長さ -/

/-- `n > 2ab` なら、`a x + b y = n` は正の整数解を 2 組以上もつ。 -/
theorem twoPosReps_of_two_mul_lt (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : 2 * (a * b) < n) : TwoPosReps a b n := by
  obtain ⟨-, h1, -, -⟩ := xi_spec hb hab n
  have h2 : a * xi a b n ≤ a * b := Nat.mul_le_mul_left a h1
  exact (twoPosReps_iff_xi ha hb hab).mpr (by omega)

/-- `n = 2ab` なら、正の整数解は 2 組以上はない。 -/
theorem not_twoPosReps_two_mul (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ¬ TwoPosReps a b (2 * (a * b)) := by
  intro h
  have := three_mul_le_of_dvd ha hb hab (Nat.dvd_mul_left (a * b) 2) h
  have := Nat.mul_pos ha hb
  omega

/-- **正の整数解を 2 組以上もたない最大の長さは、ちょうど `2ab`**。 -/
theorem isGreatest_not_twoPosReps (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    IsGreatest {n | ¬ TwoPosReps a b n} (2 * (a * b)) := by
  refine ⟨not_twoPosReps_two_mul ha hb hab, fun n hn => ?_⟩
  by_contra h
  exact hn (twoPosReps_of_two_mul_lt ha hb hab (by omega))

/-- **注意 2.6**: 両辺が `2ab` より大きい盤面では、(G2) は必ず成り立つので、(G1) と (G3) だけで判定できる。 -/
theorem hasFaultFreeTiling_iff_of_two_mul_lt (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hne : a ≠ b) (hm : 2 * (a * b) < m) (hn : 2 * (a * b) < n) :
    HasFaultFreeTiling a b m n ↔ (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧
      ¬(((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ m = 6 ∧ n = 6) := by
  have h1 := Nat.le_mul_of_pos_right a hb
  have h2 := Nat.le_mul_of_pos_left b ha
  rw [hasFaultFreeTiling_iff_graham ha hb hab hne (by omega) (by omega) (by omega), GrahamCondition]
  have r1 := twoPosReps_of_two_mul_lt ha hb hab hm
  have r2 := twoPosReps_of_two_mul_lt ha hb hab hn
  tauto

/-! ## 第 9.5 節: 切れ目を許す場合 -/

/-- 一種類の向きのブロックを格子に並べた敷き詰め。 -/
theorem isTiling_fill (ha : 0 < a) (hb : 0 < b) (ρ : Bool) (p q : ℕ) :
    IsTiling a b (hgt a b ρ * p) (wid a b ρ * q) (fill a b ρ 0 0 p q) := by
  rw [isTiling_iff_tiles, board_eq_rect]
  exact tiles_fill ha hb ρ 0 0 p q

/-- `A` 型の格子と `B` 型の格子を左右に並べた敷き詰め。 -/
theorem isTiling_two_fills (ha : 0 < a) (hb : 0 < b) (k x y : ℕ) :
    IsTiling a b (a * b * k) (a * x + b * y)
      (fill a b true 0 0 (a * k) x ∪ fill a b false 0 (a * x) (b * k) y) := by
  rw [isTiling_iff_tiles, board_eq_rect]
  have h1 : Tiles a b (rect 0 0 (a * b * k) (a * x)) (fill a b true 0 0 (a * k) x) :=
    tiles_fillA ha hb (by ring) rfl
  have h2 : Tiles a b (rect 0 (a * x) (a * b * k) (b * y)) (fill a b false 0 (a * x) (b * k) y) :=
    tiles_fillB ha hb (by ring) rfl
  refine (h1.union h2 ?_).congr ?_
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [mem_rect] at h1 h2
    omega
  · ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_rect]
    omega

/-- **切れ目を許す場合の判定** (Klarner の論文の Theorem 5 の系)。`a`, `b` が互いに素なとき、
`m × n` の盤面を `a×b` ブロックで敷き詰められるための必要十分条件は、
(G1) が成り立ち、`m` と `n` がどちらも、0 以上の整数 `x`, `y` で `a x + b y` と書けること。 -/
theorem exists_isTiling_iff (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hm : 0 < m) (hn : 0 < n) :
    (∃ T : Finset Brick, IsTiling a b m n T) ↔
      (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧
        (∃ x y, a * x + b * y = m) ∧ (∃ x y, a * x + b * y = n) := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨hT.a_dvd ha, hT.b_dvd hb, ⟨_, _, row_eq ha hb hT.transpose hn⟩,
      ⟨_, _, row_eq ha hb hT hm⟩⟩
  · rintro ⟨g1, g2, ⟨x, y, hxy⟩, ⟨x', y', hxy'⟩⟩
    rcases g1 with h1 | h1 <;> rcases g2 with h2 | h2
    · obtain ⟨k, rfl⟩ := hab.mul_dvd_of_dvd_of_dvd h1 h2
      exact ⟨_, hxy' ▸ isTiling_two_fills ha hb k x' y'⟩
    · obtain ⟨p, rfl⟩ := h1
      obtain ⟨q, rfl⟩ := h2
      exact ⟨_, isTiling_fill ha hb false p q⟩
    · obtain ⟨p, rfl⟩ := h1
      obtain ⟨q, rfl⟩ := h2
      exact ⟨_, isTiling_fill ha hb true q p⟩
    · obtain ⟨k, rfl⟩ := hab.mul_dvd_of_dvd_of_dvd h1 h2
      exact ⟨_, hxy ▸ (isTiling_two_fills ha hb k x y).transpose⟩

/-- 2 枚以上の格子には切れ目がある。 -/
theorem not_faultFree_fill (ha : 0 < a) (hb : 0 < b) (ρ : Bool) {p q : ℕ}
    (hq : 0 < q) (h : 2 ≤ p * q) :
    ¬ FaultFree a b (hgt a b ρ * p) (wid a b ρ * q) (fill a b ρ 0 0 p q) := by
  intro hF
  have hw := wid_pos ha hb ρ
  have hh := hgt_pos ha hb ρ
  rcases Nat.lt_or_ge 1 q with h1 | h1
  · obtain ⟨β, hβ, h3, h4⟩ := hF.1 (wid a b ρ) hw (by
      calc wid a b ρ = wid a b ρ * 1 := (Nat.mul_one _).symm
        _ < wid a b ρ * q := Nat.mul_lt_mul_of_pos_left h1 hw)
    obtain ⟨i, -, j, -, rfl⟩ := mem_fill.mp hβ
    rw [width_mk] at h4
    simp only [Nat.zero_add] at h3 h4
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp at h4
    · have := Nat.le_mul_of_pos_right (wid a b ρ) hj; omega
  · obtain rfl : q = 1 := by omega
    have hp2 : 1 < p := by omega
    obtain ⟨β, hβ, h3, h4⟩ := hF.2 (hgt a b ρ) hh (by
      calc hgt a b ρ = hgt a b ρ * 1 := (Nat.mul_one _).symm
        _ < hgt a b ρ * p := Nat.mul_lt_mul_of_pos_left hp2 hh)
    obtain ⟨i, -, j, -, rfl⟩ := mem_fill.mp hβ
    rw [height_mk] at h4
    simp only [Nat.zero_add] at h3 h4
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp at h4
    · have := Nat.le_mul_of_pos_right (hgt a b ρ) hi; omega

/-- `x, y ≥ 1` のとき、左右に並べた二つの格子の境目は切れ目になる。 -/
theorem not_faultFree_two_fills (ha : 0 < a) (hb : 0 < b) {k x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ¬ FaultFree a b (a * b * k) (a * x + b * y)
      (fill a b true 0 0 (a * k) x ∪ fill a b false 0 (a * x) (b * k) y) := by
  intro hF
  have hx' := Nat.mul_pos ha hx
  have hy' := Nat.mul_pos hb hy
  obtain ⟨β, hβ, h3, h4⟩ := hF.1 (a * x) hx' (by omega)
  rcases Finset.mem_union.mp hβ with h | h
  · have h1 : Tiles a b (rect 0 0 (a * b * k) (a * x)) (fill a b true 0 0 (a * k) x) :=
      tiles_fillA ha hb (by ring) rfl
    have := h1.inside_rect ha hb h
    omega
  · have h2 : Tiles a b (rect 0 (a * x) (a * b * k) (b * y)) (fill a b false 0 (a * x) (b * k) y) :=
      tiles_fillB ha hb (by ring) rfl
    have := h2.inside_rect ha hb h
    omega

/-- 互いに素な場合: 2 枚以上のブロックで敷き詰められる盤面には、切れ目のある敷き詰めがある。 -/
theorem exists_fault_of_coprime (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hT : IsTiling a b m n T) (hcard : 2 ≤ T.card) :
    ∃ T', IsTiling a b m n T' ∧ ¬ FaultFree a b m n T' := by
  obtain ⟨hm, hn⟩ := pos_of_two_le_card ha hb hT hcard
  have hbig : 2 * (a * b) ≤ m * n := by
    rw [← card_mul_area hT]; exact Nat.mul_le_mul_right _ hcard
  have hc := Nat.mul_pos ha hb
  -- 格子で敷き詰められる場合
  have grid : ∀ (ρ : Bool) (p q : ℕ), m = hgt a b ρ * p → n = wid a b ρ * q →
      ∃ T', IsTiling a b m n T' ∧ ¬ FaultFree a b m n T' := by
    rintro ρ p q rfl rfl
    have hq := Nat.pos_of_mul_pos_left hn
    refine ⟨_, isTiling_fill ha hb ρ p q, not_faultFree_fill ha hb ρ hq ?_⟩
    have e : hgt a b ρ * wid a b ρ = a * b := by
      cases ρ
      · rfl
      · exact Nat.mul_comm b a
    have e2 : hgt a b ρ * p * (wid a b ρ * q) = a * b * (p * q) := by rw [← e]; ring
    rw [e2, Nat.mul_comm 2] at hbig
    exact Nat.le_of_mul_le_mul_left hbig hc
  -- ab が一辺を割り切る場合
  have key : ∀ {m n : ℕ}, 0 < m → a * b ∣ m → (∃ x y, a * x + b * y = n) →
      (∀ (ρ : Bool) (p q : ℕ), m = hgt a b ρ * p → n = wid a b ρ * q →
        ∃ T', IsTiling a b m n T' ∧ ¬ FaultFree a b m n T') →
      ∃ T', IsTiling a b m n T' ∧ ¬ FaultFree a b m n T' := by
    rintro m n - ⟨k, rfl⟩ ⟨x, y, rfl⟩ grid
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact grid false (b * k) y (Nat.mul_assoc a b k) (by show _ = b * y; omega)
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · exact grid true (a * k) x (by show _ = b * _; ring) (by show _ = a * x; omega)
    exact ⟨_, isTiling_two_fills ha hb k x y, not_faultFree_two_fills ha hb hx hy⟩
  obtain ⟨g1, g2, g3, g4⟩ := (exists_isTiling_iff ha hb hab hm hn).mp ⟨T, hT⟩
  rcases g1 with h1 | h1 <;> rcases g2 with h2 | h2
  · exact key hm (hab.mul_dvd_of_dvd_of_dvd h1 h2) g4 grid
  · obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    exact grid false p q hp hq
  · obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    exact grid true q p hq hp
  · obtain ⟨T', hT', hF'⟩ := key hn (hab.mul_dvd_of_dvd_of_dvd h1 h2) g3 (by
      intro ρ p q hp hq
      obtain ⟨T', hT', hF'⟩ := grid (!ρ) q p (by rw [hq]; cases ρ <;> rfl)
        (by rw [hp]; cases ρ <;> rfl)
      exact ⟨transposeT T', hT'.transpose, fun h => hF' (by simpa using h.transpose)⟩)
    exact ⟨transposeT T', hT'.transpose, fun h => hF' (by simpa using h.transpose)⟩

/-- **2 枚以上のブロックで敷き詰められる盤面には、切れ目のある敷き詰めが必ずある**
(`a`, `b` は任意の正の整数)。 -/
theorem exists_fault_of_two_le_card (ha : 0 < a) (hb : 0 < b)
    (hT : IsTiling a b m n T) (hcard : 2 ≤ T.card) :
    ∃ T', IsTiling a b m n T' ∧ ¬ FaultFree a b m n T' := by
  obtain ⟨hm, hn⟩ := pos_of_two_le_card ha hb hT hcard
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hda := Nat.gcd_dvd_left a b
  have hdb := Nat.gcd_dvd_right a b
  have hdm := hT.dvd_height ha hb hda hdb hm hn
  have hdn := hT.dvd_width ha hb hda hdb hm hn
  have hco : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := Nat.coprime_div_gcd_div_gcd hd
  have ha' := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hb' := Nat.div_pos (Nat.le_of_dvd hb hdb) hd
  have hm' := Nat.div_pos (Nat.le_of_dvd hm hdm) hd
  have hn' := Nat.div_pos (Nat.le_of_dvd hn hdn) hd
  generalize Nat.gcd a b = d at *
  obtain ⟨a, rfl⟩ := hda
  obtain ⟨b, rfl⟩ := hdb
  obtain ⟨m, rfl⟩ := hdm
  obtain ⟨n, rfl⟩ := hdn
  simp only [Nat.mul_div_cancel_left _ hd] at hco ha' hb' hm' hn'
  obtain ⟨T₀, rfl⟩ := exists_eq_scaleT ha' hb' hd hT
  have hT₀ := (isTiling_scale_iff hd).mp hT
  rw [scaleT, Finset.card_image_of_injective _ (Brick.scale_injective hd)] at hcard
  obtain ⟨T', hT', hF'⟩ := exists_fault_of_coprime ha' hb' hco hT₀ hcard
  exact ⟨scaleT d T', (isTiling_scale_iff hd).mpr hT',
    fun h => hF' ((faultFree_scale_iff hd hm' hn' hT').mp h)⟩

/-! ## 第 9.1 節: 原論文の形 -/

/-- Graham の原論文の定理の形: `m n > a b` を仮定すれば、ブロック一枚の盤面を別に扱わなくてよい。 -/
theorem graham_original (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b)
    (hbig : a * b < m * n) : HasFaultFreeTiling a b m n ↔ GrahamCondition a b m n := by
  have hmn : 0 < m * n := by omega
  refine hasFaultFreeTiling_iff_graham ha hb hab hne (Nat.pos_of_mul_pos_right hmn)
    (Nat.pos_of_mul_pos_left hmn) ?_
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact absurd hbig (lt_irrefl _)
  · rw [Nat.mul_comm] at hbig; exact absurd hbig (lt_irrefl _)

/-! ## 第 7.2 節の終わり: 最小の盤面は基本形の盤面 -/

/-- 面積が最小の盤面は、`a ≥ 2` なら `q = 3`, `s = 0` の基本形 D の盤面。 -/
theorem minimal_baseD (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    IsTiling a b (3 * (a * b)) (a * b + a + b) (baseD a b (a * b) 3 0) ∧
      FaultFree a b (3 * (a * b)) (a * b + a + b) (baseD a b (a * b) 3 0) :=
  ⟨baseD_isTiling ha2 hlt rfl (le_refl 3) 0, baseD_faultFree ha2 hlt hab rfl (le_refl 3) 0⟩

/-- 面積が最小の盤面は、`a = 1` なら `e = 1` の基本形 F1 の盤面。 -/
theorem minimal_baseF1 (hb : 2 ≤ b) :
    IsTiling 1 b (3 * (1 * b)) (1 * b + 1 + b) (baseF1 b 1) ∧
      FaultFree 1 b (3 * (1 * b)) (1 * b + 1 + b) (baseF1 b 1) := by
  rw [show 3 * (1 * b) = 3 * b by omega, show 1 * b + 1 + b = 2 * b + 1 by omega]
  exact ⟨baseF1_isTiling (le_refl 1) hb, baseF1_faultFree (le_refl 1) hb⟩

/-! ## 第 9.3 節: Robinson の Lemma 2 と 3。Scherer の長方形 (論文には載せていない補足) -/

/-- Robinson の Lemma 2: 幅 `2ab` の盤面には、切れ目のない敷き詰めがない。 -/
theorem robinson_lemma_2 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hne : a ≠ b)
    (hm : 0 < m) : ¬ HasFaultFreeTiling a b m (2 * (a * b)) := by
  intro h
  have h1 := Nat.le_mul_of_pos_right a hb
  have h2 := Nat.le_mul_of_pos_left b ha
  rcases (hasFaultFreeTiling_iff ha hb hab hne hm (by omega)).mp h with h | h | h
  · omega
  · omega
  · exact not_twoPosReps_two_mul ha hb hab h.2.2.2.1

/-- Robinson の Lemma 3: 上端に接する向き `ρ` のブロックの幅の合計が `ab` の倍数でなければ、
盤面の縦の長さは、そのブロックの縦の長さの倍数である。切れ目があってもよい。 -/
theorem robinson_lemma_3 (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hm : 0 < m)
    (hT : IsTiling a b m n T) (ρ : Bool)
    (h : ¬ a * b ∣ wid a b ρ * (rowSet a b T ρ 0).card) : hgt a b ρ ∣ m := by
  have hrow := row_eq ha hb hT hm
  obtain ⟨g1, g2⟩ := dvd_of_isTiling ha hb hT
  cases ρ
  · -- B 型 (縦 a、横 b)
    show a ∣ m
    refine g1.resolve_right fun hn => h ?_
    have h1 : a ∣ b * (rowSet a b T false 0).card :=
      (Nat.dvd_add_right (dvd_mul_right a _)).mp (hrow ▸ hn)
    rw [Nat.mul_comm a b]
    exact Nat.mul_dvd_mul_left b (hab.dvd_of_dvd_mul_left h1)
  · -- A 型 (縦 b、横 a)
    show b ∣ m
    refine g2.resolve_right fun hn => h ?_
    have h1 : b ∣ a * (rowSet a b T true 0).card :=
      (Nat.dvd_add_left (dvd_mul_right b _)).mp (hrow ▸ hn)
    exact Nat.mul_dvd_mul_left a (hab.symm.dvd_of_dvd_mul_left h1)

/-- 逆に、Robinson の Lemma 3 の結論から (G1) が出る。 -/
theorem dvd_of_robinson_lemma_3 (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hT : IsTiling a b m n T)
    (h3 : ∀ ρ, ¬ a * b ∣ wid a b ρ * (rowSet a b T ρ 0).card → hgt a b ρ ∣ m) :
    (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) := by
  have hrow := row_eq ha hb hT hm
  constructor
  · by_cases h : a * b ∣ wid a b false * (rowSet a b T false 0).card
    · right
      rw [← hrow]
      exact Nat.dvd_add (dvd_mul_right a _) ((dvd_mul_right a b).trans h)
    · exact Or.inl (h3 false h)
  · by_cases h : a * b ∣ wid a b true * (rowSet a b T true 0).card
    · right
      rw [← hrow]
      exact Nat.dvd_add ((dvd_mul_left b a).trans h) (dvd_mul_right b _)
    · exact Or.inl (h3 true h)

/-- `a ≥ 2` のとき、面積最小の盤面 `3ab × (ab + a + b)` は、Scherer が最小と予想した
`3ab × a(2b + 1)` より小さい (予想の内容は、Robinson の論文の p. 372 による)。 -/
theorem area_lt_scherer (ha2 : 2 ≤ a) (hb : 0 < b) :
    3 * (a * b) * (a * b + a + b) < 3 * (a * b) * (a * (2 * b + 1)) := by
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
  have e : a * (2 * b + 1) = 2 * (a * b) + a := by ring
  omega

end BrickFaultFree
