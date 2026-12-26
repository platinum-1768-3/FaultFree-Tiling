import BrickFaultFree.Main
import BrickFaultFree.Scale

/-!
# すべての正の整数 a, b についての判定

互いに素な場合の主定理 (`Main.lean`) と、最大公約数で割る帰着 (`Scale.lean`) を合わせて、
`a`, `b` が互いに素でない場合と `a = b` の場合を含む判定を与える。
条件 (1) の必要性 (`dvd_of_isTiling`) は、もともと互いに素であることを仮定していない。
-/

namespace BrickFaultFree

variable {a b m n d : ℕ} {T : Finset Brick}

/-! ## `a = b` の場合 -/

/-- 1×1 のブロックでは、切れ目のない敷き詰めがあるのは 1×1 の盤面だけ。 -/
theorem hasFaultFreeTiling_one_one_iff (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling 1 1 m n ↔ m = 1 ∧ n = 1 := by
  constructor
  · rintro ⟨T, -, hF⟩
    constructor
    · by_contra hne
      obtain ⟨β, -, h1, h2⟩ := hF.2 1 (by omega) (by omega)
      have : β.height 1 1 = 1 := by unfold Brick.height; split <;> rfl
      omega
    · by_contra hne
      obtain ⟨β, -, h1, h2⟩ := hF.1 1 (by omega) (by omega)
      have : β.width 1 1 = 1 := by unfold Brick.width; split <;> rfl
      omega
  · rintro ⟨rfl, rfl⟩
    exact hasFaultFreeTiling_single Nat.one_pos Nat.one_pos

/-- **`a = b` の場合**。`a×a` のブロックでは、切れ目のない敷き詰めがあるのは
ブロック 1 枚の盤面 `a × a` だけ。 -/
theorem hasFaultFreeTiling_self_iff (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a a m n ↔ m = a ∧ n = a := by
  constructor
  · intro h
    rw [hasFaultFreeTiling_iff_div_gcd ha ha hm hn, Nat.gcd_self, Nat.div_self ha] at h
    obtain ⟨⟨m', rfl⟩, ⟨n', rfl⟩, h⟩ := h
    rw [Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ ha,
      hasFaultFreeTiling_one_one_iff (Nat.pos_of_mul_pos_left hm) (Nat.pos_of_mul_pos_left hn)] at h
    rw [h.1, h.2]; exact ⟨Nat.mul_one a, Nat.mul_one a⟩
  · rintro ⟨rfl, rfl⟩
    exact hasFaultFreeTiling_single ha ha

/-! ## 条件 (1) の必要性 -/

/-- 敷き詰め (切れ目があってもよい) があれば、`a` も `b` も `m` か `n` を割り切る。
de Bruijn (1969) の定理 1 の二次元の場合で、`a`, `b` が互いに素であることは仮定しない。 -/
theorem dvd_of_isTiling (ha : 0 < a) (hb : 0 < b) (hT : IsTiling a b m n T) :
    (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) :=
  ⟨hT.a_dvd ha, hT.b_dvd hb⟩

/-! ## 条件の拡大 -/

/-- 条件 (2) は拡大で変わらない。 -/
theorem twoPosReps_scale_iff (hd : 0 < d) :
    TwoPosReps (d * a) (d * b) (d * n) ↔ TwoPosReps a b n := by
  have e : ∀ x y : ℕ, d * a * x + d * b * y = d * n ↔ a * x + b * y = n := by
    intro x y
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
    exact ⟨Nat.eq_of_mul_eq_mul_left hd, fun h => by rw [h]⟩
  unfold TwoPosReps
  simp only [e]

/-- 条件 (2) が成り立てば、`a`, `b` の公約数は `n` を割り切る。 -/
theorem TwoPosReps.dvd (h : TwoPosReps a b n) (hda : d ∣ a) (hdb : d ∣ b) : d ∣ n := by
  obtain ⟨x, y, -, -, -, -, -, -, -, e, -⟩ := h
  rw [← e]
  exact Nat.dvd_add (Dvd.dvd.mul_right hda x) (Dvd.dvd.mul_right hdb y)

theorem generalCondition_iff_of_coprime (hab : Nat.Coprime a b) :
    GeneralCondition a b m n ↔ GrahamCondition a b m n := by
  have h1 : b = 2 * a → a = 1 := by
    rintro rfl
    exact Nat.Coprime.eq_one_of_dvd hab (dvd_mul_left a 2)
  have h2 : a = 2 * b → b = 1 := by
    rintro rfl
    exact Nat.Coprime.eq_one_of_dvd hab.symm (dvd_mul_left b 2)
  unfold GeneralCondition GrahamCondition
  have e : ((b = 2 * a ∧ m = 6 * a ∧ n = 6 * a) ∨ (a = 2 * b ∧ m = 6 * b ∧ n = 6 * b)) ↔
      (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ m = 6 ∧ n = 6) := by
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩)
      · have := h1 h; omega
      · have := h2 h; omega
    · omega
  rw [e]

theorem generalCondition_scale_iff (hd : 0 < d) :
    GeneralCondition (d * a) (d * b) (d * m) (d * n) ↔ GeneralCondition a b m n := by
  unfold GeneralCondition
  have c : ∀ x y k : ℕ, d * x = k * (d * y) ↔ x = k * y := by
    intro x y k
    rw [Nat.mul_left_comm]
    exact ⟨Nat.eq_of_mul_eq_mul_left hd, fun h => by rw [h]⟩
  simp only [twoPosReps_scale_iff hd, Nat.mul_dvd_mul_iff_left hd, c]

/-! ## 判定の定理 -/

/-- **`a ≠ b` である任意の正の整数 `a`, `b` についての判定**。
互いに素であることは仮定しない。 -/
theorem hasFaultFreeTiling_iff_general (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨ GeneralCondition a b m n := by
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  -- d ∣ m, d ∣ n の場合の同値
  have key : Nat.gcd a b ∣ m → Nat.gcd a b ∣ n →
      (HasFaultFreeTiling a b m n ↔
        (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨ GeneralCondition a b m n) := by
    intro hdm hdn
    have hco : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) :=
      Nat.coprime_div_gcd_div_gcd hd
    obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
    obtain ⟨m', hm'⟩ := hdm
    obtain ⟨n', hn'⟩ := hdn
    generalize Nat.gcd a b = g at *
    subst ha' hb' hm' hn'
    rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd] at hco
    have pa := Nat.pos_of_mul_pos_left ha
    have pb := Nat.pos_of_mul_pos_left hb
    have pm := Nat.pos_of_mul_pos_left hm
    have pn := Nat.pos_of_mul_pos_left hn
    have c : ∀ x y : ℕ, g * x = g * y ↔ x = y := fun x y =>
      ⟨Nat.eq_of_mul_eq_mul_left hd, fun h => by rw [h]⟩
    rw [hasFaultFreeTiling_scale_iff pa pb hd pm pn, generalCondition_scale_iff hd,
      generalCondition_iff_of_coprime hco, c, c, c, c]
    exact hasFaultFreeTiling_iff pa pb hco (fun h => hne (by rw [h])) pm pn
  constructor
  · intro h
    have h' := (hasFaultFreeTiling_iff_div_gcd ha hb hm hn).mp h
    exact (key h'.1 h'.2.1).mp h
  · intro h
    have hdvd : Nat.gcd a b ∣ m ∧ Nat.gcd a b ∣ n := by
      have h1 := Nat.gcd_dvd_left a b
      have h2 := Nat.gcd_dvd_right a b
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact ⟨h.2.2.1.dvd h1 h2, h.2.2.2.1.dvd h1 h2⟩
    exact (key hdvd.1 hdvd.2).mpr h

/-- **すべての正の整数 `a`, `b`, `m`, `n` についての判定**。
切れ目のない敷き詰めがあるのは、盤面がブロック 1 枚の大きさであるか、
`a ≠ b` で `GeneralCondition` が成り立つとき、かつそのときに限る。
English: the criterion for all positive integers `a`, `b`, `m`, `n`. -/
theorem hasFaultFreeTiling_iff_all (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨ (a ≠ b ∧ GeneralCondition a b m n) := by
  by_cases hab : a = b
  · subst hab
    rw [hasFaultFreeTiling_self_iff ha hm hn]
    constructor
    · exact Or.inl
    · rintro (h | h | h)
      · exact h
      · exact h
      · exact absurd rfl h.1
  · rw [hasFaultFreeTiling_iff_general ha hb hab hm hn]
    simp only [ne_eq, hab, not_false_eq_true, true_and]

/-! ## 枚数と、2 枚以上の敷き詰め -/

/-- `GeneralCondition` を満たす盤面は、どちらの辺も `a + b` より長い。 -/
theorem GeneralCondition.lt (ha : 0 < a) (hb : 0 < b) (h : GeneralCondition a b m n) :
    a + b < m ∧ a + b < n := by
  have key : ∀ {n : ℕ}, TwoPosReps a b n → a + b < n := by
    rintro n ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hne, h₁, h₂⟩
    by_contra hle
    -- x = y = 1 以外の正の解は a + b より大きい値になる
    have one : ∀ x y : ℕ, 0 < x → 0 < y → a * x + b * y = n → x = 1 ∧ y = 1 := by
      intro x y hx hy e
      have hax := Nat.le_mul_of_pos_right a hx
      have hby := Nat.le_mul_of_pos_right b hy
      constructor
      · by_contra hx1
        have := Nat.mul_le_mul_left a (show 2 ≤ x by omega)
        omega
      · by_contra hy1
        have := Nat.mul_le_mul_left b (show 2 ≤ y by omega)
        omega
    have := one x₁ y₁ hx₁ hy₁ h₁
    have := one x₂ y₂ hx₂ hy₂ h₂
    omega
  exact ⟨key h.2.2.1, key h.2.2.2.1⟩

/-- **ブロックを 2 枚以上使う場合の判定** (すべての正の整数 `a`, `b`)。
`m`, `n` が正であることは、どちらの側からも出るので仮定しない。 -/
theorem exists_nontrivial_faultFree_iff_all (ha : 0 < a) (hb : 0 < b) :
    (∃ T : Finset Brick, IsTiling a b m n T ∧ FaultFree a b m n T ∧ 2 ≤ T.card) ↔
      a ≠ b ∧ GeneralCondition a b m n := by
  constructor
  · rintro ⟨T, hT, hF, hcard⟩
    obtain ⟨hm, hn⟩ := pos_of_two_le_card ha hb hT hcard
    have hbig := (two_le_card_iff ha hb hm hn hT).mp hcard
    rcases (hasFaultFreeTiling_iff_all ha hb hm hn).mp ⟨T, hT, hF⟩ with h | h | h
    · exact absurd (Or.inl h) hbig
    · exact absurd (Or.inr h) hbig
    · exact h
  · rintro ⟨hne, h⟩
    have hlt := h.lt ha hb
    have hm : 0 < m := by omega
    have hn : 0 < n := by omega
    obtain ⟨T, hT, hF⟩ := (hasFaultFreeTiling_iff_general ha hb hne hm hn).mpr (Or.inr (Or.inr h))
    refine ⟨T, hT, hF, ?_⟩
    rw [two_le_card_iff ha hb hm hn hT]
    omega

/-! ## 辺の長さが 0 の盤面 (退化した場合) -/

/-- 縦か横が 0 の盤面にはマスがなく、敷き詰めは空集合だけである。
定義どおりに読むと、切れ目がないのは縦も横も 1 以下のとき (内側に線がないとき) に限る。 -/
theorem hasFaultFreeTiling_zero_iff (ha : 0 < a) (hb : 0 < b) (h0 : m = 0 ∨ n = 0) :
    HasFaultFreeTiling a b m n ↔ m ≤ 1 ∧ n ≤ 1 := by
  constructor
  · rintro ⟨T, hT, hF⟩
    have hempty : ∀ β ∈ T, False := by
      intro β hβ
      have := mem_board.mp (hT.1 β hβ (corner_mem_cells ha hb β))
      omega
    constructor
    · by_contra h
      obtain ⟨β, hβ, -⟩ := hF.2 1 (by omega) (by omega)
      exact hempty β hβ
    · by_contra h
      obtain ⟨β, hβ, -⟩ := hF.1 1 (by omega) (by omega)
      exact hempty β hβ
  · rintro ⟨h1, h2⟩
    refine ⟨∅, ⟨by simp, ?_⟩, ?_, ?_⟩
    · rintro ⟨i, j⟩ hc
      have := mem_board.mp hc
      omega
    · intro k _ _; omega
    · intro k _ _; omega

end BrickFaultFree
