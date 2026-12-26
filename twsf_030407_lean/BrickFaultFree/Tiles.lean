import BrickFaultFree.Necessity

/-!
# 領域の敷き詰めと、同じ向きのブロックを格子状に並べた埋め方

十分性 (構成) のための道具。

* `rect y x h w`: 行 `y ≤ i < y + h`、列 `x ≤ j < x + w` の長方形の領域。
* `Tiles a b R T`: ブロックの集合 `T` が領域 `R` をちょうど敷き詰める。
* `fill a b ρ y x p q`: 向き `ρ` のブロックを縦 `p` 枚・横 `q` 枚の格子状に並べたもの。
-/

namespace BrickFaultFree

variable {a b : ℕ}

/-- 行 `y ≤ i < y + h`、列 `x ≤ j < x + w` の長方形の領域。 -/
def rect (y x h w : ℕ) : Finset Cell := Finset.Ico y (y + h) ×ˢ Finset.Ico x (x + w)

theorem mem_rect {y x h w i j : ℕ} :
    (i, j) ∈ rect y x h w ↔ y ≤ i ∧ i < y + h ∧ x ≤ j ∧ j < x + w := by
  simp [rect, and_assoc]

theorem board_eq_rect (m n : ℕ) : board m n = rect 0 0 m n := by
  ext ⟨i, j⟩; simp [mem_board, mem_rect]

@[simp] theorem height_mk (r c : ℕ) (ρ : Bool) : (Brick.mk r c ρ).height a b = hgt a b ρ := rfl
@[simp] theorem width_mk (r c : ℕ) (ρ : Bool) : (Brick.mk r c ρ).width a b = wid a b ρ := rfl

theorem wid_pos (ha : 0 < a) (hb : 0 < b) (ρ : Bool) : 0 < wid a b ρ := by
  exact width_pos ha hb _

/-- ブロックの集合 `T` が領域 `R` をちょうど敷き詰める。 -/
def Tiles (a b : ℕ) (R : Finset Cell) (T : Finset Brick) : Prop :=
  (∀ β ∈ T, β.cells a b ⊆ R) ∧ (∀ c ∈ R, ∃! β, β ∈ T ∧ c ∈ β.cells a b)

theorem isTiling_iff_tiles {m n : ℕ} {T : Finset Brick} :
    IsTiling a b m n T ↔ Tiles a b (board m n) T := Iff.rfl

namespace Tiles

variable {R R₁ R₂ : Finset Cell} {T T₁ T₂ S : Finset Brick}

/-- 交わらない 2 つの領域の敷き詰めを合わせる。 -/
theorem union (h₁ : Tiles a b R₁ T₁) (h₂ : Tiles a b R₂ T₂) (hd : Disjoint R₁ R₂) :
    Tiles a b (R₁ ∪ R₂) (T₁ ∪ T₂) := by
  rw [Finset.disjoint_left] at hd
  constructor
  · intro β hβ c hc
    rcases Finset.mem_union.mp hβ with h | h
    · exact Finset.mem_union_left _ (h₁.1 β h hc)
    · exact Finset.mem_union_right _ (h₂.1 β h hc)
  · intro c hc
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · obtain ⟨β, ⟨hβ, hβc⟩, huniq⟩ := h₁.2 c hc1
      refine ⟨β, ⟨Finset.mem_union_left _ hβ, hβc⟩, ?_⟩
      rintro γ ⟨hγ, hγc⟩
      rcases Finset.mem_union.mp hγ with h | h
      · exact huniq γ ⟨h, hγc⟩
      · exact absurd (h₂.1 γ h hγc) (hd hc1)
    · obtain ⟨β, ⟨hβ, hβc⟩, huniq⟩ := h₂.2 c hc2
      refine ⟨β, ⟨Finset.mem_union_right _ hβ, hβc⟩, ?_⟩
      rintro γ ⟨hγ, hγc⟩
      rcases Finset.mem_union.mp hγ with h | h
      · exact absurd hc2 (fun h2 => hd (h₁.1 γ h hγc) h2)
      · exact huniq γ ⟨h, hγc⟩

/-- 敷き詰めから、ある部分領域をちょうど敷き詰めている部分を取り除く。 -/
theorem sdiff {RS : Finset Cell} (h : Tiles a b R T) (hS : S ⊆ T) (hSR : Tiles a b RS S) :
    Tiles a b (R \ RS) (T \ S) := by
  constructor
  · intro β hβ c hc
    rw [Finset.mem_sdiff] at hβ ⊢
    refine ⟨h.1 β hβ.1 hc, fun hcS => ?_⟩
    obtain ⟨γ, ⟨hγ, hγc⟩, -⟩ := hSR.2 c hcS
    obtain ⟨δ, -, huniq⟩ := h.2 c (h.1 β hβ.1 hc)
    have e1 := huniq β ⟨hβ.1, hc⟩
    have e2 := huniq γ ⟨hS hγ, hγc⟩
    exact hβ.2 (by rw [e1, ← e2]; exact hγ)
  · intro c hc
    rw [Finset.mem_sdiff] at hc
    obtain ⟨β, ⟨hβ, hβc⟩, huniq⟩ := h.2 c hc.1
    refine ⟨β, ⟨Finset.mem_sdiff.mpr ⟨hβ, fun hβS => hc.2 (hSR.1 β hβS hβc)⟩, hβc⟩, ?_⟩
    rintro γ ⟨hγ, hγc⟩
    exact huniq γ ⟨(Finset.mem_sdiff.mp hγ).1, hγc⟩

theorem congr {R' : Finset Cell} (h : Tiles a b R T) (e : R' = R) : Tiles a b R' T := e ▸ h

/-- 左右に並ぶ二つの長方形の埋め方を合わせる。 -/
theorem hjoin {y x H W W₁ W₂ : ℕ} {T₁ T₂ : Finset Brick} (h₁ : Tiles a b (rect y x H W₁) T₁)
    (h₂ : Tiles a b (rect y (x + W₁) H W₂) T₂) (e : W = W₁ + W₂) :
    Tiles a b (rect y x H W) (T₁ ∪ T₂) := by
  refine (h₁.union h₂ ?_).congr ?_
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [mem_rect] at h1 h2; omega
  · ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_rect]; omega

/-- 上下に並ぶ二つの長方形の埋め方を合わせる。 -/
theorem vjoin {y x H H₁ H₂ W : ℕ} {T₁ T₂ : Finset Brick} (h₁ : Tiles a b (rect y x H₁ W) T₁)
    (h₂ : Tiles a b (rect (y + H₁) x H₂ W) T₂) (e : H = H₁ + H₂) :
    Tiles a b (rect y x H W) (T₁ ∪ T₂) := by
  refine (h₁.union h₂ ?_).congr ?_
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [mem_rect] at h1 h2; omega
  · ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_rect]; omega

/-- 長方形の領域を敷き詰めているブロックは、その長方形に収まる。 -/
theorem inside_rect (ha : 0 < a) (hb : 0 < b) {y x H W : ℕ} (h : Tiles a b (rect y x H W) S)
    {β : Brick} (hβ : β ∈ S) :
    y ≤ β.row ∧ β.row + β.height a b ≤ y + H ∧ x ≤ β.col ∧ β.col + β.width a b ≤ x + W := by
  have h1 := height_pos ha hb β; have h2 := width_pos ha hb β
  have c1 := mem_rect.mp (h.1 β hβ (corner_mem_cells ha hb β))
  have hmem : (β.row + β.height a b - 1, β.col + β.width a b - 1) ∈ β.cells a b := by
    rw [mem_cells]; omega
  have c2 := mem_rect.mp (h.1 β hβ hmem)
  omega

end Tiles

/-! ## 同じ向きのブロックを格子状に並べる -/

/-- 向き `ρ` のブロックを、左上を `(y, x)` として縦 `p` 枚・横 `q` 枚の格子状に並べたもの。 -/
def fill (a b : ℕ) (ρ : Bool) (y x p q : ℕ) : Finset Brick :=
  (Finset.range p ×ˢ Finset.range q).image
    (fun ij : ℕ × ℕ => (⟨y + hgt a b ρ * ij.1, x + wid a b ρ * ij.2, ρ⟩ : Brick))

theorem mem_fill {ρ : Bool} {y x p q : ℕ} {β : Brick} :
    β ∈ fill a b ρ y x p q ↔
      ∃ i, i < p ∧ ∃ j, j < q ∧ β = ⟨y + hgt a b ρ * i, x + wid a b ρ * j, ρ⟩ := by
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    exact ⟨i, hij.1, j, hij.2, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, j), by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨hi, hj⟩, rfl⟩

theorem mk_mem_fill {ρ : Bool} {y x p q Y X i j : ℕ} (hi : i < p) (hj : j < q)
    (hY : Y = y + hgt a b ρ * i) (hX : X = x + wid a b ρ * j) :
    (⟨Y, X, ρ⟩ : Brick) ∈ fill a b ρ y x p q :=
  mem_fill.mpr ⟨i, hi, j, hj, by rw [hY, hX]⟩

theorem rot_of_mem_fill {ρ : Bool} {y x p q : ℕ} {β : Brick} (h : β ∈ fill a b ρ y x p q) :
    β.rot = ρ := by
  obtain ⟨i, -, j, -, rfl⟩ := mem_fill.mp h; rfl

theorem mul_succ_le {h i p : ℕ} (hi : i < p) : h * i + h ≤ h * p := by
  have := Nat.mul_le_mul_left h (show i + 1 ≤ p from hi)
  rw [Nat.mul_succ] at this; exact this

theorem div_unique_aux {h i u : ℕ} (h1 : h * i ≤ u) (h2 : u < h * i + h) : u / h = i := by
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm]; exact h1
  · rw [Nat.add_mul, one_mul, mul_comm]; exact h2

/-- 格子状に並べたブロックは、長方形 `(hgt * p) × (wid * q)` をちょうど敷き詰める。 -/
theorem tiles_fill (ha : 0 < a) (hb : 0 < b) (ρ : Bool) (y x p q : ℕ) :
    Tiles a b (rect y x (hgt a b ρ * p) (wid a b ρ * q)) (fill a b ρ y x p q) := by
  have hh := hgt_pos ha hb ρ
  have hw := wid_pos ha hb ρ
  constructor
  · rintro β hβ ⟨u, v⟩ hc
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_fill.mp hβ
    rw [mem_cells] at hc
    simp only [height_mk, width_mk] at hc
    have := mul_succ_le (h := hgt a b ρ) hi
    have := mul_succ_le (h := wid a b ρ) hj
    rw [mem_rect]; omega
  · rintro ⟨u, v⟩ hc
    rw [mem_rect] at hc
    have e1 := Nat.div_add_mod (u - y) (hgt a b ρ)
    have l1 := Nat.mod_lt (u - y) hh
    have e2 := Nat.div_add_mod (v - x) (wid a b ρ)
    have l2 := Nat.mod_lt (v - x) hw
    have hi : (u - y) / hgt a b ρ < p := by
      rw [Nat.div_lt_iff_lt_mul hh, mul_comm]; omega
    have hj : (v - x) / wid a b ρ < q := by
      rw [Nat.div_lt_iff_lt_mul hw, mul_comm]; omega
    refine ⟨⟨y + hgt a b ρ * ((u - y) / hgt a b ρ), x + wid a b ρ * ((v - x) / wid a b ρ), ρ⟩,
      ⟨mk_mem_fill hi hj rfl rfl, ?_⟩, ?_⟩
    · rw [mem_cells]; simp only [height_mk, width_mk]; omega
    · rintro γ ⟨hγ, hγc⟩
      obtain ⟨i', hi', j', hj', rfl⟩ := mem_fill.mp hγ
      rw [mem_cells] at hγc
      simp only [height_mk, width_mk] at hγc
      have ei : (u - y) / hgt a b ρ = i' := div_unique_aux (by omega) (by omega)
      have ej : (v - x) / wid a b ρ = j' := div_unique_aux (by omega) (by omega)
      rw [ei, ej]

/-- 縦線 `k` が格子の継ぎ目でなければ、格子のあるブロックがまたぐ。 -/
theorem fill_crossesV (ha : 0 < a) (hb : 0 < b) {ρ : Bool} {y x p q k : ℕ} (hp : 0 < p)
    (h1 : x < k) (h2 : k < x + wid a b ρ * q) (hnd : ¬ wid a b ρ ∣ (k - x)) :
    ∃ β ∈ fill a b ρ y x p q, β.CrossesV a b k := by
  have hw := wid_pos ha hb ρ
  have e2 := Nat.div_add_mod (k - x) (wid a b ρ)
  have l2 := Nat.mod_lt (k - x) hw
  have hne : (k - x) % wid a b ρ ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hj : (k - x) / wid a b ρ < q := by
    rw [Nat.div_lt_iff_lt_mul hw, mul_comm]; omega
  refine ⟨⟨y + hgt a b ρ * 0, x + wid a b ρ * ((k - x) / wid a b ρ), ρ⟩,
    mk_mem_fill hp hj rfl rfl, ?_⟩
  simp only [Brick.CrossesV, width_mk]
  omega

/-- 横線 `k` が格子の継ぎ目でなければ、格子のあるブロックがまたぐ。 -/
theorem fill_crossesH (ha : 0 < a) (hb : 0 < b) {ρ : Bool} {y x p q k : ℕ} (hq : 0 < q)
    (h1 : y < k) (h2 : k < y + hgt a b ρ * p) (hnd : ¬ hgt a b ρ ∣ (k - y)) :
    ∃ β ∈ fill a b ρ y x p q, β.CrossesH a b k := by
  have hh := hgt_pos ha hb ρ
  have e2 := Nat.div_add_mod (k - y) (hgt a b ρ)
  have l2 := Nat.mod_lt (k - y) hh
  have hne : (k - y) % hgt a b ρ ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hi : (k - y) / hgt a b ρ < p := by
    rw [Nat.div_lt_iff_lt_mul hh, mul_comm]; omega
  refine ⟨⟨y + hgt a b ρ * ((k - y) / hgt a b ρ), x + wid a b ρ * 0, ρ⟩,
    mk_mem_fill hi hq rfl rfl, ?_⟩
  simp only [Brick.CrossesH, height_mk]
  omega

/-- 格子の一部分は、もとの格子に含まれる。 -/
theorem fill_subset_fill {ρ : Bool} {y x p q y' x' p' q' i₀ j₀ : ℕ}
    (hy : y' = y + hgt a b ρ * i₀) (hx : x' = x + wid a b ρ * j₀)
    (hp : i₀ + p' ≤ p) (hq : j₀ + q' ≤ q) :
    fill a b ρ y' x' p' q' ⊆ fill a b ρ y x p q := by
  intro β hβ
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_fill.mp hβ
  refine mk_mem_fill (i := i₀ + i) (j := j₀ + j) (by omega) (by omega) ?_ ?_
  · rw [hy, Nat.mul_add, Nat.add_assoc]
  · rw [hx, Nat.mul_add, Nat.add_assoc]

/-! ### 向きごとに書き直したもの

`A` 型 = 回したブロック (`rot = true`、横 `a`・縦 `b`)、
`B` 型 = 回していないブロック (`rot = false`、横 `b`・縦 `a`)。 -/

theorem tiles_fillA (ha : 0 < a) (hb : 0 < b) {y x p q H W : ℕ} (hH : H = b * p) (hW : W = a * q) :
    Tiles a b (rect y x H W) (fill a b true y x p q) := by
  rw [hH, hW]; exact tiles_fill ha hb true y x p q

theorem tiles_fillB (ha : 0 < a) (hb : 0 < b) {y x p q H W : ℕ} (hH : H = a * p) (hW : W = b * q) :
    Tiles a b (rect y x H W) (fill a b false y x p q) := by
  rw [hH, hW]; exact tiles_fill ha hb false y x p q

theorem fillA_crossesV (ha : 0 < a) (hb : 0 < b) {y x p q k : ℕ} (hp : 0 < p)
    (h1 : x < k) (h2 : k < x + a * q) (hnd : ¬ a ∣ (k - x)) :
    ∃ β ∈ fill a b true y x p q, β.CrossesV a b k :=
  fill_crossesV ha hb (ρ := true) hp h1 h2 hnd

theorem fillA_crossesH (ha : 0 < a) (hb : 0 < b) {y x p q k : ℕ} (hq : 0 < q)
    (h1 : y < k) (h2 : k < y + b * p) (hnd : ¬ b ∣ (k - y)) :
    ∃ β ∈ fill a b true y x p q, β.CrossesH a b k :=
  fill_crossesH ha hb (ρ := true) hq h1 h2 hnd

theorem fillB_crossesV (ha : 0 < a) (hb : 0 < b) {y x p q k : ℕ} (hp : 0 < p)
    (h1 : x < k) (h2 : k < x + b * q) (hnd : ¬ b ∣ (k - x)) :
    ∃ β ∈ fill a b false y x p q, β.CrossesV a b k :=
  fill_crossesV ha hb (ρ := false) hp h1 h2 hnd

theorem fillB_crossesH (ha : 0 < a) (hb : 0 < b) {y x p q k : ℕ} (hq : 0 < q)
    (h1 : y < k) (h2 : k < y + a * p) (hnd : ¬ a ∣ (k - y)) :
    ∃ β ∈ fill a b false y x p q, β.CrossesH a b k :=
  fill_crossesH ha hb (ρ := false) hq h1 h2 hnd

theorem mkA_mem_fill {y x p q Y X i j : ℕ} (hi : i < p) (hj : j < q)
    (hY : Y = y + b * i) (hX : X = x + a * j) :
    (⟨Y, X, true⟩ : Brick) ∈ fill a b true y x p q :=
  mk_mem_fill hi hj hY hX

theorem mkB_mem_fill {y x p q Y X i j : ℕ} (hi : i < p) (hj : j < q)
    (hY : Y = y + a * i) (hX : X = x + b * j) :
    (⟨Y, X, false⟩ : Brick) ∈ fill a b false y x p q :=
  mk_mem_fill hi hj hY hX

theorem mem_fillA {y x p q : ℕ} {β : Brick} :
    β ∈ fill a b true y x p q ↔ ∃ i, i < p ∧ ∃ j, j < q ∧ β = ⟨y + b * i, x + a * j, true⟩ :=
  mem_fill

theorem fillA_subset_fillA {y x p q y' x' p' q' : ℕ} (i₀ j₀ : ℕ)
    (hy : y' = y + b * i₀) (hx : x' = x + a * j₀) (hp : i₀ + p' ≤ p) (hq : j₀ + q' ≤ q) :
    fill a b true y' x' p' q' ⊆ fill a b true y x p q :=
  fill_subset_fill hy hx hp hq

/-! ### 割り切れなさの小さな補題 -/

theorem not_dvd_of_between {w u : ℕ} (h0 : 0 < u) (h1 : u < w) : ¬ w ∣ u :=
  Nat.not_dvd_of_pos_of_lt h0 h1

/-- `a`, `b` が互いに素で `a ∣ u`, `b ∣ u`, `0 < u < a b` となることはない。 -/
theorem no_common_multiple (hab : Nat.Coprime a b) {u : ℕ} (h0 : 0 < u) (h1 : u < a * b)
    (ha : a ∣ u) (hb : b ∣ u) : False :=
  absurd (Nat.le_of_dvd h0 (hab.mul_dvd_of_dvd_of_dvd ha hb)) (by omega)

end BrickFaultFree
