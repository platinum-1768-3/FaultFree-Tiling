import BrickFaultFree.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# 互いに素でない場合の帰着: 縦横の拡大

`a×b` ブロックの `d` 倍の `da×db` ブロックによる敷き詰めは、`a×b` ブロックによる敷き詰めを
縦横とも `d` 倍に拡大したものにかぎる。切れ目の有無もこの対応で保たれる。
したがって `a`, `b` の最大公約数で割って、互いに素な場合に帰着できる。
-/

namespace BrickFaultFree

variable {a b m n d : ℕ} {T : Finset Brick}

/-! ## ブロックの位置は公約数の倍数 -/

/-- `d` が `a` と `b` を割り切れば、敷き詰めの各ブロックの左端の列は `d` の倍数。 -/
theorem IsTiling.dvd_col (ha : 0 < a) (hb : 0 < b) (hda : d ∣ a) (hdb : d ∣ b)
    (hT : IsTiling a b m n T) : ∀ β ∈ T, d ∣ β.col := by
  have key : ∀ c, ∀ β ∈ T, β.col = c → d ∣ c := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro β hβ hc
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0]; exact dvd_zero d
      · have hin := hT.inside ha hb hβ
        have hh := height_pos ha hb β
        have hw := width_pos ha hb β
        -- 左隣のマスを覆うブロック γ は、ちょうど β の左端で終わる
        obtain ⟨γ, hγ, hγc⟩ := hT.cover (show β.row < m by omega) (show c - 1 < n by omega)
        rw [mem_cells] at hγc
        have hend : γ.col + γ.width a b = c := by
          by_contra hne
          have e : γ = β := hT.eq_of_mem hγ hβ (c := (β.row, c))
            (by rw [mem_cells]; omega) (by rw [mem_cells]; omega)
          rw [e] at hγc; omega
        have hwγ := width_pos ha hb γ
        rw [← hend]
        refine Nat.dvd_add (ih γ.col (by omega) γ hγ rfl) ?_
        unfold Brick.width; split <;> assumption
  exact fun β hβ => key β.col β hβ rfl

/-- 上端の行も `d` の倍数。 -/
theorem IsTiling.dvd_row (ha : 0 < a) (hb : 0 < b) (hda : d ∣ a) (hdb : d ∣ b)
    (hT : IsTiling a b m n T) : ∀ β ∈ T, d ∣ β.row := by
  intro β hβ
  have := hT.transpose.dvd_col ha hb hda hdb β.transpose (mem_transposeT.mpr (by simpa using hβ))
  simpa using this

/-- 敷き詰めがあれば、横の長さ `n` は `d` の倍数。 -/
theorem IsTiling.dvd_width (ha : 0 < a) (hb : 0 < b) (hda : d ∣ a) (hdb : d ∣ b)
    (hm : 0 < m) (hn : 0 < n) (hT : IsTiling a b m n T) : d ∣ n := by
  obtain ⟨β, hβ, hc⟩ := hT.cover hm (show n - 1 < n by omega)
  rw [mem_cells] at hc
  have hin := hT.inside ha hb hβ
  have e : n = β.col + β.width a b := by omega
  rw [e]
  refine Nat.dvd_add (hT.dvd_col ha hb hda hdb β hβ) ?_
  unfold Brick.width; split <;> assumption

/-- 敷き詰めがあれば、縦の長さ `m` は `d` の倍数。 -/
theorem IsTiling.dvd_height (ha : 0 < a) (hb : 0 < b) (hda : d ∣ a) (hdb : d ∣ b)
    (hm : 0 < m) (hn : 0 < n) (hT : IsTiling a b m n T) : d ∣ m :=
  hT.transpose.dvd_width ha hb hda hdb hn hm

/-! ## 拡大 -/

/-- ブロックの位置を縦横とも `d` 倍にする。 -/
def Brick.scale (d : ℕ) (β : Brick) : Brick := ⟨d * β.row, d * β.col, β.rot⟩

@[simp] theorem Brick.scale_row (β : Brick) : (β.scale d).row = d * β.row := rfl
@[simp] theorem Brick.scale_col (β : Brick) : (β.scale d).col = d * β.col := rfl
@[simp] theorem Brick.scale_rot (β : Brick) : (β.scale d).rot = β.rot := rfl

@[simp] theorem Brick.scale_height (β : Brick) :
    (β.scale d).height (d * a) (d * b) = d * β.height a b := by
  unfold Brick.height; rw [Brick.scale_rot]; split <;> rfl

@[simp] theorem Brick.scale_width (β : Brick) :
    (β.scale d).width (d * a) (d * b) = d * β.width a b := by
  unfold Brick.width; rw [Brick.scale_rot]; split <;> rfl

theorem Brick.scale_injective (hd : 0 < d) : Function.Injective (Brick.scale d) := by
  rintro ⟨r, c, ρ⟩ ⟨r', c', ρ'⟩ h
  simp only [Brick.scale, Brick.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [Nat.eq_of_mul_eq_mul_left hd h1, Nat.eq_of_mul_eq_mul_left hd h2, h3]

/-- 拡大したブロックがマス `(i, j)` を覆うのは、もとのブロックが `(i / d, j / d)` を覆うとき。 -/
theorem mem_cells_scale (hd : 0 < d) {β : Brick} {i j : ℕ} :
    (i, j) ∈ (β.scale d).cells (d * a) (d * b) ↔ (i / d, j / d) ∈ β.cells a b := by
  rw [mem_cells, mem_cells, Brick.scale_height, Brick.scale_width, Brick.scale_row,
    Brick.scale_col, ← Nat.mul_add, ← Nat.mul_add, Nat.le_div_iff_mul_le hd,
    Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd, Nat.div_lt_iff_lt_mul hd,
    Nat.mul_comm d β.row, Nat.mul_comm d β.col, Nat.mul_comm d (β.row + _),
    Nat.mul_comm d (β.col + _)]

theorem mem_board_scale (hd : 0 < d) {i j : ℕ} :
    (i, j) ∈ board (d * m) (d * n) ↔ (i / d, j / d) ∈ board m n := by
  rw [mem_board, mem_board, Nat.div_lt_iff_lt_mul hd, Nat.div_lt_iff_lt_mul hd,
    Nat.mul_comm d m, Nat.mul_comm d n]

/-- 敷き詰めの拡大。 -/
def scaleT (d : ℕ) (T : Finset Brick) : Finset Brick := T.image (Brick.scale d)

theorem mem_scaleT {β : Brick} : β ∈ scaleT d T ↔ ∃ γ ∈ T, γ.scale d = β := by
  simp [scaleT]

/-- `T` が敷き詰めであることと、その拡大が敷き詰めであることは同値。 -/
theorem isTiling_scale_iff (hd : 0 < d) :
    IsTiling (d * a) (d * b) (d * m) (d * n) (scaleT d T) ↔ IsTiling a b m n T := by
  have hdiv : ∀ i, d * i / d = i := fun i => Nat.mul_div_cancel_left i hd
  constructor
  · intro h
    constructor
    · rintro β hβ ⟨i, j⟩ hc
      have h1 : (d * i, d * j) ∈ (β.scale d).cells (d * a) (d * b) := by
        rw [mem_cells_scale hd, hdiv, hdiv]; exact hc
      have h2 := h.1 _ (mem_scaleT.mpr ⟨β, hβ, rfl⟩) h1
      rwa [mem_board_scale hd, hdiv, hdiv] at h2
    · rintro ⟨i, j⟩ hc
      obtain ⟨β, ⟨hβ, hβc⟩, huniq⟩ := h.2 (d * i, d * j)
        (by rw [mem_board_scale hd, hdiv, hdiv]; exact hc)
      obtain ⟨γ, hγ, rfl⟩ := mem_scaleT.mp hβ
      rw [mem_cells_scale hd, hdiv, hdiv] at hβc
      refine ⟨γ, ⟨hγ, hβc⟩, ?_⟩
      rintro δ ⟨hδ, hδc⟩
      apply Brick.scale_injective hd
      apply huniq
      refine ⟨mem_scaleT.mpr ⟨δ, hδ, rfl⟩, ?_⟩
      rw [mem_cells_scale hd, hdiv, hdiv]; exact hδc
  · intro h
    constructor
    · rintro β hβ ⟨i, j⟩ hc
      obtain ⟨γ, hγ, rfl⟩ := mem_scaleT.mp hβ
      rw [mem_cells_scale hd] at hc
      rw [mem_board_scale hd]
      exact h.1 γ hγ hc
    · rintro ⟨i, j⟩ hc
      rw [mem_board_scale hd] at hc
      obtain ⟨γ, ⟨hγ, hγc⟩, huniq⟩ := h.2 _ hc
      refine ⟨γ.scale d, ⟨mem_scaleT.mpr ⟨γ, hγ, rfl⟩, (mem_cells_scale hd).mpr hγc⟩, ?_⟩
      rintro β ⟨hβ, hβc⟩
      obtain ⟨δ, hδ, rfl⟩ := mem_scaleT.mp hβ
      rw [huniq δ ⟨hδ, (mem_cells_scale hd).mp hβc⟩]

/-- `da×db` ブロックの敷き詰めは、`a×b` ブロックの敷き詰めを `d` 倍に拡大したものである。 -/
theorem exists_eq_scaleT (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) {M N : ℕ}
    (hT : IsTiling (d * a) (d * b) M N T) : ∃ T₀, T = scaleT d T₀ := by
  have hda : 0 < d * a := Nat.mul_pos hd ha
  have hdb : 0 < d * b := Nat.mul_pos hd hb
  refine ⟨T.image (fun β => ⟨β.row / d, β.col / d, β.rot⟩), ?_⟩
  have hback : ∀ β ∈ T, Brick.scale d ⟨β.row / d, β.col / d, β.rot⟩ = β := by
    intro β hβ
    have h1 := hT.dvd_row hda hdb (dvd_mul_right d a) (dvd_mul_right d b) β hβ
    have h2 := hT.dvd_col hda hdb (dvd_mul_right d a) (dvd_mul_right d b) β hβ
    simp only [Brick.scale, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
  ext β
  rw [mem_scaleT]
  constructor
  · intro hβ
    exact ⟨_, Finset.mem_image.mpr ⟨β, hβ, rfl⟩, hback β hβ⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hγ
    rw [hback δ hδ]; exact hδ

theorem crossesV_scale (hd : 0 < d) {β : Brick} {k : ℕ} :
    (β.scale d).CrossesV (d * a) (d * b) (d * k) ↔ β.CrossesV a b k := by
  unfold Brick.CrossesV
  rw [Brick.scale_width, Brick.scale_col, ← Nat.mul_add, Nat.mul_lt_mul_left hd,
    Nat.mul_lt_mul_left hd]

theorem crossesH_scale (hd : 0 < d) {β : Brick} {k : ℕ} :
    (β.scale d).CrossesH (d * a) (d * b) (d * k) ↔ β.CrossesH a b k := by
  unfold Brick.CrossesH
  rw [Brick.scale_height, Brick.scale_row, ← Nat.mul_add, Nat.mul_lt_mul_left hd,
    Nat.mul_lt_mul_left hd]

/-- 切れ目がないことも、拡大で変わらない。
`d` の倍数でない線は、必ずどれかのブロックがまたぐ。 -/
theorem faultFree_scale_iff (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (hT : IsTiling a b m n T) :
    FaultFree (d * a) (d * b) (d * m) (d * n) (scaleT d T) ↔ FaultFree a b m n T := by
  constructor
  · intro h
    constructor
    · intro k hk0 hk
      obtain ⟨β, hβ, hx⟩ := h.1 (d * k) (Nat.mul_pos hd hk0) (Nat.mul_lt_mul_of_pos_left hk hd)
      obtain ⟨γ, hγ, rfl⟩ := mem_scaleT.mp hβ
      exact ⟨γ, hγ, (crossesV_scale hd).mp hx⟩
    · intro k hk0 hk
      obtain ⟨β, hβ, hx⟩ := h.2 (d * k) (Nat.mul_pos hd hk0) (Nat.mul_lt_mul_of_pos_left hk hd)
      obtain ⟨γ, hγ, rfl⟩ := mem_scaleT.mp hβ
      exact ⟨γ, hγ, (crossesH_scale hd).mp hx⟩
  · intro h
    have hS := (isTiling_scale_iff hd).mpr hT
    constructor
    · intro k hk0 hk
      by_cases hdk : d ∣ k
      · obtain ⟨k', rfl⟩ := hdk
        obtain ⟨γ, hγ, hx⟩ := h.1 k' (Nat.pos_of_mul_pos_left hk0) (Nat.lt_of_mul_lt_mul_left hk)
        exact ⟨γ.scale d, mem_scaleT.mpr ⟨γ, hγ, rfl⟩, (crossesV_scale hd).mpr hx⟩
      · obtain ⟨β, hβ, hc⟩ := hS.cover (Nat.mul_pos hd hm) (show k - 1 < d * n by omega)
        obtain ⟨γ, hγ, rfl⟩ := mem_scaleT.mp hβ
        refine ⟨γ.scale d, hβ, ?_⟩
        rw [mem_cells] at hc
        have hne : k ≠ (γ.scale d).col + (γ.scale d).width (d * a) (d * b) := by
          intro e; apply hdk
          rw [e, Brick.scale_width, Brick.scale_col, ← Nat.mul_add]; exact dvd_mul_right d _
        unfold Brick.CrossesV; omega
    · intro k hk0 hk
      by_cases hdk : d ∣ k
      · obtain ⟨k', rfl⟩ := hdk
        obtain ⟨γ, hγ, hx⟩ := h.2 k' (Nat.pos_of_mul_pos_left hk0) (Nat.lt_of_mul_lt_mul_left hk)
        exact ⟨γ.scale d, mem_scaleT.mpr ⟨γ, hγ, rfl⟩, (crossesH_scale hd).mpr hx⟩
      · obtain ⟨β, hβ, hc⟩ := hS.cover (show k - 1 < d * m by omega) (Nat.mul_pos hd hn)
        obtain ⟨γ, hγ, rfl⟩ := mem_scaleT.mp hβ
        refine ⟨γ.scale d, hβ, ?_⟩
        rw [mem_cells] at hc
        have hne : k ≠ (γ.scale d).row + (γ.scale d).height (d * a) (d * b) := by
          intro e; apply hdk
          rw [e, Brick.scale_height, Brick.scale_row, ← Nat.mul_add]; exact dvd_mul_right d _
        unfold Brick.CrossesH; omega

/-- 縦横とブロックをいっせいに `d` 倍しても、切れ目のない敷き詰めの有無は変わらない。 -/
theorem hasFaultFreeTiling_scale_iff (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling (d * a) (d * b) (d * m) (d * n) ↔ HasFaultFreeTiling a b m n := by
  constructor
  · rintro ⟨T, hT, hF⟩
    obtain ⟨T₀, rfl⟩ := exists_eq_scaleT ha hb hd hT
    have hT₀ := (isTiling_scale_iff hd).mp hT
    exact ⟨T₀, hT₀, (faultFree_scale_iff hd hm hn hT₀).mp hF⟩
  · rintro ⟨T, hT, hF⟩
    exact ⟨scaleT d T, (isTiling_scale_iff hd).mpr hT, (faultFree_scale_iff hd hm hn hT).mpr hF⟩

/-- **互いに素な場合への帰着**。`d` を `a`, `b` の最大公約数とする。
`m × n` の盤面に `a×b` ブロックの切れ目のない敷き詰めがあるのは、`d` が `m` と `n` を割り切り、
`(m/d) × (n/d)` の盤面に `(a/d)×(b/d)` ブロックの切れ目のない敷き詰めがあるとき、
かつそのときに限る。 -/
theorem hasFaultFreeTiling_iff_div_gcd (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      Nat.gcd a b ∣ m ∧ Nat.gcd a b ∣ n ∧
        HasFaultFreeTiling (a / Nat.gcd a b) (b / Nat.gcd a b)
          (m / Nat.gcd a b) (n / Nat.gcd a b) := by
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hda := Nat.gcd_dvd_left a b
  have hdb := Nat.gcd_dvd_right a b
  have key : ∀ {m n : ℕ}, 0 < m → 0 < n → Nat.gcd a b ∣ m → Nat.gcd a b ∣ n →
      (HasFaultFreeTiling a b m n ↔ HasFaultFreeTiling (a / Nat.gcd a b) (b / Nat.gcd a b)
          (m / Nat.gcd a b) (n / Nat.gcd a b)) := by
    intro m n hm hn hdm hdn
    have h := hasFaultFreeTiling_scale_iff (d := Nat.gcd a b)
      (Nat.div_pos (Nat.le_of_dvd ha hda) hd) (Nat.div_pos (Nat.le_of_dvd hb hdb) hd) hd
      (Nat.div_pos (Nat.le_of_dvd hm hdm) hd) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd)
    rwa [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb, Nat.mul_div_cancel' hdm,
      Nat.mul_div_cancel' hdn] at h
  constructor
  · intro h
    obtain ⟨T, hT, -⟩ := id h
    have hdm := hT.dvd_height ha hb hda hdb hm hn
    have hdn := hT.dvd_width ha hb hda hdb hm hn
    exact ⟨hdm, hdn, (key hm hn hdm hdn).mp h⟩
  · rintro ⟨hdm, hdn, h⟩
    exact (key hm hn hdm hdn).mpr h

end BrickFaultFree
