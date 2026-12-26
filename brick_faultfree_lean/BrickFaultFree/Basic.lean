import BrickFaultFree.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 基本的な補題: マスの所属、敷き詰めの基本性質、転置、180 度の回転
-/

namespace BrickFaultFree

variable {a b m n : ℕ} {T : Finset Brick} {β β' : Brick}

theorem mem_board {m n i j : ℕ} : (i, j) ∈ board m n ↔ i < m ∧ j < n := by
  simp [board]

theorem mem_cells {i j : ℕ} :
    (i, j) ∈ β.cells a b ↔
      β.row ≤ i ∧ i < β.row + β.height a b ∧ β.col ≤ j ∧ j < β.col + β.width a b := by
  simp [Brick.cells, and_assoc]

theorem height_pos (ha : 0 < a) (hb : 0 < b) (β : Brick) : 0 < β.height a b := by
  unfold Brick.height; split <;> assumption

theorem width_pos (ha : 0 < a) (hb : 0 < b) (β : Brick) : 0 < β.width a b := by
  unfold Brick.width; split <;> assumption

theorem height_eq_of_rot (h : β.rot = β'.rot) : β.height a b = β'.height a b := by
  unfold Brick.height; rw [h]

/-- ブロックは自分の左上のマスを覆う。 -/
theorem corner_mem_cells (ha : 0 < a) (hb : 0 < b) (β : Brick) :
    (β.row, β.col) ∈ β.cells a b := by
  have := height_pos ha hb β; have := width_pos ha hb β
  rw [mem_cells]; omega

namespace IsTiling

/-- 盤面のどのマスも、あるブロックに覆われる。 -/
theorem cover (hT : IsTiling a b m n T) {i j : ℕ} (hi : i < m) (hj : j < n) :
    ∃ β ∈ T, (i, j) ∈ β.cells a b := by
  obtain ⟨β, ⟨hβ, hc⟩, -⟩ := hT.2 (i, j) (mem_board.mpr ⟨hi, hj⟩)
  exact ⟨β, hβ, hc⟩

/-- 同じマスを覆う 2 枚のブロックは一致する。 -/
theorem eq_of_mem (hT : IsTiling a b m n T) (hβ : β ∈ T) (hβ' : β' ∈ T) {c : Cell}
    (h : c ∈ β.cells a b) (h' : c ∈ β'.cells a b) : β = β' := by
  obtain ⟨γ, -, huniq⟩ := hT.2 c (hT.1 β hβ h)
  rw [huniq β ⟨hβ, h⟩, huniq β' ⟨hβ', h'⟩]

/-- ブロックは盤面からはみ出さない。 -/
theorem inside (hT : IsTiling a b m n T) (ha : 0 < a) (hb : 0 < b) (hβ : β ∈ T) :
    β.row + β.height a b ≤ m ∧ β.col + β.width a b ≤ n := by
  have h1 := height_pos ha hb β; have h2 := width_pos ha hb β
  have hmem : (β.row + β.height a b - 1, β.col + β.width a b - 1) ∈ β.cells a b := by
    rw [mem_cells]; omega
  have := mem_board.mp (hT.1 β hβ hmem)
  omega

end IsTiling

/-! ## 転置 (行と列の入れ替え) -/

/-- ブロックの転置: 行と列を入れ替え、向きも入れ替える。 -/
def Brick.transpose (β : Brick) : Brick := ⟨β.col, β.row, !β.rot⟩

@[simp] theorem Brick.transpose_transpose (β : Brick) : β.transpose.transpose = β := by
  cases β; simp [Brick.transpose]

theorem Brick.transpose_injective : Function.Injective Brick.transpose := by
  intro β β' h
  have := congrArg Brick.transpose h
  simpa using this

@[simp] theorem Brick.transpose_height (β : Brick) :
    β.transpose.height a b = β.width a b := by
  cases β with | mk r c ρ => cases ρ <;> simp [Brick.transpose, Brick.height, Brick.width]

@[simp] theorem Brick.transpose_width (β : Brick) :
    β.transpose.width a b = β.height a b := by
  cases β with | mk r c ρ => cases ρ <;> simp [Brick.transpose, Brick.height, Brick.width]

@[simp] theorem Brick.transpose_row (β : Brick) : β.transpose.row = β.col := rfl
@[simp] theorem Brick.transpose_col (β : Brick) : β.transpose.col = β.row := rfl
@[simp] theorem Brick.transpose_rot (β : Brick) : β.transpose.rot = !β.rot := rfl

theorem mem_cells_transpose {i j : ℕ} :
    (i, j) ∈ β.transpose.cells a b ↔ (j, i) ∈ β.cells a b := by
  rw [mem_cells, mem_cells]
  simp only [Brick.transpose_row, Brick.transpose_col, Brick.transpose_height,
    Brick.transpose_width]
  tauto

/-- 敷き詰めの転置。 -/
def transposeT (T : Finset Brick) : Finset Brick := T.image Brick.transpose

theorem mem_transposeT {T : Finset Brick} {β : Brick} :
    β ∈ transposeT T ↔ β.transpose ∈ T := by
  unfold transposeT
  constructor
  · intro h
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
    simpa using hγ
  · intro h
    exact Finset.mem_image.mpr ⟨β.transpose, h, by simp⟩

@[simp] theorem transposeT_transposeT (T : Finset Brick) : transposeT (transposeT T) = T := by
  ext β; simp [mem_transposeT]

theorem IsTiling.transpose (hT : IsTiling a b m n T) : IsTiling a b n m (transposeT T) := by
  constructor
  · intro β hβ ⟨i, j⟩ hc
    rw [mem_transposeT] at hβ
    have h1 : (j, i) ∈ β.transpose.cells a b := by
      rw [mem_cells_transpose]; exact hc
    have := mem_board.mp (hT.1 _ hβ h1)
    exact mem_board.mpr ⟨this.2, this.1⟩
  · intro ⟨i, j⟩ hc
    have hc' := mem_board.mp hc
    obtain ⟨β, ⟨hβ, hβc⟩, huniq⟩ := hT.2 (j, i) (mem_board.mpr ⟨hc'.2, hc'.1⟩)
    refine ⟨β.transpose, ⟨mem_transposeT.mpr (by simpa using hβ),
      mem_cells_transpose.mpr hβc⟩, ?_⟩
    rintro γ ⟨hγ, hγc⟩
    have := huniq γ.transpose ⟨mem_transposeT.mp hγ, mem_cells_transpose.mpr hγc⟩
    rw [← this]; simp

theorem FaultFree.transpose (hF : FaultFree a b m n T) : FaultFree a b n m (transposeT T) := by
  constructor
  · intro k hk0 hk
    obtain ⟨β, hβ, h1, h2⟩ := hF.2 k hk0 hk
    exact ⟨β.transpose, mem_transposeT.mpr (by simpa using hβ), by
      simpa [Brick.CrossesV] using And.intro h1 h2⟩
  · intro k hk0 hk
    obtain ⟨β, hβ, h1, h2⟩ := hF.1 k hk0 hk
    exact ⟨β.transpose, mem_transposeT.mpr (by simpa using hβ), by
      simpa [Brick.CrossesH] using And.intro h1 h2⟩

theorem HasFaultFreeTiling.transpose (h : HasFaultFreeTiling a b m n) :
    HasFaultFreeTiling a b n m := by
  obtain ⟨T, hT, hF⟩ := h
  exact ⟨transposeT T, hT.transpose, hF.transpose⟩

theorem hasFaultFreeTiling_comm : HasFaultFreeTiling a b m n ↔ HasFaultFreeTiling a b n m :=
  ⟨HasFaultFreeTiling.transpose, HasFaultFreeTiling.transpose⟩

/-! ## 盤面を 180 度回す -/

/-- `m × n` の盤面を 180 度回したときの、ブロックの移り先。 -/
def Brick.rot180 (a b m n : ℕ) (β : Brick) : Brick :=
  ⟨m - (β.row + β.height a b), n - (β.col + β.width a b), β.rot⟩

/-- 180 度回しても変わらない配置では、縦線と横線の前半 (`2 k ≤ n`, `2 k ≤ m`) だけを調べれば、
切れ目がないことがわかる。縦線 `k` をまたぐブロックを回すと、縦線 `n - k` をまたぐからである。 -/
theorem faultFree_of_rot180 (hin : ∀ β ∈ T, β.row + β.height a b ≤ m ∧ β.col + β.width a b ≤ n)
    (hsym : ∀ β ∈ T, β.rot180 a b m n ∈ T)
    (hV : ∀ k, 0 < k → 2 * k ≤ n → ∃ β ∈ T, β.CrossesV a b k)
    (hH : ∀ k, 0 < k → 2 * k ≤ m → ∃ β ∈ T, β.CrossesH a b k) : FaultFree a b m n T := by
  have hh : ∀ β : Brick, (β.rot180 a b m n).height a b = β.height a b :=
    fun β => height_eq_of_rot rfl
  have hw : ∀ β : Brick, (β.rot180 a b m n).width a b = β.width a b := fun β => rfl
  constructor
  · intro k hk0 hk
    by_cases h : 2 * k ≤ n
    · exact hV k hk0 h
    · obtain ⟨β, hβ, h1, h2⟩ := hV (n - k) (by omega) (by omega)
      have := hin β hβ
      refine ⟨_, hsym β hβ, ?_, ?_⟩
      · show n - (β.col + β.width a b) < k
        omega
      · rw [hw]
        show k < n - (β.col + β.width a b) + β.width a b
        omega
  · intro k hk0 hk
    by_cases h : 2 * k ≤ m
    · exact hH k hk0 h
    · obtain ⟨β, hβ, h1, h2⟩ := hH (m - k) (by omega) (by omega)
      have := hin β hβ
      refine ⟨_, hsym β hβ, ?_, ?_⟩
      · show m - (β.row + β.height a b) < k
        omega
      · rw [hh]
        show k < m - (β.row + β.height a b) + β.height a b
        omega

/-! ## `a` と `b` の入れ替え -/

/-- ブロックの向きの付け替え (`a×b` ブロックを `b×a` ブロックとして見直す)。 -/
def Brick.swap (β : Brick) : Brick := ⟨β.row, β.col, !β.rot⟩

@[simp] theorem Brick.swap_swap (β : Brick) : β.swap.swap = β := by
  cases β; simp [Brick.swap]

@[simp] theorem Brick.swap_row (β : Brick) : β.swap.row = β.row := rfl
@[simp] theorem Brick.swap_col (β : Brick) : β.swap.col = β.col := rfl
@[simp] theorem Brick.swap_rot (β : Brick) : β.swap.rot = !β.rot := rfl

@[simp] theorem Brick.swap_height (β : Brick) : β.swap.height b a = β.height a b := by
  cases β with | mk r c ρ => cases ρ <;> simp [Brick.swap, Brick.height]

@[simp] theorem Brick.swap_width (β : Brick) : β.swap.width b a = β.width a b := by
  cases β with | mk r c ρ => cases ρ <;> simp [Brick.swap, Brick.width]

@[simp] theorem Brick.swap_cells (β : Brick) : β.swap.cells b a = β.cells a b := by
  unfold Brick.cells
  rw [Brick.swap_height, Brick.swap_width]
  rfl

def swapT (T : Finset Brick) : Finset Brick := T.image Brick.swap

theorem mem_swapT {T : Finset Brick} {β : Brick} : β ∈ swapT T ↔ β.swap ∈ T := by
  unfold swapT
  constructor
  · intro h
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
    simpa using hγ
  · intro h
    exact Finset.mem_image.mpr ⟨β.swap, h, by simp⟩

theorem IsTiling.swap (hT : IsTiling a b m n T) : IsTiling b a m n (swapT T) := by
  constructor
  · intro β hβ
    rw [mem_swapT] at hβ
    have := hT.1 _ hβ
    rwa [Brick.swap_cells] at this
  · intro c hc
    obtain ⟨β, ⟨hβ, hβc⟩, huniq⟩ := hT.2 c hc
    refine ⟨β.swap, ⟨mem_swapT.mpr (by simpa using hβ), by rwa [Brick.swap_cells]⟩, ?_⟩
    rintro γ ⟨hγ, hγc⟩
    have := huniq γ.swap ⟨mem_swapT.mp hγ, by rwa [Brick.swap_cells]⟩
    rw [← this]; simp

theorem FaultFree.swap (hF : FaultFree a b m n T) : FaultFree b a m n (swapT T) := by
  constructor
  · intro k hk0 hk
    obtain ⟨β, hβ, h1, h2⟩ := hF.1 k hk0 hk
    exact ⟨β.swap, mem_swapT.mpr (by simpa using hβ), by
      simpa [Brick.CrossesV] using And.intro h1 h2⟩
  · intro k hk0 hk
    obtain ⟨β, hβ, h1, h2⟩ := hF.2 k hk0 hk
    exact ⟨β.swap, mem_swapT.mpr (by simpa using hβ), by
      simpa [Brick.CrossesH] using And.intro h1 h2⟩

theorem HasFaultFreeTiling.swap (h : HasFaultFreeTiling a b m n) :
    HasFaultFreeTiling b a m n := by
  obtain ⟨T, hT, hF⟩ := h
  exact ⟨swapT T, hT.swap, hF.swap⟩

theorem hasFaultFreeTiling_swap : HasFaultFreeTiling a b m n ↔ HasFaultFreeTiling b a m n :=
  ⟨HasFaultFreeTiling.swap, HasFaultFreeTiling.swap⟩

end BrickFaultFree
