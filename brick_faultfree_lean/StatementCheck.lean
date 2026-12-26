/-
論文の文面の検査。`lake env lean StatementCheck.lean` で実行する。

論文の第 10 節に引用した定義と定理を、同じ文面で書き直し、ライブラリのものと一致することを Lean に確かめさせる。
* 定義は、`rfl` (定義を展開すれば同じになること) で確かめる。`Brick` は、項目が `row`, `col`, `rot` だけであることを確かめる。
* 定理は、ここに見えている仮定だけから、ライブラリの定理を使って導けることを確かめる。
  ライブラリの側に仮定が隠れて加わっていれば、エラーになる。
どこかが違えばエラーで止まる。何も表示されずに終われば成功である。
何が証明されたかを知るには、このファイルの `variable` の行と、定義と定理の文だけを読めばよい。
-/
import BrickFaultFree

namespace PaperStatement

abbrev Cell := ℕ × ℕ

example : @Cell = @BrickFaultFree.Cell := rfl

def board (m n : ℕ) : Finset Cell :=
  Finset.range m ×ˢ Finset.range n

example : @board = @BrickFaultFree.board := rfl

/-- 論文の `structure Brick`。項目は `row`, `col` (自然数) と `rot` (真偽値) だけである。 -/
abbrev Brick := BrickFaultFree.Brick

example : ℕ → ℕ → Bool → Brick := fun r c t => { row := r, col := c, rot := t }
example (r c : ℕ) (t : Bool) : (⟨r, c, t⟩ : Brick).row = r ∧ (⟨r, c, t⟩ : Brick).col = c ∧
    (⟨r, c, t⟩ : Brick).rot = t := ⟨rfl, rfl, rfl⟩
example (β : Brick) : β = ⟨β.row, β.col, β.rot⟩ := rfl

def Brick.height (a b : ℕ) (β : Brick) : ℕ := if β.rot then b else a

example : @Brick.height = @BrickFaultFree.Brick.height := rfl

def Brick.width (a b : ℕ) (β : Brick) : ℕ := if β.rot then a else b

example : @Brick.width = @BrickFaultFree.Brick.width := rfl

def Brick.cells (a b : ℕ) (β : Brick) : Finset Cell :=
  Finset.Ico β.row (β.row + β.height a b) ×ˢ
    Finset.Ico β.col (β.col + β.width a b)

example : @Brick.cells = @BrickFaultFree.Brick.cells := rfl

def IsTiling (a b m n : ℕ) (T : Finset Brick) : Prop :=
  (∀ β ∈ T, β.cells a b ⊆ board m n) ∧
  (∀ c ∈ board m n, ∃! β, β ∈ T ∧ c ∈ β.cells a b)

example : @IsTiling = @BrickFaultFree.IsTiling := rfl

def Brick.CrossesV (a b : ℕ) (β : Brick) (k : ℕ) : Prop :=
  β.col < k ∧ k < β.col + β.width a b

example : @Brick.CrossesV = @BrickFaultFree.Brick.CrossesV := rfl

def Brick.CrossesH (a b : ℕ) (β : Brick) (k : ℕ) : Prop :=
  β.row < k ∧ k < β.row + β.height a b

example : @Brick.CrossesH = @BrickFaultFree.Brick.CrossesH := rfl

def FaultFree (a b m n : ℕ) (T : Finset Brick) : Prop :=
  (∀ k, 0 < k → k < n → ∃ β ∈ T, β.CrossesV a b k) ∧
  (∀ k, 0 < k → k < m → ∃ β ∈ T, β.CrossesH a b k)

example : @FaultFree = @BrickFaultFree.FaultFree := rfl

def HasFaultFreeTiling (a b m n : ℕ) : Prop :=
  ∃ T : Finset Brick, IsTiling a b m n T ∧ FaultFree a b m n T

example : @HasFaultFreeTiling = @BrickFaultFree.HasFaultFreeTiling := rfl

def TwoPosReps (a b n : ℕ) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : ℕ, 0 < x₁ ∧ 0 < y₁ ∧ 0 < x₂ ∧ 0 < y₂ ∧
    (x₁ ≠ x₂ ∨ y₁ ≠ y₂) ∧ a * x₁ + b * y₁ = n ∧ a * x₂ + b * y₂ = n

example : @TwoPosReps = @BrickFaultFree.TwoPosReps := rfl

def GrahamCondition (a b m n : ℕ) : Prop :=
  (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧
  TwoPosReps a b m ∧ TwoPosReps a b n ∧
  ¬(((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ m = 6 ∧ n = 6)

example : @GrahamCondition = @BrickFaultFree.GrahamCondition := rfl

def GeneralCondition (a b m n : ℕ) : Prop :=
  (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧
  TwoPosReps a b m ∧ TwoPosReps a b n ∧
  ¬((b = 2 * a ∧ m = 6 * a ∧ n = 6 * a) ∨
    (a = 2 * b ∧ m = 6 * b ∧ n = 6 * b))

example : @GeneralCondition = @BrickFaultFree.GeneralCondition := rfl

variable {a b m n : ℕ}

theorem hasFaultFreeTiling_iff (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hne : a ≠ b) (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨ GrahamCondition a b m n :=
  BrickFaultFree.hasFaultFreeTiling_iff ha hb hab hne hm hn

theorem exists_nontrivial_faultFree_iff (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hne : a ≠ b) :
    (∃ T : Finset Brick, IsTiling a b m n T ∧ FaultFree a b m n T ∧
      2 ≤ T.card) ↔ GrahamCondition a b m n :=
  BrickFaultFree.exists_nontrivial_faultFree_iff ha hb hab hne

theorem hasFaultFreeTiling_iff_all (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨
        (a ≠ b ∧ GeneralCondition a b m n) :=
  BrickFaultFree.hasFaultFreeTiling_iff_all ha hb hm hn

/-! 論文の第 10.2 節に引用した、敷き詰めを作る手順の正しさ。`build` の定義は `Algorithm.lean` にある。 -/

abbrev Layout := Finset Brick × ℕ

example : @Layout = @BrickFaultFree.Layout := rfl

abbrev build : ℕ → ℕ → ℕ → ℕ → Option Layout := BrickFaultFree.build

theorem build_isSome_iff (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hn : 0 < n) :
    (build a b m n).isSome = true ↔ HasFaultFreeTiling a b m n :=
  BrickFaultFree.build_isSome_iff ha hb hm hn

theorem build_spec (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hn : 0 < n) {S : Layout}
    (h : build a b m n = some S) :
    IsTiling a b m n S.1 ∧ FaultFree a b m n S.1 ∧
      S.1.card ≤ S.2 ∧ 2 * S.2 < 3 * S.1.card :=
  BrickFaultFree.build_spec ha hb hm hn h

/-! 論文の系 1.5 (面積が最小の盤面)。 -/

def HasNontrivialTiling (a b m n : ℕ) : Prop :=
  ∃ T : Finset Brick, IsTiling a b m n T ∧ FaultFree a b m n T ∧ 2 ≤ T.card

example : @HasNontrivialTiling = @BrickFaultFree.HasNontrivialTiling := rfl

theorem minimal_board_iff (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hne : a ≠ b) :
    (HasNontrivialTiling a b m n ∧
      ∀ m' n', HasNontrivialTiling a b m' n' → m * n ≤ m' * n') ↔
      (m = 3 * (a * b) ∧ n = a * b + a + b) ∨
      (m = a * b + a + b ∧ n = 3 * (a * b)) :=
  BrickFaultFree.minimal_board_iff ha hb hab hne

end PaperStatement
