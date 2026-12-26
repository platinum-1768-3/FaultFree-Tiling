import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# 定義: 盤面・a×b ブロック・敷き詰め・切れ目

このファイルには定義だけを置く。主定理 (`Main.lean` の `hasFaultFreeTiling_iff`) と、
すべての正の整数についての判定 (`General.lean` の `hasFaultFreeTiling_iff_all`) が
何を主張しているかは、このファイルを読めば分かるようにしてある。

定義は `a = 0` や `b = 0` でも書けるが、面積 0 のブロックが線をまたぐことになって意味をなさない。
主な定理はどれも `0 < a`, `0 < b` を仮定する。

English: This file contains only definitions. Together with the statements of
`hasFaultFreeTiling_iff` (`Main.lean`) and `hasFaultFreeTiling_iff_all` (`General.lean`),
it is all one has to read to know what is claimed.
-/

namespace BrickFaultFree

/-- マス。`(行, 列)` で表し、行も列も 0 から数える。
English: a cell `(row, column)`, both counted from 0. -/
abbrev Cell := ℕ × ℕ

/-- 縦 `m` マス・横 `n` マスの盤面。行 `i < m`、列 `j < n` のマス `(i, j)` の全体。
English: the board with `m` rows and `n` columns. -/
def board (m n : ℕ) : Finset Cell :=
  Finset.range m ×ˢ Finset.range n

/-- ブロックの置き方。左上のマスが `(row, col)`。
`rot = false` なら縦 `a`・横 `b` (行が `a` 個、列が `b` 個) に置く。
`rot = true` なら 90 度回して、縦 `b`・横 `a` に置く。
English: a placed brick with top-left cell `(row, col)`; it has `a` rows and `b` columns if
`rot = false`, and `b` rows and `a` columns if `rot = true`. -/
structure Brick where
  row : ℕ
  col : ℕ
  rot : Bool
  deriving DecidableEq

/-- ブロックの縦の長さ (行の数)。 -/
def Brick.height (a b : ℕ) (β : Brick) : ℕ := if β.rot then b else a

/-- ブロックの横の長さ (列の数)。 -/
def Brick.width (a b : ℕ) (β : Brick) : ℕ := if β.rot then a else b

/-- ブロックが覆うマスの集合: 行 `row ≤ i < row + height`、列 `col ≤ j < col + width`。 -/
def Brick.cells (a b : ℕ) (β : Brick) : Finset Cell :=
  Finset.Ico β.row (β.row + β.height a b) ×ˢ Finset.Ico β.col (β.col + β.width a b)

/-- `T` が、`a×b` ブロック (回転も可) による `m × n` の盤面の敷き詰めである:
* どのブロックも盤面からはみ出さず、
* 盤面のどのマスも、ちょうど 1 枚のブロックに覆われる。
English: `T` is a tiling of the `m × n` board: every brick lies on the board, and every cell of
the board is covered by exactly one brick. -/
def IsTiling (a b m n : ℕ) (T : Finset Brick) : Prop :=
  (∀ β ∈ T, β.cells a b ⊆ board m n) ∧
  (∀ c ∈ board m n, ∃! β, β ∈ T ∧ c ∈ β.cells a b)

/-- ブロック `β` が、列 `k - 1` と列 `k` の間の縦線 `k` をまたぐ
(線の左にも右にもマスを持つ)。 -/
def Brick.CrossesV (a b : ℕ) (β : Brick) (k : ℕ) : Prop :=
  β.col < k ∧ k < β.col + β.width a b

/-- ブロック `β` が、行 `k - 1` と行 `k` の間の横線 `k` をまたぐ。 -/
def Brick.CrossesH (a b : ℕ) (β : Brick) (k : ℕ) : Prop :=
  β.row < k ∧ k < β.row + β.height a b

instance (a b : ℕ) (β : Brick) (k : ℕ) : Decidable (β.CrossesV a b k) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (a b : ℕ) (β : Brick) (k : ℕ) : Decidable (β.CrossesH a b k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 敷き詰め `T` に切れ目がない:
盤面の内部を通るどの縦線 (`0 < k < n`) もどの横線 (`0 < k < m`) も、
少なくとも 1 枚のブロックにまたがれている
(つまり、端から端まで一直線に切り離せる線が 1 本もない)。
English: `T` is fault-free: every interior vertical line (`0 < k < n`) and every interior
horizontal line (`0 < k < m`) is crossed by at least one brick. -/
def FaultFree (a b m n : ℕ) (T : Finset Brick) : Prop :=
  (∀ k, 0 < k → k < n → ∃ β ∈ T, β.CrossesV a b k) ∧
  (∀ k, 0 < k → k < m → ∃ β ∈ T, β.CrossesH a b k)

/-- `m × n` の盤面に、`a×b` ブロックの切れ目のない敷き詰めが存在する。
English: the `m × n` board has a fault-free tiling by `a × b` bricks (rotations allowed). -/
def HasFaultFreeTiling (a b m n : ℕ) : Prop :=
  ∃ T : Finset Brick, IsTiling a b m n T ∧ FaultFree a b m n T

/-- `a x + b y = n` が正の整数解 `(x, y)` を 2 組以上もつ。
English: `a x + b y = n` has at least two solutions in positive integers. -/
def TwoPosReps (a b n : ℕ) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : ℕ, 0 < x₁ ∧ 0 < y₁ ∧ 0 < x₂ ∧ 0 < y₂ ∧ (x₁ ≠ x₂ ∨ y₁ ≠ y₂) ∧
    a * x₁ + b * y₁ = n ∧ a * x₂ + b * y₂ = n

/-- Graham の条件。`a` と `b` が互いに素で `a ≠ b` のとき、自明でない切れ目のない敷き詰めがあるための条件:
1. `a` も `b` も、`m` か `n` の少なくとも一方を割り切る。
2. `a x + b y = m` も `a x + b y = n` も、正の整数解を 2 組以上もつ。
3. ブロックが 1×2 のとき、盤面は 6×6 ではない。
互いに素でないときは、これだけでは足りない (たとえば `GrahamCondition 2 4 12 12` は成り立つが、
敷き詰めはない)。`a ≠ b` の一般の場合の条件は、下の `GeneralCondition`。
English: Graham's condition, for coprime `a ≠ b` (conditions (G1), (G2), (G3) of the paper). -/
def GrahamCondition (a b m n : ℕ) : Prop :=
  (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧ TwoPosReps a b m ∧ TwoPosReps a b n ∧
    ¬(((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ m = 6 ∧ n = 6)

/-- `a ≠ b` である一般の正の整数 `a`, `b` についての条件:
1. `a` も `b` も、`m` か `n` の少なくとも一方を割り切る。
2. `a x + b y = m` も `a x + b y = n` も、正の整数解を 2 組以上もつ。
3. 一方の長さが他方の 2 倍のとき、盤面は短いほうの 6 倍の正方形ではない。
互いに素な場合は `GrahamCondition` と同じ (`generalCondition_iff_of_coprime`)。
English: the condition for arbitrary positive integers `a ≠ b`, not necessarily coprime. -/
def GeneralCondition (a b m n : ℕ) : Prop :=
  (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧ TwoPosReps a b m ∧ TwoPosReps a b n ∧
    ¬((b = 2 * a ∧ m = 6 * a ∧ n = 6 * a) ∨ (a = 2 * b ∧ m = 6 * b ∧ n = 6 * b))

end BrickFaultFree
