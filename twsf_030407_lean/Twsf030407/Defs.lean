import BrickFaultFree

/-!
# 作品「貫通線のない長方形の研究」(第54回 030407) の用語と Lean の定義の対応

盤面・ブロック・敷き詰め・貫通線の定義は、`BrickFaultFree/Defs.lean` のものをそのまま使う。

| 作品の用語 | Lean |
|---|---|
| `m × n` の長方形 (幅 `m`、長さ `n`) | `board m n` (縦 `m` 行・横 `n` 列) |
| `a × b` のブロックの縦置き (縦 `b`・横 `a`) | `Brick` の `rot = true` |
| 横置き (縦 `a`・横 `b`) | `rot = false` |
| 長方形を完全に覆う | `IsTiling a b m n T` / `Covers a b m n` |
| 貫通線がない | `FaultFree a b m n T` |
| 貫通線のない長方形を敷き詰められる (定義どおり。ブロック 1 個だけも含む) | `HasFaultFreeTiling a b m n` |
| 同じ (ブロック 2 個以上。作品の議論が暗黙に仮定している読み) | `HasNontrivialTiling a b m n` |
| `ab + sa + tb` の形で表せる (`s, t ∈ N`) | `OfForm a b n` |
| `N` | 正の整数 (`0 < s`) |
| `P_i`, `P'_i`, `Q_j`, `Q'_j` (定理 2) | `P T i`, `P' T i`, `Q T j`, `Q' T j` |
| 長方形の左端の横置き・縦置きのブロックの数 | `leftH T`, `leftV T` |

線 `T_i`, `U_j` は作品と同じく 1 から数える。`T_i` は上から `i - 1` 行目と `i` 行目の間の横線で、
`BrickFaultFree` の横線 `i - 1` にあたる。
-/

namespace Twsf

open BrickFaultFree

variable {a b m n : ℕ} {T : Finset Brick}

/-- `a × b` のブロックで `m × n` の長方形を完全に覆える。 -/
def Covers (a b m n : ℕ) : Prop := ∃ T : Finset Brick, IsTiling a b m n T

/-- `n` が「`ab + sa + tb`」の形で表せる (`s`, `t` は正の整数)。 -/
def OfForm (a b n : ℕ) : Prop := ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ n = a * b + s * a + t * b

/-- `P_i`: 線 `T_i` から下へ縦置きされたブロックの数 (上端が上から `i` 行目にある縦置きのブロック)。 -/
def P (T : Finset Brick) (i : ℕ) : ℕ := (T.filter (fun β => β.rot = true ∧ β.row + 1 = i)).card

/-- `P'_i`: 線 `T_i` から下へ横置きされたブロックの数。 -/
def P' (T : Finset Brick) (i : ℕ) : ℕ := (T.filter (fun β => β.rot = false ∧ β.row + 1 = i)).card

/-- `Q_j`: 線 `U_j` から右へ横置きされたブロックの数 (左端が左から `j` 列目にある横置きのブロック)。 -/
def Q (T : Finset Brick) (j : ℕ) : ℕ := (T.filter (fun β => β.rot = false ∧ β.col + 1 = j)).card

/-- `Q'_j`: 線 `U_j` から右へ縦置きされたブロックの数。 -/
def Q' (T : Finset Brick) (j : ℕ) : ℕ := (T.filter (fun β => β.rot = true ∧ β.col + 1 = j)).card

/-- 長方形の左端に並ぶ横置きのブロックの数。 -/
def leftH (T : Finset Brick) : ℕ := (T.filter (fun β => β.rot = false ∧ β.col = 0)).card

/-- 長方形の左端に並ぶ縦置きのブロックの数。 -/
def leftV (T : Finset Brick) : ℕ := (T.filter (fun β => β.rot = true ∧ β.col = 0)).card

/-! ## 基本の言い換え -/

/-- 「`ab + sa + tb` の形」は、「`a x + b y` の形に正の整数で 2 通りに表せる」と同じ。 -/
theorem ofForm_iff (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    OfForm a b n ↔ TwoPosReps a b n := by
  rw [twoPosReps_iff ha hb hab]
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    exact ⟨s, t, hs, ht, by ring⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, y, hx, hy, by ring⟩

/-- ブロックを 2 個以上使う貫通線のない長方形は、定義どおりの意味でも貫通線のない長方形である。 -/
theorem hnt_toFF (h : HasNontrivialTiling a b m n) : HasFaultFreeTiling a b m n := by
  obtain ⟨T, hT, hF, -⟩ := h
  exact ⟨T, hT, hF⟩

/-- 定義どおりの貫通線のない長方形は、ブロック 1 個だけの長方形か、2 個以上使うものである。 -/
theorem hasFaultFreeTiling_iff_single_or (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    HasFaultFreeTiling a b m n ↔
      (m = a ∧ n = b) ∨ (m = b ∧ n = a) ∨ HasNontrivialTiling a b m n := by
  constructor
  · rintro ⟨T, hT, hF⟩
    by_cases h : (m = a ∧ n = b) ∨ (m = b ∧ n = a)
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨T, hT, hF, (two_le_card_iff ha hb hm hn hT).mpr h⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
    · exact hasFaultFreeTiling_single ha hb
    · exact hasFaultFreeTiling_single' ha hb
    · exact hnt_toFF h

/-- ブロックを 2 個以上使う敷き詰めの盤面は、ブロック 1 個ぶんではなく、縦も横も正。 -/
theorem hnt_pos (ha : 0 < a) (hb : 0 < b) (h : HasNontrivialTiling a b m n) :
    0 < m ∧ 0 < n := by
  obtain ⟨T, hT, -, hc⟩ := h
  exact pos_of_two_le_card ha hb hT hc

theorem hnt_not_single (ha : 0 < a) (hb : 0 < b)
    (h : HasNontrivialTiling a b m n) : ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a)) := by
  obtain ⟨T, hT, -, hc⟩ := h
  obtain ⟨hm, hn⟩ := pos_of_two_le_card ha hb hT hc
  exact (two_le_card_iff ha hb hm hn hT).mp hc

/-- 定義どおりの貫通線のない長方形で、ブロック 1 個ぶんでなければ、ブロックを 2 個以上使う。 -/
theorem hnt_of_ff (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (h : HasFaultFreeTiling a b m n) (hbig : ¬((m = a ∧ n = b) ∨ (m = b ∧ n = a))) :
    HasNontrivialTiling a b m n := by
  obtain ⟨T, hT, hF⟩ := h
  exact ⟨T, hT, hF, (two_le_card_iff ha hb hm hn hT).mpr hbig⟩

theorem hnt_transpose (h : HasNontrivialTiling a b m n) :
    HasNontrivialTiling a b n m := by
  obtain ⟨T, hT, hF, hc⟩ := h
  refine ⟨transposeT T, hT.transpose, hF.transpose, ?_⟩
  rwa [transposeT, Finset.card_image_of_injective _ Brick.transpose_injective]

/-- ブロックを 2 個以上使う貫通線のない長方形があれば、Graham の条件 1、2 が成り立つ
(`a`, `b` は互いに素)。 -/
theorem hnt_conds (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (h : HasNontrivialTiling a b m n) :
    (a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧ TwoPosReps a b m ∧ TwoPosReps a b n := by
  obtain ⟨hm, hn⟩ := hnt_pos ha hb h
  exact necessity_12 ha hb hab hm hn (hnt_toFF h) (hnt_not_single ha hb h)

/-- Graham の条件を満たせば、ブロックを 2 個以上使う貫通線のない長方形がある
(`a`, `b` は互いに素で `a ≠ b`)。 -/
theorem hnt_of_graham (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hne : a ≠ b) (h : GrahamCondition a b m n) : HasNontrivialTiling a b m n :=
  (exists_nontrivial_faultFree_iff ha hb hab hne).mpr h

/-- 敷き詰めで、貫通線がなく、盤面の面積がブロック 2 個ぶん以上なら、ブロックを 2 個以上使っている。 -/
theorem hnt_of_ok (ha : 0 < a) (hb : 0 < b) (h : IsTiling a b m n T ∧ FaultFree a b m n T)
    (hbig : 2 * (a * b) ≤ m * n) : HasNontrivialTiling a b m n := by
  refine ⟨T, h.1, h.2, ?_⟩
  have h1 := card_mul_area h.1
  have h2 : 0 < a * b := Nat.mul_pos ha hb
  by_contra hlt
  have h3 : T.card ≤ 1 := by omega
  have h4 : T.card * (a * b) ≤ 1 * (a * b) := Nat.mul_le_mul_right _ h3
  omega

end Twsf
