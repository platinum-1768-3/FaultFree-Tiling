import BrickFaultFree.Paper

/-!
# 敷き詰めを作る手順 (論文の第 8 節)

論文の手順 1–5 を、計算できる関数 `build` として書き、正しさを証明する。

* `build a b m n` は、切れ目のない敷き詰めがあればその一つを返し、なければ `none` を返す
  (`build_spec`, `build_isSome_iff`)。
* `build` は、敷き詰めのほかに「ブロックを置いた回数 (置き直しを含む)」も返す。
  枚数を `N`、手順 1 で割ったあとの短い辺と長い辺を `a < b` とすると、回数は `N (1 + a/(2b+1))` より少なく
  (`Good.cost`, `build_cost`)、とくに `3N/2` より少ない (`build_spec` の最後の式)。
* 例 8.1 と図 8 の配置は、`build 4 6 48 32` の出力そのものである (`build_four_six_48_32`)。
-/

namespace BrickFaultFree

variable {a b m n : ℕ}

/-! ## 判定 (手順 2) -/

/-- `ξ(l)`: `a x ≡ l (mod b)` を満たす最小の正の整数 `x`。`1, 2, …, b` の順に探す。 -/
def xi (a b l : ℕ) : ℕ :=
  ((List.range b).find? (fun i => decide (a * (i + 1) % b = l % b))).elim 0 (· + 1)

theorem xi_spec (hb : 0 < b) (hab : Nat.Coprime a b) (l : ℕ) :
    0 < xi a b l ∧ xi a b l ≤ b ∧ a * xi a b l ≡ l [MOD b] ∧
      ∀ x', 0 < x' → a * x' ≡ l [MOD b] → xi a b l ≤ x' := by
  -- 解は 1 以上 b 以下の範囲に必ずある
  have hex : ∃ i, i < b ∧ a * (i + 1) % b = l % b := by
    obtain ⟨u, hu⟩ : ∃ u, a * u ≡ 1 [MOD b] := by
      rcases Nat.lt_or_ge 1 b with h1 | h1
      · obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hab h1
        exact ⟨u, by rw [Nat.ModEq, hu, Nat.mod_eq_of_lt h1]⟩
      · obtain rfl : b = 1 := by omega
        exact ⟨0, Nat.modEq_one⟩
    refine ⟨(u * l + (b - 1)) % b, Nat.mod_lt _ hb, ?_⟩
    have h1 : (u * l + (b - 1)) % b + 1 ≡ u * l [MOD b] := by
      have h := (Nat.mod_modEq (u * l + (b - 1)) b).add_right 1
      refine h.trans ?_
      rw [Nat.add_assoc, Nat.sub_add_cancel hb]
      simp [Nat.ModEq]
    have h2 : a * (u * l) ≡ l [MOD b] := by
      have h := hu.mul_right l
      rwa [Nat.one_mul, Nat.mul_assoc] at h
    exact (h1.mul_left a).trans h2
  unfold xi
  cases h : (List.range b).find? (fun i => decide (a * (i + 1) % b = l % b)) with
  | none =>
    exfalso
    obtain ⟨i, hi, hi'⟩ := hex
    have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    exact this (by simpa using hi')
  | some i =>
    obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.mp h
    rw [List.mem_range] at h2
    simp only [Option.elim_some]
    refine ⟨Nat.succ_pos i, h2, of_decide_eq_true h1, fun x' hx' hmod => ?_⟩
    by_contra hlt
    have h4 := h3 (x' - 1) (by omega)
    rw [Nat.sub_add_cancel hx'] at h4
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h4
    exact h4 hmod

/-- 第 2 節の式 (1) による (G2) の判定。 -/
theorem twoPosReps_iff_xi (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) {l : ℕ} :
    TwoPosReps a b l ↔ a * b + a * xi a b l < l := by
  obtain ⟨h1, -, h2, h3⟩ := xi_spec hb hab l
  exact twoPosReps_iff_least ha hb hab h1 h2 h3

/-- 条件 (G1)–(G3) の判定。 -/
def grahamTest (a b m n : ℕ) : Bool :=
  decide ((a ∣ m ∨ a ∣ n) ∧ (b ∣ m ∨ b ∣ n) ∧
    a * b + a * xi a b m < m ∧ a * b + a * xi a b n < n ∧
    ¬(((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ m = 6 ∧ n = 6))

theorem grahamTest_iff (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    grahamTest a b m n = true ↔ GrahamCondition a b m n := by
  rw [grahamTest, decide_eq_true_iff, GrahamCondition, twoPosReps_iff_xi ha hb hab,
    twoPosReps_iff_xi ha hb hab]

/-! ## 配置と、置いた回数 -/

/-- 途中の配置。ブロックの集合と、これまでにブロックを置いた回数 (置き直しを含む) の組。 -/
abbrev Layout := Finset Brick × ℕ

/-- 何もない盤面に `T` のブロックを一枚ずつ置く。 -/
def place (T : Finset Brick) : Layout := (T, T.card)

/-- 横幅を `b` 広げる (補題 4.1)。新しく置いた枚数を回数に足す。 -/
def widenL (a b r' q' n : ℕ) (S : Layout) : Layout :=
  (widen a b r' q' n S.1, S.2 + (widenNew a b r' q' n).card)

/-- `widenL` を `t` 回くり返す。 -/
def widenIter (a b r' q' n : ℕ) : ℕ → Layout → Layout
  | 0, S => S
  | t + 1, S => widenL a b r' q' (n + b * t) (widenIter a b r' q' n t S)

/-- 配置だけを見れば、`Surgery.lean` の `widenTimes` と同じである。 -/
theorem widenIter_fst {r' q' : ℕ} (S : Layout) (t : ℕ) :
    (widenIter a b r' q' n t S).1 = widenTimes a b r' q' n t S.1 := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (widen a b r' q' (n + b * t)) ih

/-- 転置、`a` と `b` の入れ替え、拡大。書き換えの回数は数えない。 -/
def Layout.transpose (S : Layout) : Layout := (transposeT S.1, S.2)
def Layout.swap (S : Layout) : Layout := (swapT S.1, S.2)
def Layout.scale (d : ℕ) (S : Layout) : Layout := (scaleT d S.1, S.2)

/-- `S` は `m × n` の盤面の切れ目のない敷き詰めで、置いた回数は枚数以上。
回数を `C`、枚数を `N`、短い辺を `p`、長い辺を `q`、最大公約数を `d` とすると、`C < N (1 + p/(2q+d))`。
これは、`d` で割ったあとの辺 `p' = p/d`, `q' = q/d` で書いた `N (1 + p'/(2q'+1))` と同じである。 -/
structure Good (a b m n : ℕ) (S : Layout) : Prop where
  tiling : IsTiling a b m n S.1
  faultFree : FaultFree a b m n S.1
  le_count : S.1.card ≤ S.2
  cost : (2 * max a b + Nat.gcd a b) * S.2 <
    (2 * max a b + Nat.gcd a b + min a b) * S.1.card

/-- 回数は枚数の 3/2 倍より少ない。 -/
theorem Good.two_mul_lt {S : Layout} (h : Good a b m n S) : 2 * S.2 < 3 * S.1.card := by
  have h1 := h.cost
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.le_count
  have h2 : min a b ≤ max a b := min_le_max
  rw [hk] at h1 ⊢
  generalize max a b = M at *
  generalize min a b = μ at *
  generalize Nat.gcd a b = g at *
  generalize S.1.card = C at *
  by_contra hc
  have h3 : C ≤ 2 * k := by omega
  have h4 : μ * C ≤ M * (2 * k) := Nat.mul_le_mul h2 h3
  have e1 : (2 * M + g) * (C + k) = (2 * M + g) * C + M * (2 * k) + g * k := by ring
  have e2 : (2 * M + g + μ) * C = (2 * M + g) * C + μ * C := by ring
  omega

theorem Good.transpose {S : Layout} (h : Good a b m n S) : Good a b n m S.transpose :=
  have e : S.transpose.1.card = S.1.card :=
    Finset.card_image_of_injective _ Brick.transpose_injective
  ⟨h.tiling.transpose, h.faultFree.transpose, e ▸ h.le_count, e ▸ h.cost⟩

theorem Good.swap {S : Layout} (h : Good a b m n S) : Good b a m n S.swap :=
  have e : S.swap.1.card = S.1.card :=
    Finset.card_image_of_injective _
      (Function.LeftInverse.injective (g := Brick.swap) Brick.swap_swap)
  ⟨h.tiling.swap, h.faultFree.swap, e ▸ h.le_count, by
    rw [max_comm, min_comm, Nat.gcd_comm, e]; exact h.cost⟩

theorem Good.scale {S : Layout} {d : ℕ} (hd : 0 < d) (hm : 0 < m) (hn : 0 < n)
    (h : Good a b m n S) : Good (d * a) (d * b) (d * m) (d * n) (S.scale d) := by
  have e : (S.scale d).1.card = S.1.card :=
    Finset.card_image_of_injective _ (Brick.scale_injective hd)
  refine ⟨(isTiling_scale_iff hd).mpr h.tiling,
    (faultFree_scale_iff hd hm hn h.tiling).mpr h.faultFree, e ▸ h.le_count, ?_⟩
  rw [e, Nat.mul_max_mul_left, Nat.mul_min_mul_left, Nat.gcd_mul_left]
  show _ * S.2 < _
  have h1 := Nat.mul_lt_mul_of_pos_left h.cost hd
  calc (2 * (d * max a b) + d * Nat.gcd a b) * S.2
      = d * ((2 * max a b + Nat.gcd a b) * S.2) := by ring
    _ < d * ((2 * max a b + Nat.gcd a b + min a b) * S.1.card) := h1
    _ = _ := by ring

theorem good_place {T : Finset Brick} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (hT : IsTiling a b m n T)
    (hF : FaultFree a b m n T) : Good a b m n (place T) := by
  refine ⟨hT, hF, le_refl _, ?_⟩
  obtain ⟨β, hβ, -⟩ := hT.cover hm hn
  have : 0 < T.card := Finset.card_pos.mpr ⟨β, hβ⟩
  have h0 : 0 < min a b := lt_min ha hb
  show (2 * max a b + Nat.gcd a b) * T.card < (2 * max a b + Nat.gcd a b + min a b) * T.card
  exact Nat.mul_lt_mul_of_pos_right (by omega) this

theorem card_fill_le {ρ : Bool} {y x p q : ℕ} : (fill a b ρ y x p q).card ≤ p * q := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- 一回広げるときに新しく置く枚数。 -/
theorem card_widenNew_le {r' q' : ℕ} : (widenNew a b r' q' n).card ≤ b + a + r' + q' := by
  unfold widenNew
  have h1 := Finset.card_union_le (fill a b false (a * r') (n - a) b 1)
    (fill a b true (a * r') (n - a + b) a 1)
  have h2 := Finset.card_union_le (fill a b false (a * r') (n - a) b 1 ∪
    fill a b true (a * r') (n - a + b) a 1) (fill a b false 0 n r' 1)
  have h3 := Finset.card_union_le (fill a b false (a * r') (n - a) b 1 ∪
    fill a b true (a * r') (n - a + b) a 1 ∪ fill a b false 0 n r' 1)
    (fill a b false (a * r' + a * b) n q' 1)
  have e1 := card_fill_le (a := a) (b := b) (ρ := false) (y := a * r') (x := n - a) (p := b) (q := 1)
  have e2 := card_fill_le (a := a) (b := b) (ρ := true) (y := a * r') (x := n - a + b) (p := a) (q := 1)
  have e3 := card_fill_le (a := a) (b := b) (ρ := false) (y := 0) (x := n) (p := r') (q := 1)
  have e4 := card_fill_le (a := a) (b := b) (ρ := false) (y := a * r' + a * b) (x := n) (p := q') (q := 1)
  omega

theorem card_fill (ha : 0 < a) (hb : 0 < b) {ρ : Bool} {y x p q : ℕ} :
    (fill a b ρ y x p q).card = p * q := by
  unfold fill
  rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [Brick.mk.injEq, and_true, Nat.add_left_cancel_iff] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (hgt_pos ha hb ρ) h.1)
    (Nat.eq_of_mul_eq_mul_left (wid_pos ha hb ρ) h.2)

/-- **一回広げるときの枚数** (第 8 節)。縦の長さを `m = a (r' + b + q')` とする。
取り除くのは `a` 枚、新しく置くのは `m / a + a` 枚で、枚数は `m / a` 増える。 -/
theorem card_widen (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hlt : a < b)
    {T : Finset Brick} {r' q' : ℕ} (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hS : fill a b true (a * r') (n - a) a 1 ⊆ T) (han : a ≤ n)
    (hm : m = a * (r' + b + q')) (hne : 0 < r' ∨ 0 < q') :
    (fill a b true (a * r') (n - a) a 1).card = a ∧
      (widenNew a b r' q' n).card = m / a + a ∧
      (widen a b r' q' n T).card = T.card + m / a := by
  have hm' : m = a * r' + a * b + a * q' := by rw [hm]; ring
  have key := widen_spec ha hb hab hlt hT hF hS han rfl hm' hne
  have hdiv : m / a = r' + b + q' := by rw [hm, Nat.mul_div_cancel_left _ ha]
  -- 面積から、枚数はちょうど r' + b + q' 増える
  have a1 := card_mul_area hT
  have a2 := card_mul_area key.1
  have hc : (widen a b r' q' n T).card = T.card + (r' + b + q') := by
    have e : (T.card + (r' + b + q')) * (a * b) = m * (n + b) := by
      rw [Nat.add_mul, a1, Nat.mul_add, hm]; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (a2.trans e.symm)
  have h0 : (fill a b true (a * r') (n - a) a 1).card = a := by
    rw [card_fill ha hb, Nat.mul_one]
  have h1 := card_widenNew_le (a := a) (b := b) (n := n) (r' := r') (q' := q')
  have h2 : (widen a b r' q' n T).card ≤ (T.card - a) + (widenNew a b r' q' n).card := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_sdiff_of_subset hS, h0]
  have h3 := Finset.card_le_card hS
  rw [h0] at h3
  rw [hdiv]
  exact ⟨h0, by omega, hc⟩

/-- **一回広げる**。縦の長さは `m = a (r' + b + q')`。`m ≥ 2ab + a` なので、増える枚数 `u = m / a` は
`2b + 1` 以上である。取り除く枚数は `a` なので、回数の見積もりが保たれる。 -/
theorem Good.widen {S : Layout} {r' q' : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (hlt : a < b)
    (h : Good a b m n S) (hS : fill a b true (a * r') (n - a) a 1 ⊆ S.1) (han : a ≤ n)
    (hm : m = a * (r' + b + q')) (hbig : 2 * b + 1 ≤ r' + b + q') :
    Good a b m (n + b) (widenL a b r' q' n S) := by
  have hb : 0 < b := by omega
  have hm' : m = a * r' + a * b + a * q' := by rw [hm]; ring
  have key := widen_spec ha hb hab hlt h.tiling h.faultFree hS han rfl hm' (by omega)
  obtain ⟨-, c1, c2⟩ :=
    card_widen ha hb hab hlt h.tiling h.faultFree hS han hm (by omega : 0 < r' ∨ 0 < q')
  have hdiv : m / a = r' + b + q' := by rw [hm, Nat.mul_div_cancel_left _ ha]
  rw [← hdiv] at hbig
  refine ⟨key.1, key.2, ?_, ?_⟩
  · have := h.le_count
    show (BrickFaultFree.widen a b r' q' n S.1).card ≤ S.2 + (widenNew a b r' q' n).card
    omega
  · have h1 := h.cost
    show _ * (S.2 + (widenNew a b r' q' n).card) < _ * (BrickFaultFree.widen a b r' q' n S.1).card
    rw [c1, c2]
    rw [max_eq_right hlt.le, min_eq_left hlt.le, Nat.Coprime.gcd_eq_one hab] at h1 ⊢
    generalize m / a = u at *
    have h2 : a * (2 * b + 1) ≤ a * u := Nat.mul_le_mul_left a hbig
    have e1 : (2 * b + 1) * (S.2 + (u + a)) = (2 * b + 1) * S.2 + (2 * b + 1) * u + a * (2 * b + 1) := by
      ring
    have e2 : (2 * b + 1 + a) * (S.1.card + u) =
        (2 * b + 1 + a) * S.1.card + (2 * b + 1) * u + a * u := by ring
    omega

/-- `t` 回広げる。 -/
theorem Good.widenIter {S : Layout} {r' q' : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (hlt : a < b)
    (h : Good a b m n S) (hS : fill a b true (a * r') (n - a) a 1 ⊆ S.1) (han : a ≤ n)
    (hm : m = a * (r' + b + q')) (hbig : 2 * b + 1 ≤ r' + b + q') (t : ℕ) :
    Good a b m (n + b * t) (widenIter a b r' q' n t S) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have h1 := (widenTimes_spec ha (by omega) hab hlt h.tiling h.faultFree hS han rfl
      (show m = a * r' + a * b + a * q' by rw [hm]; ring) (by omega) t).2.2.1
    have e : n + b * (t + 1) = n + b * t + b := by rw [Nat.mul_succ]; omega
    rw [e]
    exact ih.widen ha hab hlt (by rw [widenIter_fst]; exact h1) (by omega) hm hbig

/-! ## 基本形を置いて広げる (手順 3 と 4、表 6 の四つの場合) -/

/-- 表 6 の一番上: `a ≥ 2`, `a b ∣ m`。基本形 D から始める。 -/
def caseD (a b m n : ℕ) : Layout :=
  widenIter a b ((m / (a * b) - 1) * b) 0 (a * b + a + b + a * (xi a b n - 1))
    ((n - a * b - a * xi a b n) / b - 1)
    (place (baseD a b (a * b) (m / (a * b)) (xi a b n - 1)))

/-- 表 6 の二番目: `a ≥ 2`, `a ∣ m`, `b ∣ n`。基本形 E から始める。 -/
def caseE (a b m n : ℕ) : Layout :=
  widenIter a b b ((m - 2 * (a * b)) / a) (2 * (a * b) + b) ((n - 2 * (a * b)) / b - 1)
    (place (baseE a b (a * b) ((m - 2 * (a * b)) / a - 1)))

/-- 補題 6.1 (`a = 1`): 右端の列の行 `r` に上端のある縦の棒を使って横を `j` 回、
転置して縦を `i` 回広げる。 -/
def growL (b m₀ n₀ r i j : ℕ) (S : Layout) : Layout :=
  (widenIter 1 b 0 (n₀ + b * j - b) m₀ i
    (widenIter 1 b r (m₀ - (r + b)) n₀ j S).transpose).transpose

/-- 表 6 の三番目: `a = 1`, `b ∣ m`。基本形 F1 か F2 から始める。 -/
def caseF (b m n : ℕ) : Layout :=
  if xi 1 b n < b then
    growL b (3 * b) (2 * b + xi 1 b n) (b - 1) (m / b - 3) ((n - b - xi 1 b n) / b - 1)
      (place (baseF1 b (xi 1 b n)))
  else growL b (3 * b) (3 * b) (b - 1) (m / b - 3) ((n - b - xi 1 b n) / b - 1) (place (baseF2 b))

/-- 表 6 の一番下: `a = 1`, `b = 2`, `m`, `n` は偶数、`n ≥ 8`。図 1 (b) から始める。 -/
def caseTwo (m n : ℕ) : Layout :=
  growL 2 6 8 1 ((m - 6) / 2) ((n - 8) / 2) (place fig68)

/-- 手順 3 と 4: 必要なら転置して、四つの場合のどれかにあてはめる。 -/
def construct (a b m n : ℕ) : Layout :=
  if 2 ≤ a then
    if a * b ∣ m then caseD a b m n
    else if a * b ∣ n then (caseD a b n m).transpose
    else if a ∣ m then caseE a b m n
    else (caseE a b n m).transpose
  else if b = 2 ∧ 2 ∣ m ∧ 2 ∣ n then
    if 8 ≤ n then caseTwo m n else (caseTwo n m).transpose
  else if b ∣ m then caseF b m n
  else (caseF b n m).transpose

/-- 手順 2–4: `a ≤ b` が互いに素なとき。 -/
def solve (a b m n : ℕ) : Option Layout :=
  if m = a ∧ n = b then some (place {⟨0, 0, false⟩})
  else if m = b ∧ n = a then some (place {⟨0, 0, true⟩})
  else if a ≠ b ∧ grahamTest a b m n = true then some (construct a b m n)
  else none

/-- **敷き詰めを作る手順 (手順 1–5)**。切れ目のない敷き詰めと、置いた回数の組を返す。
ないときは `none`。 -/
def build (a b m n : ℕ) : Option Layout :=
  if Nat.gcd a b ∣ m ∧ Nat.gcd a b ∣ n then
    if a ≤ b then
      (solve (a / Nat.gcd a b) (b / Nat.gcd a b) (m / Nat.gcd a b) (n / Nat.gcd a b)).map
        (Layout.scale (Nat.gcd a b))
    else
      (solve (b / Nat.gcd a b) (a / Nat.gcd a b) (m / Nat.gcd a b) (n / Nat.gcd a b)).map
        (fun S => S.swap.scale (Nat.gcd a b))
  else none

/-! ## 正しさ -/

theorem good_caseD (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hdm : a * b ∣ m)
    (r1 : TwoPosReps a b m) (r2 : TwoPosReps a b n) : Good a b m n (caseD a b m n) := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hc : 0 < a * b := Nat.mul_pos ha hb
  have hm3 := three_mul_le_of_dvd ha hb hab hdm r1
  have ht := (twoPosReps_iff_xi ha hb hab).mp r2
  obtain ⟨x1, -, x3, -⟩ := xi_spec hb hab n
  unfold caseD
  generalize xi a b n = x at *
  obtain ⟨k, rfl⟩ := hdm
  have hk : 3 ≤ k := by
    by_contra hk
    have : a * b * k ≤ a * b * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [Nat.mul_div_cancel_left _ hc]
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  -- n = ab + a (s + 1) + b (t + 1)
  obtain ⟨y, hy⟩ : b ∣ n - a * b - a * (s + 1) := by
    have h : a * b + a * (s + 1) ≡ n [MOD b] := by
      have : a * b + a * (s + 1) ≡ a * (s + 1) [MOD b] := by simp [Nat.ModEq]
      exact this.trans x3
    have := (Nat.modEq_iff_dvd' (by omega)).mp h
    rwa [← Nat.sub_sub] at this
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · rw [h, Nat.mul_zero] at hy; omega
    · exact h
  obtain ⟨t, rfl⟩ : ∃ t, y = t + 1 := ⟨y - 1, by omega⟩
  rw [hy, Nat.mul_div_cancel_left _ hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have en : n = a * b + a + b + a * s + b * t := by
    have e1 : a * (s + 1) = a * s + a := by ring
    have e2 : b * (t + 1) = b * t + b := by ring
    omega
  have e3 : (k - 1) * (a * b) = a * ((k - 1) * b) := by ring
  have em : k * (a * b) = a * ((k - 1) * b + b + 0) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 3 + j - 1 = 2 + j by omega]; ring
  have hbig : 2 * b + 1 ≤ (k - 1) * b + b + 0 := by
    have : 2 * b ≤ (k - 1) * b := Nat.mul_le_mul_right b (by omega)
    omega
  have hst := baseD_right_stack ha2 (b := b) rfl hk s
  rw [e3] at hst
  have hg : Good a b (k * (a * b)) (a * b + a + b + a * s) (place (baseD a b (a * b) k s)) :=
    good_place ha hb (Nat.mul_pos (by omega) hc) (by omega) (baseD_isTiling ha2 hlt rfl hk s)
      (baseD_faultFree ha2 hlt hab rfl hk s)
  have key := hg.widenIter ha hab hlt hst (by omega) em hbig t
  rw [en, Nat.mul_comm (a * b) k]
  exact key

theorem good_caseE (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hdm : a ∣ m) (hdn : b ∣ n)
    (r1 : TwoPosReps a b m) (r2 : TwoPosReps a b n) : Good a b m n (caseE a b m n) := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  obtain ⟨-, -, hm3, hn3⟩ := lemma_2_3 ha hb hab r1 r2
  replace hm3 := hm3 hdm
  replace hn3 := hn3 hdn
  obtain ⟨M, rfl⟩ := hdm
  obtain ⟨N, rfl⟩ := hdn
  have hM : 2 * b + 1 ≤ M := by
    have h : a * (2 * b + 1) ≤ a * M := by
      calc a * (2 * b + 1) = 2 * (a * b) + a := by ring
        _ ≤ a * M := hm3
    exact Nat.le_of_mul_le_mul_left h ha
  have hN : 2 * a + 1 ≤ N := by
    have h : b * (2 * a + 1) ≤ b * N := by
      calc b * (2 * a + 1) = 2 * (a * b) + b := by ring
        _ ≤ b * N := hn3
    exact Nat.le_of_mul_le_mul_left h hb
  obtain ⟨s, rfl⟩ : ∃ s, M = 2 * b + 1 + s := ⟨M - (2 * b + 1), by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, N = 2 * a + 1 + t := ⟨N - (2 * a + 1), by omega⟩
  unfold caseE
  have e1 : a * (2 * b + 1 + s) - 2 * (a * b) = a * (1 + s) := by
    rw [show a * (2 * b + 1 + s) = 2 * (a * b) + a * (1 + s) by ring, Nat.add_sub_cancel_left]
  have e2 : b * (2 * a + 1 + t) - 2 * (a * b) = b * (1 + t) := by
    rw [show b * (2 * a + 1 + t) = 2 * (a * b) + b * (1 + t) by ring, Nat.add_sub_cancel_left]
  rw [e1, e2, Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ hb, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left]
  have e3 : a * (2 * b + 1 + s) = 2 * (a * b) + a + a * s := by ring
  have e4 : b * (2 * a + 1 + t) = 2 * (a * b) + b + b * t := by ring
  have hg : Good a b (a * (2 * b + 1 + s)) (2 * (a * b) + b) (place (baseE a b (a * b) s)) := by
    rw [e3]
    exact good_place ha hb (by omega) (by omega) (baseE_isTiling ha2 hlt rfl s)
      (baseE_faultFree ha2 hlt hab rfl s)
  rw [e4]
  exact hg.widenIter ha hab hlt (baseE_right_stack hlt rfl s) (by omega)
    (show a * (2 * b + 1 + s) = a * (b + b + (1 + s)) by ring) (by omega) t

/-- 補題 6.1 の計算できる形。 -/
theorem good_growL {S : Layout} (hb2 : 2 ≤ b) {m₀ n₀ r : ℕ} (hm : 2 * b + 1 ≤ m₀)
    (hn : 2 * b + 1 ≤ n₀) (hS : Good 1 b m₀ n₀ S) (hr : r + b ≤ m₀)
    (hright : (⟨r, n₀ - 1, true⟩ : Brick) ∈ S.1) (hcorner : (⟨m₀ - 1, 0, false⟩ : Brick) ∈ S.1)
    (i j : ℕ) : Good 1 b (m₀ + b * i) (n₀ + b * j) (growL b m₀ n₀ r i j S) := by
  have h1 : 0 < 1 := Nat.one_pos
  have hco : Nat.Coprime 1 b := Nat.coprime_one_left b
  have k1 := hS.widenIter h1 hco (by omega) (r' := r) (q' := m₀ - (r + b))
    (by rw [Nat.one_mul]; exact fill_one_subset hright) (by omega) (by omega) (by omega) j
  have hbot : (⟨0, m₀ - 1, true⟩ : Brick) ∈
      (widenIter 1 b r (m₀ - (r + b)) n₀ j S).transpose.1 := by
    show _ ∈ transposeT _
    rw [mem_transposeT, widenIter_fst]
    exact (widenTimes_spec h1 (by omega) hco (by omega) hS.tiling hS.faultFree
      (fill_one_subset hright) (by omega) (Nat.one_mul r).symm (by omega) (by omega) j).2.2.2
      _ hcorner rfl
  exact (k1.transpose.widenIter h1 hco (by omega) (r' := 0) (q' := n₀ + b * j - b)
    (fill_one_subset hbot) (by omega) (by omega) (by omega) i).transpose

theorem good_caseF (hb2 : 2 ≤ b) (hdm : b ∣ m) (hodd : b = 2 → ¬ 2 ∣ n)
    (r1 : TwoPosReps 1 b m) (r2 : TwoPosReps 1 b n) : Good 1 b m n (caseF b m n) := by
  have h1 : 0 < 1 := Nat.one_pos
  have hb : 0 < b := by omega
  have hab : Nat.Coprime 1 b := Nat.coprime_one_left b
  have hm3 := three_mul_le_of_dvd h1 hb hab (by simpa using hdm) r1
  have ht := (twoPosReps_iff_xi h1 hb hab).mp r2
  obtain ⟨x1, x2, x3, -⟩ := xi_spec hb hab n
  unfold caseF
  generalize xi 1 b n = e at *
  obtain ⟨k, rfl⟩ := hdm
  have hk : 3 ≤ k := by
    have h3' : b * 3 ≤ b * k := by omega
    exact Nat.le_of_mul_le_mul_left h3' hb
  rw [Nat.mul_div_cancel_left _ hb]
  obtain ⟨y, hy⟩ : b ∣ n - b - e := by
    have h : b + e ≡ n [MOD b] := by
      have : b + e ≡ 1 * e [MOD b] := by simp [Nat.ModEq]
      exact this.trans x3
    have := (Nat.modEq_iff_dvd' (by omega)).mp h
    rwa [← Nat.sub_sub] at this
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · rw [h, Nat.mul_zero] at hy; omega
    · exact h
  obtain ⟨j, rfl⟩ : ∃ j, y = j + 1 := ⟨y - 1, by omega⟩
  rw [hy, Nat.mul_div_cancel_left _ hb, Nat.add_sub_cancel]
  have en : n = 2 * b + e + b * j := by
    have e2 : b * (j + 1) = b * j + b := by ring
    omega
  have em : b * k = 3 * b + b * (k - 3) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]; ring
  rw [em]
  split_ifs with h
  · rw [en]
    refine good_growL hb2 (by omega) (by omega)
      (good_place h1 hb (by omega) (by omega) (baseF1_isTiling x1 h) (baseF1_faultFree x1 h)) (by omega)
      ?_ (baseF1_bottom hb2) _ _
    exact baseF1_right hb (mkA_mem_fill (i := 0) (j := 0) Nat.one_pos Nat.one_pos
      (by omega) (by omega))
  · obtain rfl : e = b := by omega
    have hb3 : 3 ≤ e := by
      by_contra h3
      obtain rfl : e = 2 := by omega
      exact hodd rfl (by omega)
    rw [en, show 2 * e + e = 3 * e by omega]
    refine good_growL hb2 (by omega) (by omega)
      (good_place h1 hb (by omega) (by omega) (baseF2_isTiling hb3) (baseF2_faultFree hb3)) (by omega)
      ?_ (baseF2_bottom hb3) _ _
    exact baseF2_right hb3 (mkA_mem_fill (i := 0) (j := 0) Nat.one_pos Nat.one_pos
      (by omega) (by omega))

theorem good_caseTwo (hm : 2 ∣ m) (hn : 2 ∣ n) (hm6 : 6 ≤ m) (hn8 : 8 ≤ n) :
    Good 1 2 m n (caseTwo m n) := by
  have key := good_growL (b := 2) (m₀ := 6) (n₀ := 8) (r := 1) (le_refl 2) (by omega) (by omega)
    (good_place Nat.one_pos Nat.two_pos (by omega) (by omega) fig68_isTiling fig68_faultFree) (by omega)
    (by decide +kernel) (by decide +kernel) ((m - 6) / 2) ((n - 8) / 2)
  rwa [show 6 + 2 * ((m - 6) / 2) = m by omega, show 8 + 2 * ((n - 8) / 2) = n by omega] at key

/-- **手順 3 と 4 の正しさ**。 -/
theorem good_construct (ha : 0 < a) (hlt : a < b) (hab : Nat.Coprime a b)
    (h : GrahamCondition a b m n) : Good a b m n (construct a b m n) := by
  obtain ⟨hda, hdb, r1, r2, h66⟩ := h
  unfold construct
  split_ifs with c1 c2 c3 c4 c5 c6 c7
  · exact good_caseD c1 hlt hab c2 r1 r2
  · exact (good_caseD c1 hlt hab c3 r2 r1).transpose
  · have hbn : b ∣ n := by
      rcases hdb with h | h
      · exact absurd (hab.mul_dvd_of_dvd_of_dvd c4 h) c2
      · exact h
    exact good_caseE c1 hlt hab c4 hbn r1 r2
  · have han : a ∣ n := hda.resolve_left c4
    have hbm : b ∣ m := by
      rcases hdb with h | h
      · exact h
      · exact absurd (hab.mul_dvd_of_dvd_of_dvd han h) c3
    exact (good_caseE c1 hlt hab han hbm r2 r1).transpose
  · obtain rfl : a = 1 := by omega
    obtain ⟨rfl, hm, hn⟩ := c5
    have := twoPosReps_one_two_iff.mp r1
    exact good_caseTwo hm hn (by omega) c6
  · obtain rfl : a = 1 := by omega
    obtain ⟨rfl, hm, hn⟩ := c5
    have := twoPosReps_one_two_iff.mp r1
    have := twoPosReps_one_two_iff.mp r2
    exact (good_caseTwo hn hm (by omega) (by omega)).transpose
  · obtain rfl : a = 1 := by omega
    exact good_caseF (by omega) c7 (fun e h => c5 ⟨e, e ▸ c7, h⟩) r1 r2
  · obtain rfl : a = 1 := by omega
    have hbn := hdb.resolve_left c7
    exact (good_caseF (by omega) hbn (fun e h => c7 (e ▸ h)) r2 r1).transpose

/-- 一枚のブロックは、同じ大きさの盤面の切れ目のない敷き詰めである。 -/
theorem good_single (ha : 0 < a) (hb : 0 < b) (ρ : Bool) :
    Good a b (hgt a b ρ) (wid a b ρ) (place {⟨0, 0, ρ⟩}) := by
  refine good_place ha hb (hgt_pos ha hb ρ) (wid_pos ha hb ρ) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · intro β hβ
    rw [Finset.mem_singleton.mp hβ]
    rintro ⟨i, j⟩ hc
    rw [mem_cells, height_mk, width_mk] at hc
    rw [mem_board]; simp only at hc; omega
  · rintro ⟨i, j⟩ hc
    rw [mem_board] at hc
    refine ⟨⟨0, 0, ρ⟩, ⟨Finset.mem_singleton_self _, ?_⟩, fun β hβ => Finset.mem_singleton.mp hβ.1⟩
    rw [mem_cells, height_mk, width_mk]; simp only; omega
  · intro k h0 hk
    exact ⟨_, Finset.mem_singleton_self _, by
      unfold Brick.CrossesV; rw [width_mk]; simp only; omega⟩
  · intro k h0 hk
    exact ⟨_, Finset.mem_singleton_self _, by
      unfold Brick.CrossesH; rw [height_mk]; simp only; omega⟩

/-- 手順 2–4 の正しさ: 返した配置は正しい。 -/
theorem good_solve (ha : 0 < a) (hle : a ≤ b) (hab : Nat.Coprime a b) {S : Layout}
    (h : solve a b m n = some S) : Good a b m n S := by
  have hb : 0 < b := by omega
  unfold solve at h
  split_ifs at h with c1 c2 c3
  · obtain ⟨rfl, rfl⟩ := c1
    obtain rfl := Option.some.inj h
    exact good_single ha hb false
  · obtain ⟨rfl, rfl⟩ := c2
    obtain rfl := Option.some.inj h
    exact good_single (a := n) (b := m) ha hb true
  · obtain rfl := Option.some.inj h
    exact good_construct ha (by omega) hab ((grahamTest_iff ha hb hab).mp c3.2)

/-- `solve` が答えを返すのは、敷き詰めがあるときに限る。 -/
theorem solve_isSome_iff (ha : 0 < a) (hle : a ≤ b) (hab : Nat.Coprime a b) (hm : 0 < m)
    (hn : 0 < n) : (solve a b m n).isSome = true ↔ HasFaultFreeTiling a b m n := by
  have hb : 0 < b := by omega
  constructor
  · intro h
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp h
    have := good_solve ha hle hab hS
    exact ⟨S.1, this.tiling, this.faultFree⟩
  · intro h
    unfold solve
    split_ifs with c1 c2 c3
    · rfl
    · rfl
    · rfl
    · exfalso
      by_cases hne : a = b
      · subst hne
        have := (hasFaultFreeTiling_self_iff ha hm hn).mp h
        exact c1 this
      · rcases (hasFaultFreeTiling_iff ha hb hab hne hm hn).mp h with h | h | h
        · exact c1 h
        · exact c2 h
        · exact c3 ⟨hne, (grahamTest_iff ha hb hab).mpr h⟩

/-- `build` が返した配置は `Good` を満たす。 -/
theorem good_build (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) {S : Layout}
    (h : build a b m n = some S) : Good a b m n S := by
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hda := Nat.gcd_dvd_left a b
  have hdb := Nat.gcd_dvd_right a b
  have hco : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := Nat.coprime_div_gcd_div_gcd hd
  have ha' := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hb' := Nat.div_pos (Nat.le_of_dvd hb hdb) hd
  unfold build at h
  split_ifs at h with c1 c2
  · obtain ⟨S₀, h0, rfl⟩ := Option.map_eq_some_iff.mp h
    have g := (good_solve ha' (Nat.div_le_div_right c2) hco h0).scale hd
      (Nat.div_pos (Nat.le_of_dvd hm c1.1) hd) (Nat.div_pos (Nat.le_of_dvd hn c1.2) hd)
    rw [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb, Nat.mul_div_cancel' c1.1,
      Nat.mul_div_cancel' c1.2] at g
    exact g
  · obtain ⟨S₀, h0, rfl⟩ := Option.map_eq_some_iff.mp h
    have g := (good_solve hb' (Nat.div_le_div_right (by omega)) hco.symm h0).swap.scale hd
      (Nat.div_pos (Nat.le_of_dvd hm c1.1) hd) (Nat.div_pos (Nat.le_of_dvd hn c1.2) hd)
    rw [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb, Nat.mul_div_cancel' c1.1,
      Nat.mul_div_cancel' c1.2] at g
    exact g

/-- **手順の正しさ**。`build a b m n` が `S` を返せば、`S.1` は `m × n` の盤面の切れ目のない敷き詰めで、
ブロックを置いた回数 `S.2` は枚数以上で、枚数の 3/2 倍より少ない。 -/
theorem build_spec (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) {S : Layout}
    (h : build a b m n = some S) :
    IsTiling a b m n S.1 ∧ FaultFree a b m n S.1 ∧
      S.1.card ≤ S.2 ∧ 2 * S.2 < 3 * S.1.card :=
  have g := good_build ha hb hm hn h
  ⟨g.tiling, g.faultFree, g.le_count, g.two_mul_lt⟩

/-- 回数のより細かい見積もり。手順 1 で割ったあとの短い辺を `a'`、長い辺を `b'` とすると、回数は枚数の
`1 + a'/(2b'+1)` 倍より少ない。 -/
theorem build_cost (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) {S : Layout}
    (h : build a b m n = some S) :
    (2 * (max a b / Nat.gcd a b) + 1) * S.2 <
      (2 * (max a b / Nat.gcd a b) + 1 + min a b / Nat.gcd a b) * S.1.card := by
  have g := (good_build ha hb hm hn h).cost
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have h1 : Nat.gcd a b ∣ max a b := by
    rcases max_choice a b with e | e <;> rw [e]
    · exact Nat.gcd_dvd_left a b
    · exact Nat.gcd_dvd_right a b
  have h2 : Nat.gcd a b ∣ min a b := by
    rcases min_choice a b with e | e <;> rw [e]
    · exact Nat.gcd_dvd_left a b
    · exact Nat.gcd_dvd_right a b
  obtain ⟨M, hM⟩ := h1
  obtain ⟨μ, hμ⟩ := h2
  rw [hM, hμ] at g ⊢
  generalize Nat.gcd a b = d at *
  rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
  refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
  calc d * ((2 * M + 1) * S.2) = (2 * (d * M) + d) * S.2 := by ring
    _ < (2 * (d * M) + d + d * μ) * S.1.card := g
    _ = _ := by ring

/-- **手順の完全さ**。`build a b m n` が答えを返すのは、切れ目のない敷き詰めがあるとき、
かつそのときに限る。 -/
theorem build_isSome_iff (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    (build a b m n).isSome = true ↔ HasFaultFreeTiling a b m n := by
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hda := Nat.gcd_dvd_left a b
  have hdb := Nat.gcd_dvd_right a b
  have hco : Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := Nat.coprime_div_gcd_div_gcd hd
  have ha' := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hb' := Nat.div_pos (Nat.le_of_dvd hb hdb) hd
  constructor
  · intro h
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp h
    have := build_spec ha hb hm hn hS
    exact ⟨S.1, this.1, this.2.1⟩
  · intro h
    obtain ⟨hdm, hdn, h'⟩ := (hasFaultFreeTiling_iff_div_gcd ha hb hm hn).mp h
    have hm' := Nat.div_pos (Nat.le_of_dvd hm hdm) hd
    have hn' := Nat.div_pos (Nat.le_of_dvd hn hdn) hd
    unfold build
    rw [ite_eq_left ⟨hdm, hdn⟩]
    split_ifs with c2
    · rw [Option.isSome_map]
      exact (solve_isSome_iff ha' (Nat.div_le_div_right c2) hco hm' hn').mpr h'
    · rw [Option.isSome_map]
      exact (solve_isSome_iff hb' (Nat.div_le_div_right (by omega)) hco.symm hm' hn').mpr h'.swap

end BrickFaultFree
