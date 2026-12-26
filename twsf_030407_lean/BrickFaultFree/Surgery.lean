import BrickFaultFree.Tiles

/-!
# 右端の手術: 切れ目のない敷き詰めの横幅を広げる

切れ目のない `m × n` の敷き詰めの右端に、同じ向きのブロックを積んだ「柱」があるとき、
その柱を取り除いて別の埋め方に置き換え、上下に帯を足すことで、横幅を広げた切れ目のない敷き詰めを作る。
縦の長さや、`a` の倍数だけの幅は、基本形 D, E のほうにはじめから組み込んである (`BaseD.lean`, `CaseII.lean`)。

* `surgery`: 一般の形。
* `widen`, `widen_spec`: 横幅を `b` 広げる操作と、その正しさ。
* `widen`, `widenTimes`: 右端の `A` 型 (回したブロック) `a` 枚の柱を使って横幅を `b` ずつ広げる。

`a = 1` の場合に縦の長さを伸ばすときは、転置してこれらを使う (`CaseOne.lean`)。
-/

namespace BrickFaultFree

variable {a b : ℕ}

/-- **右端の手術 (一般形)**。
`T` の右端の長方形 `rect r (n - w) h w` を敷き詰めている部分 `S` を取り除き、
横に `d` 広げた長方形を `U` で埋め直し、その上下の幅 `d` の帯を `V₁`, `V₂` で埋める。
手術で影響を受ける線 (縦線 `n - w < k < n + d` と横線 `r < k < r + h`) がまたがれていれば、
結果は `m × (n + d)` の切れ目のない敷き詰めになる。 -/
theorem surgery (ha : 0 < a) (hb : 0 < b) {T S U V₁ V₂ : Finset Brick} {m n r h w d : ℕ}
    (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hS : S ⊆ T) (hSt : Tiles a b (rect r (n - w) h w) S)
    (hw0 : 0 < w) (hw : w ≤ n) (hrh : r + h ≤ m)
    (hU : Tiles a b (rect r (n - w) h (w + d)) U)
    (hV₁ : Tiles a b (rect 0 n r d) V₁)
    (hV₂ : Tiles a b (rect (r + h) n (m - (r + h)) d) V₂)
    (hcv : ∀ k, n - w < k → k < n + d → ∃ β ∈ (T \ S) ∪ U ∪ V₁ ∪ V₂, β.CrossesV a b k)
    (hch : ∀ k, r < k → k < r + h → ∃ β ∈ (T \ S) ∪ U ∪ V₁ ∪ V₂, β.CrossesH a b k) :
    IsTiling a b m (n + d) ((T \ S) ∪ U ∪ V₁ ∪ V₂) ∧
      FaultFree a b m (n + d) ((T \ S) ∪ U ∪ V₁ ∪ V₂) := by
  constructor
  · have t1 := (isTiling_iff_tiles.mp hT).sdiff hS hSt
    have d1 : Disjoint (board m n \ rect r (n - w) h w) (rect r (n - w) h (w + d)) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_sdiff, mem_board, mem_rect] at h1 h2
      omega
    have t2 := t1.union hU d1
    have d2 : Disjoint (board m n \ rect r (n - w) h w ∪ rect r (n - w) h (w + d))
        (rect 0 n r d) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_sdiff, mem_board, mem_rect] at h1 h2
      omega
    have t3 := t2.union hV₁ d2
    have d3 : Disjoint (board m n \ rect r (n - w) h w ∪ rect r (n - w) h (w + d) ∪ rect 0 n r d)
        (rect (r + h) n (m - (r + h)) d) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_sdiff, mem_board, mem_rect] at h1 h2
      omega
    have t4 := t3.union hV₂ d3
    rw [isTiling_iff_tiles]
    apply t4.congr
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_board, mem_rect]
    omega
  · constructor
    · intro k hk0 hk
      by_cases hlt : n - w < k
      · exact hcv k hlt hk
      · obtain ⟨β, hβ, hc1, hc2⟩ := hF.1 k hk0 (by omega)
        refine ⟨β, ?_, hc1, hc2⟩
        have hβ' : β ∈ T \ S := by
          rw [Finset.mem_sdiff]
          refine ⟨hβ, fun hβS => ?_⟩
          have := hSt.inside_rect ha hb hβS
          omega
        simp only [Finset.mem_union]; tauto
    · intro k hk0 hk
      by_cases hin : r < k ∧ k < r + h
      · exact hch k hin.1 hin.2
      · obtain ⟨β, hβ, hc1, hc2⟩ := hF.2 k hk0 hk
        refine ⟨β, ?_, hc1, hc2⟩
        have hβ' : β ∈ T \ S := by
          rw [Finset.mem_sdiff]
          refine ⟨hβ, fun hβS => ?_⟩
          have := hSt.inside_rect ha hb hβS
          omega
        simp only [Finset.mem_union]; tauto

/-- 横幅を `b` 広げるとき、新しく置くブロック。`r = a r'` は柱の上端の行、`q'` は柱より下の行数を `a` で割った数。
順に、`B` 型 `b` 枚の柱、`A` 型 `a` 枚の柱、上の帯、下の帯。 -/
def widenNew (a b r' q' n : ℕ) : Finset Brick :=
  fill a b false (a * r') (n - a) b 1 ∪ fill a b true (a * r') (n - a + b) a 1 ∪
    fill a b false 0 n r' 1 ∪ fill a b false (a * r' + a * b) n q' 1

/-- **横幅を `b` 広げる操作**: 右端の `A` 型の柱を取り除き、`widenNew` を置く。 -/
def widen (a b r' q' n : ℕ) (T : Finset Brick) : Finset Brick :=
  (T \ fill a b true (a * r') (n - a) a 1) ∪ widenNew a b r' q' n

/-- **`widen` の正しさ**。`a < b` とする。
右端に `A` 型 (回したブロック、横 `a`・縦 `b`) を `a` 枚積んだ柱 (行 `r = a r'` から `a b` 行ぶん) があり、
その上の行数 `r` と下の行数がともに `a` の倍数で、少なくとも一方が正であるとき、
柱を「`B` 型 `b` 枚の柱 + `A` 型 `a` 枚の柱」に置き換え、上下に `B` 型を積んだ幅 `b` の帯を足すと、
切れ目のない敷き詰めになる。 -/
theorem widen_spec (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hlt : a < b)
    {T : Finset Brick} {m n r r' q' : ℕ}
    (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hS : fill a b true r (n - a) a 1 ⊆ T) (han : a ≤ n)
    (hr : r = a * r') (hm : m = r + a * b + a * q') (hne : 0 < r' ∨ 0 < q') :
    IsTiling a b m (n + b) (widen a b r' q' n T) ∧
      FaultFree a b m (n + b) (widen a b r' q' n T) := by
  have hba : b * a = a * b := mul_comm b a
  have hSt : Tiles a b (rect r (n - a) (a * b) a) (fill a b true r (n - a) a 1) :=
    tiles_fillA ha hb hba.symm (by omega)
  have hU1 : Tiles a b (rect r (n - a) (a * b) b) (fill a b false r (n - a) b 1) :=
    tiles_fillB ha hb rfl (by omega)
  have hU2 : Tiles a b (rect r (n - a + b) (a * b) a) (fill a b true r (n - a + b) a 1) :=
    tiles_fillA ha hb hba.symm (by omega)
  have hU : Tiles a b (rect r (n - a) (a * b) (a + b))
      (fill a b false r (n - a) b 1 ∪ fill a b true r (n - a + b) a 1) := by
    refine (hU1.union hU2 ?_).congr ?_
    · rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [mem_rect] at h1 h2
      omega
    · ext ⟨i, j⟩
      simp only [Finset.mem_union, mem_rect]
      omega
  have hV₁ : Tiles a b (rect 0 n r b) (fill a b false 0 n r' 1) :=
    tiles_fillB ha hb hr (by omega)
  have hV₂ : Tiles a b (rect (r + a * b) n (m - (r + a * b)) b)
      (fill a b false (r + a * b) n q' 1) :=
    tiles_fillB ha hb (by omega) (by omega)
  have e : widen a b r' q' n T = (T \ fill a b true r (n - a) a 1) ∪
      (fill a b false r (n - a) b 1 ∪ fill a b true r (n - a + b) a 1) ∪
      fill a b false 0 n r' 1 ∪ fill a b false (r + a * b) n q' 1 := by
    simp only [widen, widenNew, ← hr, Finset.union_assoc]
  rw [e]
  apply surgery ha hb hT hF hS hSt ha han (by omega) hU hV₁ hV₂
  · -- 縦線
    intro k hk1 hk2
    rcases lt_trichotomy k (n - a + b) with hlt' | heq | hgt'
    · obtain ⟨β, hβ, hc⟩ := fillB_crossesV ha hb (y := r) (x := n - a) (p := b) (q := 1) (k := k)
        hb hk1 (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by simp only [Finset.mem_union]; tauto, hc⟩
    · rcases hne with h | h
      · obtain ⟨β, hβ, hc⟩ := fillB_crossesV ha hb (y := 0) (x := n) (p := r') (q := 1) (k := k)
          h (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
        exact ⟨β, by simp only [Finset.mem_union]; tauto, hc⟩
      · obtain ⟨β, hβ, hc⟩ := fillB_crossesV ha hb (y := r + a * b) (x := n) (p := q') (q := 1)
          (k := k) h (by omega) (by omega) (not_dvd_of_between (by omega) (by omega))
        exact ⟨β, by simp only [Finset.mem_union]; tauto, hc⟩
    · obtain ⟨β, hβ, hc⟩ := fillA_crossesV ha hb (y := r) (x := n - a + b) (p := a) (q := 1)
        (k := k) ha hgt' (by omega) (not_dvd_of_between (by omega) (by omega))
      exact ⟨β, by simp only [Finset.mem_union]; tauto, hc⟩
  · -- 横線
    intro k hk1 hk2
    by_cases hd : a ∣ (k - r)
    · have hnd : ¬ b ∣ (k - r) := fun hd' =>
        no_common_multiple hab (by omega) (by omega) hd hd'
      obtain ⟨β, hβ, hc⟩ := fillA_crossesH ha hb (y := r) (x := n - a + b) (p := a) (q := 1)
        (k := k) Nat.one_pos hk1 (by omega) hnd
      exact ⟨β, by simp only [Finset.mem_union]; tauto, hc⟩
    · obtain ⟨β, hβ, hc⟩ := fillB_crossesH ha hb (y := r) (x := n - a) (p := b) (q := 1)
        (k := k) Nat.one_pos hk1 (by omega) hd
      exact ⟨β, by simp only [Finset.mem_union]; tauto, hc⟩

/-- 広げたあとの右端にも、同じ形の柱がある。 -/
theorem widen_stack {T : Finset Brick} {n r r' q' : ℕ} (hr : r = a * r')
    (han : a ≤ n) : fill a b true r (n + b - a) a 1 ⊆ widen a b r' q' n T := by
  have e : n + b - a = n - a + b := by omega
  rw [e]
  intro β hβ
  simp only [widen, widenNew, ← hr, Finset.mem_union]; tauto

/-- 取り除く柱以外のブロックは残る。 -/
theorem mem_widen {T : Finset Brick} {n r r' q' : ℕ} (hr : r = a * r') {β : Brick} (hβ : β ∈ T)
    (hβS : β ∉ fill a b true r (n - a) a 1) : β ∈ widen a b r' q' n T := by
  simp only [widen, ← hr, Finset.mem_union, Finset.mem_sdiff]
  exact Or.inl ⟨hβ, hβS⟩

/-- **横幅を `b` 広げる** (論文の補題 4.1)。`widen` で広げると、右端に同じ形の柱があり、
もとの柱以外のブロックはすべて残る。 -/
theorem extend_b_full (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hlt : a < b)
    {T : Finset Brick} {m n r r' q' : ℕ}
    (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hS : fill a b true r (n - a) a 1 ⊆ T) (han : a ≤ n)
    (hr : r = a * r') (hm : m = r + a * b + a * q') (hne : 0 < r' ∨ 0 < q') :
    ∃ T', IsTiling a b m (n + b) T' ∧ FaultFree a b m (n + b) T' ∧
      fill a b true r (n + b - a) a 1 ⊆ T' ∧
      (∀ β ∈ T, β ∉ fill a b true r (n - a) a 1 → β ∈ T') := by
  have key := widen_spec ha hb hab hlt hT hF hS han hr hm hne
  exact ⟨_, key.1, key.2, widen_stack hr han, fun _ => mem_widen hr⟩

/-- `widen` を `t` 回くり返す。 -/
def widenTimes (a b r' q' n : ℕ) : ℕ → Finset Brick → Finset Brick
  | 0, T => T
  | t + 1, T => widen a b r' q' (n + b * t) (widenTimes a b r' q' n t T)

/-- **`t` 回広げる**。横幅が `b * t` 広がり、右端の柱が保たれ、`B` 型のブロックはすべて残る。 -/
theorem widenTimes_spec (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hlt : a < b)
    {T : Finset Brick} {m n r r' q' : ℕ}
    (hT : IsTiling a b m n T) (hF : FaultFree a b m n T)
    (hS : fill a b true r (n - a) a 1 ⊆ T) (han : a ≤ n)
    (hr : r = a * r') (hm : m = r + a * b + a * q') (hne : 0 < r' ∨ 0 < q') (t : ℕ) :
    IsTiling a b m (n + b * t) (widenTimes a b r' q' n t T) ∧
      FaultFree a b m (n + b * t) (widenTimes a b r' q' n t T) ∧
      fill a b true r (n + b * t - a) a 1 ⊆ widenTimes a b r' q' n t T ∧
      (∀ β ∈ T, β.rot = false → β ∈ widenTimes a b r' q' n t T) := by
  induction t with
  | zero => exact ⟨hT, hF, hS, fun β hβ _ => hβ⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have key := widen_spec ha hb hab hlt h1 h2 h3 (by omega) hr hm hne
    have e : n + b * (t + 1) = n + b * t + b := by rw [Nat.mul_succ]; omega
    rw [e]
    refine ⟨key.1, key.2, widen_stack hr (by omega), fun β hβ hρ => ?_⟩
    refine mem_widen hr (h4 β hβ hρ) fun h => ?_
    rw [rot_of_mem_fill h] at hρ
    exact absurd hρ (by decide)

end BrickFaultFree
