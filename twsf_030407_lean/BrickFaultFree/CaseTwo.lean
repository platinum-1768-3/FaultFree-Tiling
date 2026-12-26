import BrickFaultFree.CaseOne

/-!
# `a = 1`, `b = 2` の場合 (1×2 ブロック)

* 十分性: 面積が偶数で、両辺が 5 以上で、6×6 でなければ、切れ目のない敷き詰めがある
  (`hasFaultFreeTiling_two`)。基本形 F1 (`b = 2`, `c = 1` で 6×5) と、論文の図 1 (b) の 6×8 の
  敷き詰めから、補題 6.1 で広げる。
* 6×6 の除外 (`not_hasFaultFreeTiling_one_two_six_six`)。横線をまたぐ縦置きのブロックの枚数は
  どの線でも偶数なので、切れ目がなければ 2 枚以上。横線は 5 本あり、縦置きのブロックがまたぐ横線は
  1 本だけなので、縦置きは 10 枚以上。転置すれば横置きも 10 枚以上で、全部で 18 枚であることに反する。
-/

namespace BrickFaultFree

variable {a b m n : ℕ} {T : Finset Brick}

/-! ## 十分性 -/

/-- 有限個の検査で敷き詰めであることを確かめる。 -/
theorem isTiling_of_check (h1 : ∀ β ∈ T, β.cells a b ⊆ board m n)
    (h2 : ∀ c ∈ board m n, (T.filter (fun β => c ∈ β.cells a b)).card = 1) :
    IsTiling a b m n T := by
  refine ⟨h1, fun c hc => ?_⟩
  obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp (h2 c hc)
  have hmem : ∀ γ, (γ ∈ T ∧ c ∈ γ.cells a b) ↔ γ = β := by
    intro γ
    have h := Finset.ext_iff.mp hβ γ
    rwa [Finset.mem_filter, Finset.mem_singleton] at h
  exact ⟨β, (hmem β).mpr rfl, fun γ hγ => (hmem γ).mp hγ⟩

/-- 図 1 (b): 6×8 の敷き詰め。180 度回しても変わらない。 -/
def fig68 : Finset Brick :=
  {⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 3, true⟩, ⟨0, 4, false⟩, ⟨0, 6, false⟩,
    ⟨1, 1, false⟩, ⟨1, 4, false⟩, ⟨1, 6, true⟩, ⟨1, 7, true⟩, ⟨2, 0, false⟩,
    ⟨2, 2, true⟩, ⟨2, 3, false⟩, ⟨2, 5, true⟩, ⟨3, 0, true⟩, ⟨3, 1, true⟩,
    ⟨3, 3, false⟩, ⟨3, 6, false⟩, ⟨4, 2, false⟩, ⟨4, 4, true⟩, ⟨4, 5, false⟩,
    ⟨4, 7, true⟩, ⟨5, 0, false⟩, ⟨5, 2, false⟩, ⟨5, 5, false⟩}

theorem fig68_isTiling : IsTiling 1 2 6 8 fig68 :=
  isTiling_of_check (by decide +kernel) (by decide +kernel)

theorem fig68_rot180 : ∀ β ∈ fig68, β.rot180 1 2 6 8 ∈ fig68 := by decide +kernel

theorem fig68_faultFree : FaultFree 1 2 6 8 fig68 := by
  -- 180 度回しても変わらないので、縦線 1–4 と横線 1–3 だけを調べる
  have hV : ∀ k ∈ Finset.Icc 1 4, ∃ β ∈ fig68, β.CrossesV 1 2 k := by decide +kernel
  have hH : ∀ k ∈ Finset.Icc 1 3, ∃ β ∈ fig68, β.CrossesH 1 2 k := by decide +kernel
  exact faultFree_of_rot180 (fun β hβ => fig68_isTiling.inside one_pos two_pos hβ) fig68_rot180
    (fun k h0 h => hV k (Finset.mem_Icc.mpr ⟨h0, by omega⟩))
    (fun k h0 h => hH k (Finset.mem_Icc.mpr ⟨h0, by omega⟩))

/-- **1×2 ブロックの十分性**。面積が偶数で、両辺が 5 以上で、6×6 でない盤面には、
切れ目のない敷き詰めがある。 -/
theorem hasFaultFreeTiling_two (heven : (m * n) % 2 = 0) (h5m : 5 ≤ m) (h5n : 5 ≤ n)
    (h66 : ¬(m = 6 ∧ n = 6)) : HasFaultFreeTiling 1 2 m n := by
  -- (6 + 2i) × (5 + 2j)
  have g65 : ∀ i j, HasFaultFreeTiling 1 2 (6 + 2 * i) (5 + 2 * j) :=
    hasFaultFreeTiling_F1 (b := 2) (c := 1) (le_refl 1) (by omega)
  -- (6 + 2i) × (8 + 2j)
  have g68 : ∀ i j, HasFaultFreeTiling 1 2 (6 + 2 * i) (8 + 2 * j) :=
    lemma_6_1 (le_refl 2) (by omega) (by omega) fig68_isTiling fig68_faultFree
      (by decide +kernel) (by decide +kernel)
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rcases Nat.lt_or_ge n 8 with h8 | h8
    · have := (g68 ((n - 6) / 2) ((m - 8) / 2)).transpose
      rwa [show 6 + 2 * ((n - 6) / 2) = n by omega,
        show 8 + 2 * ((m - 8) / 2) = m by omega] at this
    · have := g68 ((m - 6) / 2) ((n - 8) / 2)
      rwa [show 6 + 2 * ((m - 6) / 2) = m by omega,
        show 8 + 2 * ((n - 8) / 2) = n by omega] at this
  · have := g65 ((m - 6) / 2) ((n - 5) / 2)
    rwa [show 6 + 2 * ((m - 6) / 2) = m by omega,
      show 5 + 2 * ((n - 5) / 2) = n by omega] at this
  · have := (g65 ((n - 6) / 2) ((m - 5) / 2)).transpose
    rwa [show 6 + 2 * ((n - 6) / 2) = n by omega,
      show 5 + 2 * ((m - 5) / 2) = m by omega] at this
  · rw [Nat.mul_mod, hm, hn] at heven
    simp at heven

/-! ## 6×6 の除外 -/

/-- 1×2 ブロックによる 6×6 の盤面の敷き詰めに切れ目がなければ、縦置きのブロックは 10 枚以上ある。 -/
theorem ten_le_card_rot (hT : IsTiling 1 2 6 6 T) (hF : FaultFree 1 2 6 6 T) :
    10 ≤ (T.filter (fun β => β.rot = true)).card := by
  have h1 : 0 < 1 := one_pos
  have h2 : 0 < 2 := two_pos
  -- 行 `s` にかかる縦置きは、上端が行 `s` か行 `s - 1` のもの。どの行でもその枚数は偶数なので、
  -- 上端が行 `s` にある縦置き (= 横線 `s + 1` をまたぐブロック) の枚数も、上から順に偶数とわかる
  have hstep : ∀ s, (rowSet 1 2 T true (s + 1)).card
      = (topSet T true (s + 1)).card + (topSet T true s).card := by
    intro s
    rw [← Finset.card_union_of_disjoint (topSet_disjoint (by omega))]
    congr 1; ext β
    have hg : hgt 1 2 true = 2 := rfl
    simp only [Finset.mem_union, mem_rowSet, mem_topSet, hg]
    constructor
    · rintro ⟨h, hρ, h3, h4⟩
      rcases Nat.lt_or_ge s β.row with h5 | h5
      · exact Or.inl ⟨h, hρ, by omega⟩
      · exact Or.inr ⟨h, hρ, by omega⟩
    · rintro (⟨h, hρ, h3⟩ | ⟨h, hρ, h3⟩) <;> exact ⟨h, hρ, by omega, by omega⟩
  have hev : ∀ s, s < 6 → 2 ∣ (topSet T true s).card := by
    intro s
    induction s with
    | zero =>
      intro hs
      have e : topSet T true 0 = rowSet 1 2 T true 0 := by
        ext β
        have hg : hgt 1 2 true = 2 := rfl
        simp only [mem_rowSet, mem_topSet, hg]
        constructor <;> rintro ⟨h, hρ, h3⟩ <;> exact ⟨h, hρ, by omega⟩
      have hrow := row_eq h1 h2 hT hs
      rw [e]; omega
    | succ s ih =>
      intro hs
      have hrow := row_eq h1 h2 hT hs
      have h3 := ih (by omega)
      have h4 := hstep s
      omega
  -- 切れ目がないので、どの横線にも 1 枚以上、したがって 2 枚以上
  have hpos : ∀ s ∈ Finset.range 5, 2 ≤ (topSet T true s).card := by
    intro s hs
    rw [Finset.mem_range] at hs
    obtain ⟨β, hβ, h3, h4⟩ := hF.2 (s + 1) (by omega) (by omega)
    have : β ∈ topSet T true s := by
      rw [mem_topSet]
      cases hρ : β.rot <;> simp [Brick.height, hρ] at h4 <;> simp [hβ] <;> omega
    exact Nat.le_of_dvd (Finset.card_pos.mpr ⟨β, this⟩) (hev s (by omega))
  have hsub : (Finset.range 5).biUnion (topSet T true) ⊆ T.filter (fun β => β.rot = true) := by
    intro β hβ
    obtain ⟨s, -, h⟩ := Finset.mem_biUnion.mp hβ
    rw [mem_topSet] at h
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (fun s _ s' _ hne => topSet_disjoint hne)] at hc
  have := Finset.sum_le_sum hpos
  simp at this
  omega

/-- 1×2 ブロックでは、6×6 の盤面に切れ目のない敷き詰めはない。 -/
theorem not_hasFaultFreeTiling_one_two_six_six : ¬ HasFaultFreeTiling 1 2 6 6 := by
  rintro ⟨T, hT, hF⟩
  have a := ten_le_card_rot hT hF
  have b := ten_le_card_rot hT.transpose hF.transpose
  have e : ((transposeT T).filter (fun β => β.rot = true)).card
      = (T.filter (fun β => ¬ β.rot = true)).card := by
    rw [← Finset.card_image_of_injective _ Brick.transpose_injective]
    congr 1; ext β
    simp only [Finset.mem_image, Finset.mem_filter, mem_transposeT]
    constructor
    · rintro ⟨γ, ⟨h, h'⟩, rfl⟩; simp [h, h']
    · rintro ⟨h, h'⟩; exact ⟨β.transpose, by simpa [h] using h', by simp⟩
  have c := Finset.card_filter_add_card_filter_not (s := T) (fun β => β.rot = true)
  have d := card_mul_area hT
  omega

end BrickFaultFree
