import BrickFaultFree

/-!
# 具体的な敷き詰めを計算で検査する関数と、その正しさ

図や表に描かれた敷き詰めを、ブロックの一覧 (`List Brick`) として書き、
`checkTiling`, `checkFF` という計算できる関数で検査する。
検査が `true` を返せば、その一覧は敷き詰め (`IsTiling`) であり、貫通線がない (`FaultFree`) ことを証明する
(`checkTiling_sound`, `checkFF_sound`)。検査の計算は Lean の核が行う (`decide +kernel`)。
-/

namespace Twsf

open BrickFaultFree

variable {a b m n : ℕ}

/-- ブロックが盤面からはみ出さない。 -/
def insideB (a b m n : ℕ) (β : Brick) : Bool :=
  Nat.ble (β.row + β.height a b) m && Nat.ble (β.col + β.width a b) n

/-- 二つのブロックが重ならない (上下か左右に離れている)。 -/
def disjB (a b : ℕ) (β γ : Brick) : Bool :=
  Nat.ble (β.row + β.height a b) γ.row || Nat.ble (γ.row + γ.height a b) β.row ||
    Nat.ble (β.col + β.width a b) γ.col || Nat.ble (γ.col + γ.width a b) β.col

/-- 一覧のどの二つのブロックも重ならない。 -/
def pairwiseB (a b : ℕ) : List Brick → Bool
  | [] => true
  | β :: L => L.all (disjB a b β) && pairwiseB a b L

/-- 敷き詰めの検査: どのブロックも盤面に収まり、どの二つも重ならず、面積の合計が盤面の面積に等しい。 -/
def checkTiling (a b m n : ℕ) (L : List Brick) : Bool :=
  L.all (insideB a b m n) && pairwiseB a b L && Nat.beq (L.length * (a * b)) (m * n)

/-- ブロックが縦線 `k` をまたぐ。 -/
def crossVB (a b k : ℕ) (β : Brick) : Bool :=
  Nat.blt β.col k && Nat.blt k (β.col + β.width a b)

/-- ブロックが横線 `k` をまたぐ。 -/
def crossHB (a b k : ℕ) (β : Brick) : Bool :=
  Nat.blt β.row k && Nat.blt k (β.row + β.height a b)

/-- 貫通線がないことの検査: 内側のどの縦線もどの横線も、どれかのブロックがまたぐ。 -/
def checkFF (a b m n : ℕ) (L : List Brick) : Bool :=
  (List.range n).all (fun k => Nat.beq k 0 || L.any (crossVB a b k)) &&
    (List.range m).all (fun k => Nat.beq k 0 || L.any (crossHB a b k))

theorem disjB_sound {β γ : Brick} (h : disjB a b β γ = true) :
    Disjoint (β.cells a b) (γ.cells a b) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  rw [mem_cells] at h1 h2
  simp only [disjB, Bool.or_eq_true, Nat.ble_eq] at h
  omega

theorem pairwiseB_sound : ∀ L : List Brick, pairwiseB a b L = true →
    L.Pairwise (fun β γ => Disjoint (β.cells a b) (γ.cells a b))
  | [], _ => List.Pairwise.nil
  | β :: L, h => by
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun γ hγ => disjB_sound (h.1 γ hγ)) (pairwiseB_sound L h.2)

/-- **`checkTiling` の正しさ**。検査が通れば、一覧は `m × n` の盤面の敷き詰めである。 -/
theorem checkTiling_sound (ha : 0 < a) (hb : 0 < b) {L : List Brick}
    (h : checkTiling a b m n L = true) : IsTiling a b m n L.toFinset := by
  classical
  simp only [checkTiling, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hin, hpw⟩, harea⟩ := h
  have harea := Nat.eq_of_beq_eq_true harea
  have hpw' := pairwiseB_sound L hpw
  have hin' : ∀ β ∈ L, β.cells a b ⊆ board m n := by
    rintro β hβ ⟨i, j⟩ hc
    have h1 := hin β hβ
    simp only [insideB, Bool.and_eq_true, Nat.ble_eq] at h1
    rw [mem_cells] at hc
    rw [mem_board]; omega
  have hnd : L.Nodup := by
    refine hpw'.imp ?_
    intro β γ hd he
    subst he
    have hne : (β.row, β.col) ∈ β.cells a b := corner_mem_cells ha hb β
    exact Finset.disjoint_left.mp hd hne hne
  have hdisj : (L.toFinset : Set Brick).PairwiseDisjoint (fun β => β.cells a b) := by
    intro β hβ γ hγ hne
    have : Std.Symm (fun β γ : Brick => Disjoint (β.cells a b) (γ.cells a b)) :=
      ⟨fun _ _ h => h.symm⟩
    exact hpw'.forall (List.mem_toFinset.mp hβ) (List.mem_toFinset.mp hγ) hne
  have hone : ∀ β ∈ L.toFinset, (β.cells a b).card = a * b := by
    intro β _
    simp only [Brick.cells, Finset.card_product, Nat.card_Ico, Nat.add_sub_cancel_left,
      Brick.height, Brick.width]
    split
    · exact Nat.mul_comm b a
    · rfl
  have hsub : L.toFinset.biUnion (fun β => β.cells a b) ⊆ board m n := by
    intro c hc
    obtain ⟨β, hβ, hc⟩ := Finset.mem_biUnion.mp hc
    exact hin' β (List.mem_toFinset.mp hβ) hc
  have hcard : (L.toFinset.biUnion (fun β => β.cells a b)).card = (board m n).card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hone, List.toFinset_card_of_nodup hnd,
      harea]
    simp [board]
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  refine ⟨fun β hβ => hin' β (List.mem_toFinset.mp hβ), fun c hc => ?_⟩
  rw [← heq] at hc
  obtain ⟨β, hβ, hβc⟩ := Finset.mem_biUnion.mp hc
  refine ⟨β, ⟨hβ, hβc⟩, ?_⟩
  rintro γ ⟨hγ, hγc⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hγ hβ hne) hγc hβc

/-- **`checkFF` の正しさ**。検査が通れば、一覧の敷き詰めに貫通線はない。 -/
theorem checkFF_sound {L : List Brick} (h : checkFF a b m n L = true) :
    FaultFree a b m n L.toFinset := by
  simp only [checkFF, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.any_eq_true] at h
  refine ⟨fun k h0 hk => ?_, fun k h0 hk => ?_⟩
  · rcases h.1 k hk with h' | ⟨β, hβ, hc⟩
    · have := Nat.eq_of_beq_eq_true h'; omega
    · simp only [crossVB, Bool.and_eq_true, Nat.blt_eq] at hc
      exact ⟨β, List.mem_toFinset.mpr hβ, hc⟩
  · rcases h.2 k hk with h' | ⟨β, hβ, hc⟩
    · have := Nat.eq_of_beq_eq_true h'; omega
    · simp only [crossHB, Bool.and_eq_true, Nat.blt_eq] at hc
      exact ⟨β, List.mem_toFinset.mpr hβ, hc⟩

/-- 二つの検査が通れば、敷き詰めであり、貫通線がない。 -/
theorem check_sound (ha : 0 < a) (hb : 0 < b) {L : List Brick}
    (h1 : checkTiling a b m n L = true) (h2 : checkFF a b m n L = true) :
    IsTiling a b m n L.toFinset ∧ FaultFree a b m n L.toFinset :=
  ⟨checkTiling_sound ha hb h1, checkFF_sound h2⟩

/-- 検査が通れば、枚数とブロックの面積 `ab` の積は、盤面の面積 `mn` に等しい。 -/
theorem card_of_check (ha : 0 < a) (hb : 0 < b) {L : List Brick}
    (h : checkTiling a b m n L = true) : L.toFinset.card * (a * b) = m * n :=
  card_mul_area (checkTiling_sound ha hb h)

end Twsf
