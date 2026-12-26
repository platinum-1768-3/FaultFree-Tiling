import Twsf030407.AB

/-!
# 作品の構成そのもの: 図三十八・図四十と、階段形の線に沿った差し込み (補題 11〜14)

`AB.lean` では、補題 8, 10〜14 と定理 9, 10 の「敷き詰められる」を `BrickFaultFree` の別の構成から導いた。
ここでは、作品の図の配置そのものを、一般の `a`, `b` と拡大の回数 `k`, `s`, `t` についての族として書き、
敷き詰めであることと貫通線がないことを証明する。

* `figG1 a b c k s t` (`c = ab`): 図三十八 (`k = s = t = 0`) を、図四十二のように横へ `k·ab`、
  図四十三のように縦へ `sa + tb` 広げたもの。大きさは `(ab + a + b + sa + tb) × (3ab + k·ab)`。
  `a = 1`, `k = s = t = 0` のときは、図二十三 (`(2b+1) × 3b`) の配置になる。
* `figG2 a b c s t`: 図四十 (`s = t = 0`) を、図四十四のように横へ `tb`、図四十五のように縦へ `sa`
  広げたもの。大きさは `(2ab + a + sa) × (2ab + b + tb)`。

領域の番号 ①〜⑩ (⑪) は作品の図のもの。`A` は縦置き (縦 `b`・横 `a`)、`B` は横置き。
-/

namespace Twsf

open BrickFaultFree

variable {a b c : ℕ}

/-- 領域の交わりのなさを、マスの座標の不等式に直して示す。 -/
local macro "rect_disjoint'" : tactic =>
  `(tactic| (rw [Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2;
             simp only [Finset.mem_union, mem_rect] at h1 h2; omega))

/-- `d ∣ x` のとき、`d ∣ l - x` と `d ∣ l` は同じ (`x ≤ l`)。 -/
theorem dvd_sub_iff' {d x l : ℕ} (hx : d ∣ x) (hle : x ≤ l) : d ∣ l - x ↔ d ∣ l := by
  constructor
  · intro h
    have e : l = (l - x) + x := by omega
    rw [e]; exact Dvd.dvd.add h hx
  · intro h
    exact Nat.dvd_sub h hx

/-! ## 図三十八と、その拡大 (図四十二・図四十三) -/

/-- 図三十八を横へ `k·ab`、縦へ `sa + tb` 広げた配置。`c` には `a * b` を入れて使う。
①: `A`、行 `[0, b)`、列 `[0, c)`。②: `B`、行 `[0, a)`、列 `[c, 3c + kc)`。
差し込み (図四十三): ① の下に `B` を `s` 段と `A` を `t` 段、② の下に `B` を `s` 段と `A` を `t` 段。
③〜⑩ は、その下に `sa + tb` だけ下げて置く。②, ⑦, ⑧, ⑨ は横に `kc` だけ長くし、⑩ は右へ `kc` ずらす (図四十二)。 -/
def figG1 (a b c k s t : ℕ) : Finset Brick :=
  fill a b true 0 0 1 b ∪ fill a b false 0 c 1 ((2 + k) * a) ∪
    fill a b false b 0 s a ∪ fill a b true (b + s * a) 0 t b ∪
    fill a b false a c s ((2 + k) * a) ∪ fill a b true (a + s * a) c t ((2 + k) * b) ∪
    fill a b false (b + (s * a + t * b)) 0 1 a ∪ fill a b true (a + b + (s * a + t * b)) 0 a 1 ∪
    fill a b false (a + b + (s * a + t * b)) a 1 a ∪ fill a b true (a + (s * a + t * b)) c 1 1 ∪
    fill a b false (a + (s * a + t * b)) (c + a) 1 ((1 + k) * a) ∪
    fill a b true (2 * a + (s * a + t * b)) (c + a) 1 ((1 + k) * b) ∪
    fill a b false (2 * a + b + (s * a + t * b)) a (b - 1) ((2 + k) * a) ∪
    fill a b true (a + (s * a + t * b)) (2 * c + k * c + a) (a + 1) (b - 1)

/-- `figG1` は敷き詰めである。 -/
theorem figG1_isTiling (ha : 1 ≤ a) (hlt : a < b) (hc : c = a * b) (k s t : ℕ) :
    IsTiling a b (c + a + b + (s * a + t * b)) (3 * c + k * c) (figG1 a b c k s t) := by
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have hac : a ≤ c := by rw [hc]; exact Nat.le_mul_of_pos_right a hb
  have eK : 2 * c + k * c = b * ((2 + k) * a) := by rw [hc]; ring
  have eK' : 2 * c + k * c = a * ((2 + k) * b) := by rw [hc]; ring
  have e1 : c + k * c = b * ((1 + k) * a) := by rw [hc]; ring
  have e1' : c + k * c = a * ((1 + k) * b) := by rw [hc]; ring
  have e9 : c - a = a * (b - 1) := by rw [Nat.mul_sub_one, ← hc]
  have e10 : c + b = b * (a + 1) := by rw [hc]; ring
  have es : s * a = a * s := Nat.mul_comm s a
  have et : t * b = b * t := Nat.mul_comm t b
  unfold figG1
  generalize hσ : s * a = σ at *
  generalize hτ : t * b = τ at *
  generalize hκ : k * c = κ at *
  have t1 : Tiles a b (rect 0 0 b c) (fill a b true 0 0 1 b) := tiles_fillA ha hb (by omega) hc
  have t2 : Tiles a b (rect 0 c a (2 * c + κ)) (fill a b false 0 c 1 ((2 + k) * a)) :=
    tiles_fillB ha hb (by omega) eK
  have i1 : Tiles a b (rect b 0 σ c) (fill a b false b 0 s a) := tiles_fillB ha hb es hba
  have i2 : Tiles a b (rect (b + σ) 0 τ c) (fill a b true (b + σ) 0 t b) := tiles_fillA ha hb et hc
  have i3 : Tiles a b (rect a c σ (2 * c + κ)) (fill a b false a c s ((2 + k) * a)) :=
    tiles_fillB ha hb es eK
  have i4 : Tiles a b (rect (a + σ) c τ (2 * c + κ)) (fill a b true (a + σ) c t ((2 + k) * b)) :=
    tiles_fillA ha hb et eK'
  have t3 : Tiles a b (rect (b + (σ + τ)) 0 a c) (fill a b false (b + (σ + τ)) 0 1 a) :=
    tiles_fillB ha hb (by omega) hba
  have t4 : Tiles a b (rect (a + b + (σ + τ)) 0 c a) (fill a b true (a + b + (σ + τ)) 0 a 1) :=
    tiles_fillA ha hb hba (by omega)
  have t5 : Tiles a b (rect (a + b + (σ + τ)) a a c) (fill a b false (a + b + (σ + τ)) a 1 a) :=
    tiles_fillB ha hb (by omega) hba
  have t6 : Tiles a b (rect (a + (σ + τ)) c b a) (fill a b true (a + (σ + τ)) c 1 1) :=
    tiles_fillA ha hb (by omega) (by omega)
  have t7 : Tiles a b (rect (a + (σ + τ)) (c + a) a (c + κ))
      (fill a b false (a + (σ + τ)) (c + a) 1 ((1 + k) * a)) := tiles_fillB ha hb (by omega) e1
  have t8 : Tiles a b (rect (2 * a + (σ + τ)) (c + a) b (c + κ))
      (fill a b true (2 * a + (σ + τ)) (c + a) 1 ((1 + k) * b)) := tiles_fillA ha hb (by omega) e1'
  have t9 : Tiles a b (rect (2 * a + b + (σ + τ)) a (c - a) (2 * c + κ))
      (fill a b false (2 * a + b + (σ + τ)) a (b - 1) ((2 + k) * a)) := tiles_fillB ha hb e9 eK
  have t10 : Tiles a b (rect (a + (σ + τ)) (2 * c + κ + a) (c + b) (c - a))
      (fill a b true (a + (σ + τ)) (2 * c + κ + a) (a + 1) (b - 1)) := tiles_fillA ha hb e10 e9
  clear eK eK' e1 e1' e9 e10 es et hσ hτ hκ hba hc
  have u2 := t1.union t2 (by rect_disjoint')
  have u3 := u2.union i1 (by rect_disjoint')
  have u4 := u3.union i2 (by rect_disjoint')
  have u5 := u4.union i3 (by rect_disjoint')
  have u6 := u5.union i4 (by rect_disjoint')
  have u7 := u6.union t3 (by rect_disjoint')
  have u8 := u7.union t4 (by rect_disjoint')
  have u9 := u8.union t5 (by rect_disjoint')
  have u10 := u9.union t6 (by rect_disjoint')
  have u11 := u10.union t7 (by rect_disjoint')
  have u12 := u11.union t8 (by rect_disjoint')
  have u13 := u12.union t9 (by rect_disjoint')
  have u14 := u13.union t10 (by rect_disjoint')
  rw [isTiling_iff_tiles]
  apply u14.congr
  ext ⟨i, j⟩
  simp only [Finset.mem_union, mem_board, mem_rect]
  omega

/-- `β` が `figG1` の部分のどれかに入っていれば、`figG1` に入っている。 -/
local macro "in_figG1" : tactic =>
  `(tactic| (simp only [figG1, Finset.mem_union, or_assoc]
             repeat first | assumption | (left; assumption) | right))

/-- `figG1` の縦線はどれもまたがれる。 -/
theorem figG1_crossesV (ha : 1 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (k s t : ℕ) :
    ∀ l, 0 < l → l < 3 * c + k * c → ∃ β ∈ figG1 a b c k s t, β.CrossesV a b l := by
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have hac : a < c := by
    have : a * 2 ≤ a * b := Nat.mul_le_mul_left a (by omega)
    omega
  have eK : 2 * c + k * c = b * ((2 + k) * a) := by rw [hc]; ring
  have e9 : c - a = a * (b - 1) := by rw [Nat.mul_sub_one, ← hc]
  have hbc : b ∣ c := ⟨a, hba⟩
  have hacd : a ∣ c := ⟨b, hc⟩
  have hbκ : b ∣ 2 * c + k * c := Dvd.dvd.add (Dvd.dvd.mul_left hbc 2) (Dvd.dvd.mul_left hbc k)
  have haκ : a ∣ 2 * c + k * c := Dvd.dvd.add (Dvd.dvd.mul_left hacd 2) (Dvd.dvd.mul_left hacd k)
  have hnba : ¬ b ∣ a := not_dvd_of_between ha hlt
  have hK0 : 0 < (2 + k) * a := Nat.mul_pos (by omega) ha
  intro l hl0 hl
  by_cases h1 : l < c
  · by_cases hal : a ∣ l
    · have hbl : ¬ b ∣ l := fun h => no_common_multiple hab hl0 (by omega) hal h
      obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := b + (s * a + t * b)) (x := 0) (p := 1)
        (q := a) (k := l) Nat.one_pos hl0 (by omega) (by simpa using hbl)
      exact ⟨β, by in_figG1, hx⟩
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := 0) (x := 0) (p := 1) (q := b) (k := l)
        Nat.one_pos hl0 (by omega) (by simpa using hal)
      exact ⟨β, by in_figG1, hx⟩
  by_cases h2 : l = c
  · have hnd : ¬ b ∣ (l - a) := by
      rw [h2]; intro h
      have := Nat.dvd_sub hbc h
      rw [Nat.sub_sub_self (by omega : a ≤ c)] at this
      exact hnba this
    obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := a + b + (s * a + t * b)) (x := a) (p := 1)
      (q := a) (k := l) Nat.one_pos (by omega) (by omega) hnd
    exact ⟨β, by in_figG1, hx⟩
  have h3 : c < l := by omega
  by_cases hbl : b ∣ (l - c)
  swap
  · obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := 0) (x := c) (p := 1) (q := (2 + k) * a)
      (k := l) Nat.one_pos h3 (by omega) hbl
    exact ⟨β, by in_figG1, hx⟩
  have hbl' : b ∣ l := (dvd_sub_iff' hbc (by omega)).mp hbl
  have hne : l ≠ a + (2 * c + k * c) := by
    rintro rfl
    exact hnba ((Nat.dvd_add_left hbκ).mp hbl')
  by_cases h4 : l < a + (2 * c + k * c)
  · have hnd : ¬ b ∣ (l - a) := by
      intro h
      have := Nat.dvd_sub hbl' h
      rw [Nat.sub_sub_self (by omega : a ≤ l)] at this
      exact hnba this
    obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := 2 * a + b + (s * a + t * b)) (x := a)
      (p := b - 1) (q := (2 + k) * a) (k := l) (by omega) (by omega) (by omega) hnd
    exact ⟨β, by in_figG1, hx⟩
  · have h5 : 2 * c + k * c + a < l := by omega
    have hnd : ¬ a ∣ (l - (2 * c + k * c + a)) := by
      intro h
      have hau : a ∣ l - (2 * c + k * c) := by
        have e : l - (2 * c + k * c) = (l - (2 * c + k * c + a)) + a := by omega
        rw [e]; exact Dvd.dvd.add h (dvd_refl a)
      have hbu : b ∣ l - (2 * c + k * c) := Nat.dvd_sub hbl' hbκ
      exact no_common_multiple hab (by omega) (by omega) hau hbu
    obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := a + (s * a + t * b)) (x := 2 * c + k * c + a)
      (p := a + 1) (q := b - 1) (k := l) (by omega) h5 (by omega) hnd
    exact ⟨β, by in_figG1, hx⟩

/-- `figG1` の横線はどれもまたがれる。縦に広げる (`s` か `t` が正) ときは `a ≥ 2` が要る。 -/
theorem figG1_crossesH (ha : 1 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (k : ℕ) {s t : ℕ} (hst : 2 ≤ a ∨ (s = 0 ∧ t = 0)) :
    ∀ l, 0 < l → l < c + a + b + (s * a + t * b) →
      ∃ β ∈ figG1 a b c k s t, β.CrossesH a b l := by
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have e9 : c - a = a * (b - 1) := by rw [Nat.mul_sub_one, ← hc]
  have hac : a ≤ c := by rw [hc]; exact Nat.le_mul_of_pos_right a hb
  have es : a * s = s * a := Nat.mul_comm a s
  have et : b * t = t * b := Nat.mul_comm b t
  have haσ : a ∣ s * a := dvd_mul_left a s
  have hbτ : b ∣ t * b := dvd_mul_left b t
  have hK0 : 0 < (2 + k) * a := Nat.mul_pos (by omega) ha
  have hK0' : 0 < (2 + k) * b := Nat.mul_pos (by omega) hb
  have hK1 : 0 < (1 + k) * b := Nat.mul_pos (by omega) hb
  intro l hl0 hl
  by_cases h1 : l < b
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := 0) (x := 0) (p := 1) (q := b) (k := l)
      hb hl0 (by omega) (by simpa using not_dvd_of_between hl0 h1)
    exact ⟨β, by in_figG1, hx⟩
  by_cases h2 : a + b + (s * a + t * b) < l
  · by_cases hbv : b ∣ (l - (a + b + (s * a + t * b)))
    swap
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := a + b + (s * a + t * b)) (x := 0) (p := a)
        (q := 1) (k := l) Nat.one_pos h2 (by omega) hbv
      exact ⟨β, by in_figG1, hx⟩
    · have hvb : b ≤ l - (a + b + (s * a + t * b)) := Nat.le_of_dvd (by omega) hbv
      have hnd : ¬ a ∣ (l - (2 * a + b + (s * a + t * b))) := by
        intro h
        have hav : a ∣ l - (a + b + (s * a + t * b)) := by
          have e : l - (a + b + (s * a + t * b)) =
              (l - (2 * a + b + (s * a + t * b))) + a := by omega
          rw [e]; exact Dvd.dvd.add h (dvd_refl a)
        exact no_common_multiple hab (by omega) (by omega) hav hbv
      obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := 2 * a + b + (s * a + t * b)) (x := a)
        (p := b - 1) (q := (2 + k) * a) (k := l) hK0 (by omega) (by omega) hnd
      exact ⟨β, by in_figG1, hx⟩
  by_cases h3 : l = a + b + (s * a + t * b)
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := 2 * a + (s * a + t * b)) (x := c + a) (p := 1)
      (q := (1 + k) * b) (k := l) hK1 (by omega) (by omega)
      (not_dvd_of_between (by omega) (by omega))
    exact ⟨β, by in_figG1, hx⟩
  by_cases h4 : a + (s * a + t * b) < l
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := a + (s * a + t * b)) (x := c) (p := 1) (q := 1)
      (k := l) Nat.one_pos h4 (by omega) (not_dvd_of_between (by omega) (by omega))
    exact ⟨β, by in_figG1, hx⟩
  -- ここからは b ≤ l ≤ a + (sa + tb)。差し込みがあるので a ≥ 2
  have ha2 : 2 ≤ a := by
    rcases hst with h | ⟨rfl, rfl⟩
    · exact h
    · omega
  have hnab : ¬ a ∣ b := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd hab h
    omega
  -- ① の下の B の段がまたぐ場合
  have viaI1 : a ∣ l → l < b + s * a → ∃ β ∈ figG1 a b c k s t, β.CrossesH a b l := by
    intro hal' hlt'
    have hlb : l ≠ b := fun h => hnab (h ▸ hal')
    have hnd : ¬ a ∣ (l - b) := by
      intro h
      have := Nat.dvd_sub hal' h
      rw [Nat.sub_sub_self (by omega : b ≤ l)] at this
      exact hnab this
    obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := b) (x := 0) (p := s) (q := a) (k := l)
      (by omega) (by omega) (by omega) hnd
    exact ⟨β, by in_figG1, hx⟩
  by_cases h5 : l < a + s * a
  · by_cases hal : a ∣ (l - a)
    swap
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := a) (x := c) (p := s) (q := (2 + k) * a)
        (k := l) hK0 (by omega) (by omega) hal
      exact ⟨β, by in_figG1, hx⟩
    · exact viaI1 ((dvd_sub_iff' (dvd_refl a) (by omega)).mp hal) (by omega)
  by_cases h6 : l = a + s * a
  · exact viaI1 (by rw [h6]; exact Dvd.dvd.add (dvd_refl a) haσ) (by omega)
  have h7 : a + s * a < l := by omega
  by_cases h8 : l = a + (s * a + t * b)
  · have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · omega
      · exact h
    have hτ : b ≤ t * b := Nat.le_mul_of_pos_left b ht0
    have hnd : ¬ b ∣ (l - (b + s * a)) := by
      intro h
      have e : l - (b + s * a) = a + (t * b - b) := by omega
      rw [e] at h
      exact not_dvd_of_between ha hlt ((Nat.dvd_add_left (Nat.dvd_sub hbτ (dvd_refl b))).mp h)
    obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := b + s * a) (x := 0) (p := t) (q := b) (k := l)
      hb (by omega) (by omega) hnd
    exact ⟨β, by in_figG1, hx⟩
  have h9 : l < a + (s * a + t * b) := by omega
  by_cases hbl : b ∣ (l - (a + s * a))
  swap
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := a + s * a) (x := c) (p := t)
      (q := (2 + k) * b) (k := l) hK0' h7 (by omega) hbl
    exact ⟨β, by in_figG1, hx⟩
  · have hge : b ≤ l - (a + s * a) := Nat.le_of_dvd (by omega) hbl
    have hnd : ¬ b ∣ (l - (b + s * a)) := by
      intro h
      have := Nat.dvd_sub hbl h
      have e : l - (a + s * a) - (l - (b + s * a)) = b - a := by omega
      rw [e] at this
      exact not_dvd_of_between (by omega) (by omega) this
    obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := b + s * a) (x := 0) (p := t) (q := b) (k := l)
      hb (by omega) (by omega) hnd
    exact ⟨β, by in_figG1, hx⟩

/-- **`figG1` は貫通線のない敷き詰めである** (`1 ≤ a < b`、互いに素。縦に広げるときは `a ≥ 2`)。 -/
theorem figG1_spec (ha : 1 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (k : ℕ) {s t : ℕ} (hst : 2 ≤ a ∨ (s = 0 ∧ t = 0)) :
    IsTiling a b (c + a + b + (s * a + t * b)) (3 * c + k * c) (figG1 a b c k s t) ∧
      FaultFree a b (c + a + b + (s * a + t * b)) (3 * c + k * c) (figG1 a b c k s t) :=
  ⟨figG1_isTiling ha hlt hc k s t,
    figG1_crossesV ha hlt hab hc k s t, figG1_crossesH ha hlt hab hc k hst⟩

/-! ## 図四十と、その拡大 (図四十四・図四十五) -/

/-- 図四十を横へ `tb`、縦へ `sa` 広げた配置。`c` には `a * b` を入れて使う。
①: `A`、行 `[0, b)`、列 `[0, c)`。②: `B`、行 `[0, a)`、列 `[c, 2c + b + tb)`。
差し込み (図四十五): ① の下と ② の下に `B` を `s` 段。③〜⑪ は、その下に `sa` だけ下げて置く。
差し込み (図四十四): ⑨ と ⑪ の間に、`B` を縦 `2b` 段・横 `t` 列。⑪ は右へ `tb` ずらす。 -/
def figG2 (a b c s t : ℕ) : Finset Brick :=
  fill a b true 0 0 1 b ∪ fill a b false 0 c 1 (a + 1 + t) ∪
    fill a b false b 0 s a ∪ fill a b false a c s (a + 1 + t) ∪
    fill a b false (b + s * a) 0 1 a ∪ fill a b true (a + b + s * a) 0 (2 * a - 1) 1 ∪
    fill a b false (a + b + s * a) a 1 a ∪ fill a b true (a + s * a) c 1 1 ∪
    fill a b false (a + s * a) (c + a) 1 1 ∪ fill a b true (2 * a + b + s * a) a (a - 1) b ∪
    fill a b false (2 * a + s * a) (c + a) b 1 ∪
    fill a b false (2 * a + c + s * a) a (b - 1) (a + 1) ∪
    fill a b false (a + s * a) (c + a + b) (2 * b) t ∪
    fill a b true (a + s * a) (c + a + b + t * b) (2 * a) (b - 1)

set_option maxHeartbeats 1600000 in
/-- `figG2` は敷き詰めである。 -/
theorem figG2_isTiling (ha2 : 2 ≤ a) (hlt : a < b) (hc : c = a * b) (s t : ℕ) :
    IsTiling a b (2 * c + a + s * a) (2 * c + b + t * b) (figG2 a b c s t) := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have e2 : c + b + t * b = b * (a + 1 + t) := by rw [hc]; ring
  have e4 : 2 * c - b = b * (2 * a - 1) := by
    have : b * (2 * a) = 2 * c := by rw [hc]; ring
    rw [Nat.mul_sub_one, this]
  have e8 : c - b = b * (a - 1) := by rw [Nat.mul_sub_one, ← hba]
  have e9 : c - a = a * (b - 1) := by rw [Nat.mul_sub_one, ← hc]
  have e10 : c + b = b * (a + 1) := by rw [hc]; ring
  have eJ : 2 * c = a * (2 * b) := by rw [hc]; ring
  have e11 : 2 * c = b * (2 * a) := by rw [hc]; ring
  have es : s * a = a * s := Nat.mul_comm s a
  have et : t * b = b * t := Nat.mul_comm t b
  unfold figG2
  generalize hσ : s * a = σ at *
  generalize hτ : t * b = τ at *
  have t1 : Tiles a b (rect 0 0 b c) (fill a b true 0 0 1 b) := tiles_fillA ha hb (by omega) hc
  have t2 : Tiles a b (rect 0 c a (c + b + τ)) (fill a b false 0 c 1 (a + 1 + t)) :=
    tiles_fillB ha hb (by omega) e2
  have i1 : Tiles a b (rect b 0 σ c) (fill a b false b 0 s a) := tiles_fillB ha hb es hba
  have i2 : Tiles a b (rect a c σ (c + b + τ)) (fill a b false a c s (a + 1 + t)) :=
    tiles_fillB ha hb es e2
  have t3 : Tiles a b (rect (b + σ) 0 a c) (fill a b false (b + σ) 0 1 a) :=
    tiles_fillB ha hb (by omega) hba
  have t4 : Tiles a b (rect (a + b + σ) 0 (2 * c - b) a) (fill a b true (a + b + σ) 0 (2 * a - 1) 1) :=
    tiles_fillA ha hb e4 (by omega)
  have t5 : Tiles a b (rect (a + b + σ) a a c) (fill a b false (a + b + σ) a 1 a) :=
    tiles_fillB ha hb (by omega) hba
  have t6 : Tiles a b (rect (a + σ) c b a) (fill a b true (a + σ) c 1 1) :=
    tiles_fillA ha hb (by omega) (by omega)
  have t7 : Tiles a b (rect (a + σ) (c + a) a b) (fill a b false (a + σ) (c + a) 1 1) :=
    tiles_fillB ha hb (by omega) (by omega)
  have t8 : Tiles a b (rect (2 * a + b + σ) a (c - b) c) (fill a b true (2 * a + b + σ) a (a - 1) b) :=
    tiles_fillA ha hb e8 hc
  have t9 : Tiles a b (rect (2 * a + σ) (c + a) c b) (fill a b false (2 * a + σ) (c + a) b 1) :=
    tiles_fillB ha hb hc (by omega)
  have t10 : Tiles a b (rect (2 * a + c + σ) a (c - a) (c + b))
      (fill a b false (2 * a + c + σ) a (b - 1) (a + 1)) := tiles_fillB ha hb e9 e10
  have tJ : Tiles a b (rect (a + σ) (c + a + b) (2 * c) τ)
      (fill a b false (a + σ) (c + a + b) (2 * b) t) := tiles_fillB ha hb eJ et
  have t11 : Tiles a b (rect (a + σ) (c + a + b + τ) (2 * c) (c - a))
      (fill a b true (a + σ) (c + a + b + τ) (2 * a) (b - 1)) := tiles_fillA ha hb e11 e9
  clear e2 e4 e8 e9 e10 eJ e11 es et hσ hτ hba hc
  have u2 := t1.union t2 (by rect_disjoint')
  have u3 := u2.union i1 (by rect_disjoint')
  have u4 := u3.union i2 (by rect_disjoint')
  have u5 := u4.union t3 (by rect_disjoint')
  have u6 := u5.union t4 (by rect_disjoint')
  have u7 := u6.union t5 (by rect_disjoint')
  have u8 := u7.union t6 (by rect_disjoint')
  have u9 := u8.union t7 (by rect_disjoint')
  have u10 := u9.union t8 (by rect_disjoint')
  have u11 := u10.union t9 (by rect_disjoint')
  have u12 := u11.union t10 (by rect_disjoint')
  have u13 := u12.union tJ (by rect_disjoint')
  have u14 := u13.union t11 (by rect_disjoint')
  rw [isTiling_iff_tiles]
  apply u14.congr
  ext ⟨i, j⟩
  simp only [Finset.mem_union, mem_board, mem_rect]
  omega

/-- `β` が `figG2` の部分のどれかに入っていれば、`figG2` に入っている。 -/
local macro "in_figG2" : tactic =>
  `(tactic| (simp only [figG2, Finset.mem_union, or_assoc]
             repeat first | assumption | (left; assumption) | right))

/-- `figG2` の縦線はどれもまたがれる。 -/
theorem figG2_crossesV (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (s t : ℕ) :
    ∀ l, 0 < l → l < 2 * c + b + t * b → ∃ β ∈ figG2 a b c s t, β.CrossesV a b l := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have e2 : b * (a + 1 + t) = c + b + t * b := by rw [hc]; ring
  have e9 : c - a = a * (b - 1) := by rw [Nat.mul_sub_one, ← hc]
  have e10 : b * (a + 1) = c + b := by rw [hc]; ring
  have et : b * t = t * b := Nat.mul_comm b t
  have hbc : b ∣ c := ⟨a, hba⟩
  have hacd : a ∣ c := ⟨b, hc⟩
  have hbcb : b ∣ c + b := Dvd.dvd.add hbc (dvd_refl b)
  have hbcbt : b ∣ c + b + t * b := Dvd.dvd.add hbcb (dvd_mul_left b t)
  have hnba : ¬ b ∣ a := not_dvd_of_between ha hlt
  intro l hl0 hl
  by_cases h1 : l < c
  · by_cases hal : a ∣ l
    · have hbl : ¬ b ∣ l := fun h => no_common_multiple hab hl0 (by omega) hal h
      obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := b + s * a) (x := 0) (p := 1)
        (q := a) (k := l) Nat.one_pos hl0 (by omega) (by simpa using hbl)
      exact ⟨β, by in_figG2, hx⟩
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := 0) (x := 0) (p := 1) (q := b) (k := l)
        Nat.one_pos hl0 (by omega) (by simpa using hal)
      exact ⟨β, by in_figG2, hx⟩
  by_cases h2 : l = c
  · have hnd : ¬ b ∣ (l - a) := by
      rw [h2]; intro h
      have := Nat.dvd_sub hbc h
      rw [Nat.sub_sub_self (by omega : a ≤ c)] at this
      exact hnba this
    obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := a + b + s * a) (x := a) (p := 1)
      (q := a) (k := l) Nat.one_pos (by omega) (by omega) hnd
    exact ⟨β, by in_figG2, hx⟩
  have h3 : c < l := by omega
  by_cases hbl : b ∣ (l - c)
  swap
  · obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := 0) (x := c) (p := 1) (q := a + 1 + t)
      (k := l) Nat.one_pos h3 (by omega) hbl
    exact ⟨β, by in_figG2, hx⟩
  have hbl' : b ∣ l := (dvd_sub_iff' hbc (by omega)).mp hbl
  -- `b ∣ l` なら、`b ∣ l - x` となるのは `b ∣ x` のときだけ
  have key : ∀ x, x ≤ l → b ∣ (l - x) → b ∣ x := by
    intro x hx h
    have := Nat.dvd_sub hbl' h
    rwa [Nat.sub_sub_self hx] at this
  by_cases h4 : l < a + (c + b)
  · have hnd : ¬ b ∣ (l - a) := fun h => hnba (key a (by omega) h)
    obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := 2 * a + c + s * a) (x := a)
      (p := b - 1) (q := a + 1) (k := l) (by omega) (by omega) (by omega) hnd
    exact ⟨β, by in_figG2, hx⟩
  have hne : l ≠ a + (c + b) := by
    rintro rfl
    exact hnba ((Nat.dvd_add_left hbcb).mp hbl')
  by_cases h5 : l < c + a + b + t * b
  · have hnd : ¬ b ∣ (l - (c + a + b)) := by
      intro h
      have h' := key (c + a + b) (by omega) h
      have e : c + a + b = a + (c + b) := by omega
      rw [e] at h'
      exact hnba ((Nat.dvd_add_left hbcb).mp h')
    obtain ⟨β, hβ, hx⟩ := fillB_crossesV ha hb (y := a + s * a) (x := c + a + b)
      (p := 2 * b) (q := t) (k := l) (by omega) (by omega) (by omega) hnd
    exact ⟨β, by in_figG2, hx⟩
  have hne' : l ≠ c + a + b + t * b := by
    intro h
    have e : c + a + b + t * b = a + (c + b + t * b) := by omega
    rw [h, e] at hbl'
    exact hnba ((Nat.dvd_add_left hbcbt).mp hbl')
  have h6 : c + a + b + t * b < l := by omega
  have hnd : ¬ a ∣ (l - (c + a + b + t * b)) := by
    intro h
    have hau : a ∣ l - (c + b + t * b) := by
      have e : l - (c + b + t * b) = (l - (c + a + b + t * b)) + a := by omega
      rw [e]; exact Dvd.dvd.add h (dvd_refl a)
    have hbu : b ∣ l - (c + b + t * b) := Nat.dvd_sub hbl' hbcbt
    exact no_common_multiple hab (by omega) (by omega) hau hbu
  obtain ⟨β, hβ, hx⟩ := fillA_crossesV ha hb (y := a + s * a) (x := c + a + b + t * b)
    (p := 2 * a) (q := b - 1) (k := l) (by omega) h6 (by omega) hnd
  exact ⟨β, by in_figG2, hx⟩

/-- `figG2` の横線はどれもまたがれる。 -/
theorem figG2_crossesH (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (s t : ℕ) :
    ∀ l, 0 < l → l < 2 * c + a + s * a → ∃ β ∈ figG2 a b c s t, β.CrossesH a b l := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hba : c = b * a := by rw [hc, mul_comm]
  have h2b : 2 * b ≤ c := by rw [hc]; exact Nat.mul_le_mul_right b ha2
  have e4 : b * (2 * a - 1) = 2 * c - b := by
    have : b * (2 * a) = 2 * c := by rw [hc]; ring
    rw [Nat.mul_sub_one, this]
  have e8 : b * (a - 1) = c - b := by rw [Nat.mul_sub_one, ← hba]
  have e9 : a * (b - 1) = c - a := by rw [Nat.mul_sub_one, ← hc]
  have es : a * s = s * a := Nat.mul_comm a s
  have haσ : a ∣ s * a := dvd_mul_left a s
  have hbc : b ∣ c := ⟨a, hba⟩
  have hacd : a ∣ c := ⟨b, hc⟩
  have hnba : ¬ b ∣ a := not_dvd_of_between ha hlt
  have hnab : ¬ a ∣ b := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd hab h
    omega
  intro l hl0 hl
  by_cases h1 : l < b
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := 0) (x := 0) (p := 1) (q := b) (k := l)
      hb hl0 (by omega) (by simpa using not_dvd_of_between hl0 h1)
    exact ⟨β, by in_figG2, hx⟩
  by_cases h2 : a + b + s * a < l
  · by_cases hbv : b ∣ (l - (a + b + s * a))
    swap
    · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := a + b + s * a) (x := 0) (p := 2 * a - 1)
        (q := 1) (k := l) Nat.one_pos h2 (by omega) hbv
      exact ⟨β, by in_figG2, hx⟩
    -- v = l - (a + sa) は b の倍数
    have hbv' : b ∣ l - (a + s * a) := by
      have e : l - (a + s * a) = (l - (a + b + s * a)) + b := by omega
      rw [e]; exact Dvd.dvd.add hbv (dvd_refl b)
    by_cases hav : a ∣ l - (a + s * a)
    · -- v は ab の倍数で 0 < v < 2c なので v = c
      have hv : l - (a + s * a) = c := by
        obtain ⟨q, hq⟩ := hab.mul_dvd_of_dvd_of_dvd hav hbv'
        rw [← hc] at hq
        have hq1 : q = 1 := by
          rcases Nat.lt_or_ge q 1 with h | h
          · have : q = 0 := by omega
            rw [this] at hq; omega
          · rcases Nat.lt_or_ge q 2 with h' | h'
            · omega
            · have := Nat.mul_le_mul_left c h'
              omega
        rw [hq, hq1, Nat.mul_one]
      have hnd : ¬ b ∣ (l - (2 * a + b + s * a)) := by
        intro h
        have e : c - b = (l - (2 * a + b + s * a)) + a := by omega
        have h' : b ∣ c - b := Nat.dvd_sub hbc (dvd_refl b)
        rw [e] at h'
        exact hnba ((Nat.dvd_add_right h).mp h')
      obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := 2 * a + b + s * a) (x := a) (p := a - 1)
        (q := b) (k := l) hb (by omega) (by omega) hnd
      exact ⟨β, by in_figG2, hx⟩
    · by_cases h3 : l < 2 * a + s * a + c
      · have hnd : ¬ a ∣ (l - (2 * a + s * a)) := by
          intro h
          apply hav
          have e : l - (a + s * a) = (l - (2 * a + s * a)) + a := by omega
          rw [e]; exact Dvd.dvd.add h (dvd_refl a)
        obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := 2 * a + s * a) (x := c + a) (p := b)
          (q := 1) (k := l) Nat.one_pos (by omega) (by omega) hnd
        exact ⟨β, by in_figG2, hx⟩
      · have hne : l ≠ 2 * a + c + s * a := by
          intro h
          have e : l - (a + s * a) = a + c := by omega
          rw [e] at hbv'
          exact hnba ((Nat.dvd_add_left hbc).mp hbv')
        have hnd : ¬ a ∣ (l - (2 * a + c + s * a)) := by
          intro h
          apply hav
          have e : l - (a + s * a) = (l - (2 * a + c + s * a)) + (a + c) := by omega
          rw [e]; exact Dvd.dvd.add h (Dvd.dvd.add (dvd_refl a) hacd)
        obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := 2 * a + c + s * a) (x := a) (p := b - 1)
          (q := a + 1) (k := l) (by omega) (by omega) (by omega) hnd
        exact ⟨β, by in_figG2, hx⟩
  by_cases h3 : l = a + b + s * a
  · have hnd : ¬ a ∣ (l - (2 * a + s * a)) := by
      intro h
      have e : b = (l - (2 * a + s * a)) + a := by omega
      apply hnab
      rw [e]; exact Dvd.dvd.add h (dvd_refl a)
    obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := 2 * a + s * a) (x := c + a) (p := b)
      (q := 1) (k := l) Nat.one_pos (by omega) (by omega) hnd
    exact ⟨β, by in_figG2, hx⟩
  by_cases h4 : a + s * a < l
  · obtain ⟨β, hβ, hx⟩ := fillA_crossesH ha hb (y := a + s * a) (x := c) (p := 1) (q := 1)
      (k := l) Nat.one_pos h4 (by omega) (not_dvd_of_between (by omega) (by omega))
    exact ⟨β, by in_figG2, hx⟩
  have viaI1 : a ∣ l → ∃ β ∈ figG2 a b c s t, β.CrossesH a b l := by
    intro hal'
    have hlb : l ≠ b := fun h => hnab (h ▸ hal')
    have hnd : ¬ a ∣ (l - b) := by
      intro h
      have := Nat.dvd_sub hal' h
      rw [Nat.sub_sub_self (by omega : b ≤ l)] at this
      exact hnab this
    obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := b) (x := 0) (p := s) (q := a) (k := l)
      (by omega) (by omega) (by omega) hnd
    exact ⟨β, by in_figG2, hx⟩
  by_cases h5 : l < a + s * a
  · by_cases hal : a ∣ (l - a)
    swap
    · obtain ⟨β, hβ, hx⟩ := fillB_crossesH ha hb (y := a) (x := c) (p := s) (q := a + 1 + t)
        (k := l) (by omega) (by omega) (by omega) hal
      exact ⟨β, by in_figG2, hx⟩
    · exact viaI1 ((dvd_sub_iff' (dvd_refl a) (by omega)).mp hal)
  · have h6 : l = a + s * a := by omega
    exact viaI1 (by rw [h6]; exact Dvd.dvd.add (dvd_refl a) haσ)

/-- **`figG2` は貫通線のない敷き詰めである** (`2 ≤ a < b`、互いに素)。 -/
theorem figG2_spec (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (hc : c = a * b)
    (s t : ℕ) :
    IsTiling a b (2 * c + a + s * a) (2 * c + b + t * b) (figG2 a b c s t) ∧
      FaultFree a b (2 * c + a + s * a) (2 * c + b + t * b) (figG2 a b c s t) :=
  ⟨figG2_isTiling ha2 hlt hc s t, figG2_crossesV ha2 hlt hab hc s t,
    figG2_crossesH ha2 hlt hab hc s t⟩

/-! ## 作品の主張との対応 -/

variable {m n : ℕ}

/-- **図三十八** (補題 8 の 3.)。`2 ≤ a < b` で互いに素なら、図三十八の配置は `(ab + a + b) × 3ab` の
貫通線のない敷き詰めである。 -/
theorem fig38_spec (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    IsTiling a b (a * b + a + b) (3 * (a * b)) (figG1 a b (a * b) 0 0 0) ∧
      FaultFree a b (a * b + a + b) (3 * (a * b)) (figG1 a b (a * b) 0 0 0) := by
  have h := figG1_spec (by omega) hlt hab rfl 0 (s := 0) (t := 0) (Or.inl ha2)
  simpa using h

/-- **図二十三** (定理 5 の証明)。`b ≥ 2` なら、図二十三の配置 (図三十八で `a = 1` としたもの) は、
`1×b` のブロックによる `(2b + 1) × 3b` の貫通線のない敷き詰めである。 -/
theorem fig23_spec (hb : 2 ≤ b) :
    IsTiling 1 b (2 * b + 1) (3 * b) (figG1 1 b b 0 0 0) ∧
      FaultFree 1 b (2 * b + 1) (3 * b) (figG1 1 b b 0 0 0) := by
  have h := figG1_spec (le_refl 1) (by omega) (Nat.coprime_one_left b) (one_mul b).symm 0
    (s := 0) (t := 0) (Or.inr ⟨rfl, rfl⟩)
  rw [show b + 1 + b + (0 * 1 + 0 * b) = 2 * b + 1 by omega, show 3 * b + 0 * b = 3 * b by omega]
    at h
  exact h

/-- **図四十** (補題 10 の 4.)。図四十の配置は `(2ab + a) × (2ab + b)` の貫通線のない敷き詰めである。 -/
theorem fig40_spec (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) :
    IsTiling a b (2 * (a * b) + a) (2 * (a * b) + b) (figG2 a b (a * b) 0 0) ∧
      FaultFree a b (2 * (a * b) + a) (2 * (a * b) + b) (figG2 a b (a * b) 0 0) := by
  have h := figG2_spec ha2 hlt hab rfl 0 0
  simpa using h

/-- **補題 11・補題 12 の構成** (図四十二・図四十三)。図三十八に、階段形の線に沿って横へ `k` 回、縦へ
`B` を `s` 段・`A` を `t` 段差し込んだ配置は、`(ab + a + b + sa + tb) × (3ab + k·ab)` の貫通線のない長方形である。 -/
theorem hnt_G1 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (k s t : ℕ) :
    HasNontrivialTiling a b (a * b + a + b + s * a + t * b) (3 * (a * b) + k * (a * b)) := by
  have h := figG1_spec (by omega) hlt hab rfl k (s := s) (t := t) (Or.inl ha2)
  rw [show a * b + a + b + (s * a + t * b) = a * b + a + b + s * a + t * b by omega] at h
  refine hnt_of_ok (by omega) (by omega) h ?_
  have h1 : 1 ≤ a * b + a + b + s * a + t * b := by omega
  have h2 : 2 * (a * b) ≤ 3 * (a * b) + k * (a * b) := by omega
  simpa using Nat.mul_le_mul h1 h2

/-- **補題 13・補題 14 の構成** (図四十四・図四十五)。図四十に、階段形の線に沿って横へ `t` 列、縦へ `s` 段
差し込んだ配置は、`(2ab + a + sa) × (2ab + b + tb)` の貫通線のない長方形である。 -/
theorem hnt_G2 (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b) (s t : ℕ) :
    HasNontrivialTiling a b (2 * (a * b) + a + s * a) (2 * (a * b) + b + t * b) := by
  have h := figG2_spec ha2 hlt hab rfl s t
  refine hnt_of_ok (by omega) (by omega) h ?_
  have h1 : 1 ≤ 2 * (a * b) + a + s * a := by omega
  have h2 : 2 * (a * b) ≤ 2 * (a * b) + b + t * b := by omega
  simpa using Nat.mul_le_mul h1 h2

/-- **定理 10 を、作品の構成だけから示したもの**。`a`, `b` が `m` または `n` の約数で、`m`, `n` がどちらも
「`ab + sa + tb`」の形で表せるなら、図三十八か図四十の配置を広げたもの (またはその転置) が、`m × n` の
貫通線のない長方形になる。`BrickFaultFree` の構成 (基本形 D, E と右端の取り替え) は使わない。 -/
theorem thm10_by_figures (ha2 : 2 ≤ a) (hlt : a < b) (hab : Nat.Coprime a b)
    (h1 : a ∣ m ∨ a ∣ n) (h2 : b ∣ m ∨ b ∣ n) (h3 : OfForm a b m) (h4 : OfForm a b n) :
    HasNontrivialTiling a b m n := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  -- ① `a ∣ n`, `b ∣ n` の場合
  have case1 : ∀ {m n : ℕ}, a ∣ n → b ∣ n → OfForm a b m → OfForm a b n →
      HasNontrivialTiling a b m n := by
    intro m n han hbn h3 h4
    obtain ⟨K, hK, rfl⟩ := thm10_case1 ha hb hab han hbn h4
    obtain ⟨s, t, hs, ht, rfl⟩ := h3
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hK
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h := hnt_G1 ha2 hlt hab w u v
    rw [show a * b + a + b + u * a + v * b = a * b + (1 + u) * a + (1 + v) * b by ring,
      show 3 * (a * b) + w * (a * b) = (3 + w) * (a * b) by ring] at h
    exact h
  -- ② `a ∣ m`, `b ∣ n` の場合
  have case2 : ∀ {m n : ℕ}, a ∣ m → b ∣ n → OfForm a b m → OfForm a b n →
      HasNontrivialTiling a b m n := by
    intro m n ham hbn h3 h4
    obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := thm10_case2 ha hb hab ham hbn h3 h4
    exact hnt_G2 ha2 hlt hab s t
  rcases h1 with ham | han <;> rcases h2 with hbm | hbn
  · exact hnt_transpose (case1 ham hbm h4 h3)
  · exact case2 ham hbn h3 h4
  · exact hnt_transpose (case2 han hbm h4 h3)
  · exact case1 han hbn h3 h4

/-! ## 日本語訳の図 (`a = 4`, `b = 9`) との一致 -/

/-- 日本語訳の図三十九、図四十二 (下)、図四十三 (下) の配置は、`figG1` に値を入れたものと一致する。 -/
theorem figG1_eq_figs :
    figG1 4 9 36 0 0 0 = fig39.toFinset ∧ figG1 4 9 36 1 0 0 = fig42.toFinset ∧
      figG1 4 9 36 0 1 1 = fig43.toFinset := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- 日本語訳の図四十一、図四十四 (右)、図四十五 (右) の配置は、`figG2` に値を入れたものと一致する。 -/
theorem figG2_eq_figs :
    figG2 4 9 36 0 0 = fig41.toFinset ∧ figG2 4 9 36 0 1 = fig44.toFinset ∧
      figG2 4 9 36 1 0 = fig45.toFinset := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Twsf
