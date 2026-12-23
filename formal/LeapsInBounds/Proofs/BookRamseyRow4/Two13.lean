module

public import LeapsInBounds.Proofs.BookRamseyRow4.One13

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# `(4,13)@34`: two ten-sets

Let `W1, W2` be disjoint ten-sets holding all zero-page endpoints, and `R` the other 14 vertices. Then `R` induces a
cubic graph closed under `D` without zero-page endpoints. With `p_R` rows of red deficit 1 in `R`, the marked edges
inside `R` give `42 - 2 p_R` ordered pairs; their pages in the ten-sets support at most 3 each (7 neighbours in `R`),
and the pages in `R` at most `p_R` ordered pairs in all, since each uses a tight edge of `R` in one direction only
(`two_set`): `2 (42 - 2 p_R) ≤ 6 (20 - 2j) + p_R`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C13

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 34 → Fin 34 → ℤ}

section

variable (h : Avoiding 3 (13 - 1) A) {a b c d : Fin 34} (hab : A a b = 1) (cab : common A a b = 0)
  (hcd : A c d = 1) (ccd : common A c d = 0) (dj : Disjoint (Ws A a b) (Ws A c d))
  (hall : ∀ e, isZPv A e → e ∈ Ws A a b ∨ e ∈ Ws A c d)
include h hab cab hcd ccd dj hall

/-- The rest. -/
abbrev Rs (A : Fin 34 → Fin 34 → ℤ) (a b c d : Fin 34) : Finset (Fin 34) := univ \ (Ws A a b ∪ Ws A c d)

omit hall in
theorem mem_R {x : Fin 34} : x ∈ Rs A a b c d ↔ x ∉ Ws A a b ∧ x ∉ Ws A c d := by simp [Rs]

omit hall in
theorem card_R : (Rs A a b c d).card = 14 := by
  rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint dj, card_W h hab cab, card_W h hcd ccd]; simp

omit hall in
theorem R_D {x y : Fin 34} (hx : x ∈ Rs A a b c d) (hy : y ∉ Rs A a b c d) : deficit 3 (13 - 1) A x y = 0 := by
  rw [mem_R h hab cab hcd ccd dj] at hx
  have : y ∈ Ws A a b ∨ y ∈ Ws A c d := by
    by_contra hc; push Not at hc; exact hy ((mem_R h hab cab hcd ccd dj).mpr hc)
  rw [Dsym h]
  rcases this with e | e
  · exact W_D h hab cab e hx.1
  · exact W_D h hcd ccd e hx.2

theorem R_noZP {x : Fin 34} (hx : x ∈ Rs A a b c d) : ¬ isZPv A x := by
  intro hz
  rw [mem_R h hab cab hcd ccd dj] at hx
  rcases hall x hz with e | e
  · exact hx.1 e
  · exact hx.2 e

omit hall in
/-- The neighbourhood of a vertex splits over `W1`, `W2` and `R`. -/
theorem nb_split (x : Fin 34) :
    13 = (Nb A x ∩ Ws A a b).card + (Nb A x ∩ Ws A c d).card + (Nb A x ∩ Rs A a b c d).card := by
  have e : Nb A x = (Nb A x ∩ Ws A a b) ∪ (Nb A x ∩ Ws A c d) ∪ (Nb A x ∩ Rs A a b c d) := by
    ext y; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and, Rs]; tauto
  have d1 : Disjoint (Nb A x ∩ Ws A a b) (Nb A x ∩ Ws A c d) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right dj)
  have d2 : Disjoint (Nb A x ∩ Ws A a b ∪ Nb A x ∩ Ws A c d) (Nb A x ∩ Rs A a b c d) := by
    rw [disjoint_left]; intro y h1 h2
    simp only [mem_union, mem_inter, Rs, mem_sdiff, mem_univ, true_and, not_or] at h1 h2
    rcases h1 with h1 | h1
    · exact h2.2.1 h1.2
    · exact h2.2.2 h1.2
  have dg : (Nb A x).card = 13 := by
    have e2 : ((Nb A x).card : ℤ) = deg A x := by
      have := card_Nb_inter h x univ; simp only [inter_univ] at this; rw [this]; rfl
    have := reg13 h x; omega
  rw [← dg]; conv_lhs => rw [e]
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1]

omit hall in
theorem R_nbr {x : Fin 34} (hx : x ∈ Rs A a b c d) : (Nb A x ∩ Rs A a b c d).card = 3 := by
  rw [mem_R h hab cab hcd ccd dj] at hx
  have := nb_split h hab cab hcd ccd dj x
  rw [out_five h hab cab hx.1, out_five h hcd ccd hx.2] at this
  omega

omit hall in
theorem W1_R {x : Fin 34} (hx : x ∈ Ws A a b) : (Nb A x ∩ Rs A a b c d).card = 7 := by
  have := nb_split h hab cab hcd ccd dj x
  rw [W_nbr h hab cab hx, out_five h hcd ccd (disjoint_left.mp dj hx)] at this
  omega

omit hall in
theorem W2_R {x : Fin 34} (hx : x ∈ Ws A c d) : (Nb A x ∩ Rs A a b c d).card = 7 := by
  have := nb_split h hab cab hcd ccd dj x
  rw [W_nbr h hcd ccd hx, out_five h hab cab (disjoint_right.mp dj hx)] at this
  omega

/-- The marked pairs of a vertex of `R` lie in `R` and number `r_x`. -/
theorem R_mk {x : Fin 34} (hx : x ∈ Rs A a b c d) : ∑ y ∈ Rs A a b c d, mkI A x y = redDef 13 A x := by
  have nz := R_noZP h hab cab hcd ccd dj hall hx
  have row : ∑ y, mkI A x y = redDef 13 A x := by
    have pt : ∀ y, A x y * deficit 3 (13 - 1) A x y = mkI A x y := by
      intro y
      unfold mkI
      rcases h.binary x y with e | e
      · rw [e, ite_eq_right (fun c : (0 : ℤ) = 1 ∧ _ => by omega)]; ring
      · rcases red_D h e with dd | dd | dd
        · rw [ite_eq_right (fun c : A x y = 1 ∧ deficit 3 (13 - 1) A x y = 1 => by omega), dd]; ring
        · rw [ite_eq_left ⟨e, dd⟩, dd, e]; ring
        · exfalso; apply nz; refine ⟨y, e, ?_⟩; have := red_common h x y e; omega
    unfold redDef; exact (sum_congr rfl (fun y _ => pt y)).symm
  rw [← row, ← sum_subset (subset_univ (Rs A a b c d))]
  intro y _ hy
  unfold mkI
  rw [ite_eq_right]; intro cc
  rw [R_D h hab cab hcd ccd dj hx hy] at cc; omega

/-- A zero-page endpoint supports nothing. -/
theorem pcS_zp (S : Finset (Fin 34)) {w : Fin 34} (hz : isZPv A w) : pcS A S w = 0 := by
  apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
  by_contra hne
  have m1 : mkI A x y ≠ 0 := by intro e; rw [e] at hne; simp at hne
  have a1 : A w x ≠ 0 := by intro e; rw [e] at hne; simp at hne
  have a2 : A w y ≠ 0 := by intro e; rw [e] at hne; simp at hne
  obtain ⟨hxy, dxy⟩ := mkI_one h m1
  have wx : A w x = 1 := by rcases h.binary w x with e | e; exact absurd e a1; exact e
  have wy : A w y = 1 := by rcases h.binary w y with e | e; exact absurd e a2; exact e
  have wp : w ∈ pages A x y := (mem_pages h).mpr ⟨by rw [h.symm]; exact wx, by rw [h.symm]; exact wy⟩
  have := page_r1 h hxy dxy wp
  rw [zp_r3 h hz] at this; omega

/-- `pcS S w ≤ |N(w) ∩ S|`. -/
theorem pcS_le (S : Finset (Fin 34)) (w : Fin 34) : pcS A S w ≤ ((Nb A w ∩ S).card : ℤ) := by
  rw [card_Nb_inter h]
  unfold pcS
  apply sum_le_sum; intro x _
  have m := match_one h w x
  have nn : ∀ y, 0 ≤ mkI A x y * A w x * A w y := fun y =>
    mul_nonneg (mul_nonneg (mkI_nn h x y) (A_nonneg h w x)) (A_nonneg h w y)
  have le1 : ∑ y ∈ S, mkI A x y * A w x * A w y ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun y _ _ => nn y)) m
  rcases h.binary w x with e | e
  · have : ∑ y ∈ S, mkI A x y * A w x * A w y = 0 := sum_eq_zero (fun y _ => by rw [e]; ring)
    rw [this, e]
  · exact le1.trans (le_of_eq e.symm)

/-- The pages in `R` support at most `p_R` ordered marked pairs of `R`. -/
theorem R_pages : ∑ w ∈ Rs A a b c d, pcS A (Rs A a b c d) w ≤
    (((Rs A a b c d).filter (fun x => redDef 13 A x = 1)).card : ℤ) := by
  set R := Rs A a b c d
  set tt : Fin 34 → Fin 34 → ℤ := fun w x => ∑ y ∈ R, mkI A x y * A w x * A w y
  set τ : Fin 34 → Fin 34 → ℤ := fun w x => if A w x = 1 ∧ deficit 3 (13 - 1) A w x = 0 then 1 else 0
  have nn : ∀ w x y, 0 ≤ mkI A x y * A w x * A w y := fun w x y =>
    mul_nonneg (mul_nonneg (mkI_nn h x y) (A_nonneg h w x)) (A_nonneg h w y)
  have t1 : ∀ w x, tt w x ≤ 1 := fun w x =>
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun y _ _ => nn w x y)) (match_one h w x)
  have t0 : ∀ w x, 0 ≤ tt w x := fun w x => sum_nonneg (fun y _ => nn w x y)
  -- a nonzero tt w x means w is a page of a marked edge xy
  have tpos : ∀ w x, tt w x ≠ 0 → ∃ y, A x y = 1 ∧ deficit 3 (13 - 1) A x y = 1 ∧ A w x = 1 ∧ A w y = 1 := by
    intro w x hne
    obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hne
    have m1 : mkI A x y ≠ 0 := by intro e; rw [e] at hy; simp at hy
    have a1 : A w x ≠ 0 := by intro e; rw [e] at hy; simp at hy
    have a2 : A w y ≠ 0 := by intro e; rw [e] at hy; simp at hy
    obtain ⟨hxy, dxy⟩ := mkI_one h m1
    exact ⟨y, hxy, dxy, by rcases h.binary w x with e | e; exact absurd e a1; exact e,
      by rcases h.binary w y with e | e; exact absurd e a2; exact e⟩
  have pair : ∀ w x, tt w x + tt x w ≤ τ w x := by
    intro w x
    by_cases z1 : tt w x = 0
    · by_cases z2 : tt x w = 0
      · rw [z1, z2]; simp only [τ]; split_ifs <;> norm_num
      · obtain ⟨y, hxy, dxy, hwx, hwy⟩ := tpos x w z2
        -- x is a page of the marked edge w y: the spoke xw is tight
        have xp : x ∈ pages A w y := (mem_pages h).mpr ⟨by rw [h.symm]; exact hwx, by rw [h.symm]; exact hwy⟩
        have tg := (spokes_tight h hxy dxy xp).1
        simp only [τ]
        rw [z1, ite_eq_left ⟨by rw [h.symm]; exact hwx, tg⟩]; linarith [t1 x w]
    · obtain ⟨y, hxy, dxy, hwx, hwy⟩ := tpos w x z1
      have wp : w ∈ pages A x y := (mem_pages h).mpr ⟨by rw [h.symm]; exact hwx, by rw [h.symm]; exact hwy⟩
      obtain ⟨tg1, tg2⟩ := spokes_tight h hxy dxy wp
      by_cases z2 : tt x w = 0
      · simp only [τ]
        rw [z2, ite_eq_left ⟨hwx, by rw [Dsym h]; exact tg1⟩]; linarith [t1 w x]
      · exfalso
        obtain ⟨z, hwz, dwz, hxw, hxz⟩ := tpos x w z2
        -- the edge wx has three pages, among them y and z
        have cwx : common A w x = 3 := by have := red_common h w x hwx; rw [Dsym h] at tg1; omega
        have yp : y ∈ pages A w x := (mem_pages h).mpr ⟨hwy, hxy⟩
        have zp' : z ∈ pages A w x := (mem_pages h).mpr ⟨hwz, hxz⟩
        have yz : y ≠ z := by rintro rfl; rw [Dsym h] at tg2; omega
        have := ps13 h hwx yp zp' yz
        have := Dnn h w y; have := Dnn h x z; have := Dnn h y z
        omega
  -- the tight pairs of R
  have tight_row : ∀ w ∈ R, ∑ x ∈ R, τ w x = 3 - redDef 13 A w := by
    intro w hw
    have rm := R_mk h hab cab hcd ccd dj hall hw
    have nb := R_nbr h hab cab hcd ccd dj hw
    have : ∀ x ∈ R, τ w x = A w x - mkI A w x := by
      intro x hx
      simp only [τ, mkI]
      rcases h.binary w x with e | e
      · simp [e]
      · rcases red_D h e with dd | dd | dd
        · rw [ite_eq_left ⟨e, dd⟩, ite_eq_right (fun c : A w x = 1 ∧ _ => by omega), e]; ring
        · rw [ite_eq_right (fun c : A w x = 1 ∧ _ => by omega), ite_eq_left ⟨e, dd⟩, e]; ring
        · exfalso; apply R_noZP h hab cab hcd ccd dj hall hw; refine ⟨x, e, ?_⟩
          have := red_common h w x e; omega
    rw [sum_congr rfl this, sum_sub_distrib, rm]
    have : (((Nb A w ∩ R).card : ℕ) : ℤ) = 3 := by exact_mod_cast nb
    rw [card_Nb_inter h] at this
    linarith
  have sr : ∑ w ∈ R, redDef 13 A w = 42 - 2 * ((R.filter (fun x => redDef 13 A x = 1)).card : ℤ) := by
    have : ∀ w ∈ R, redDef 13 A w = 3 - 2 * (if redDef 13 A w = 1 then 1 else 0) := by
      intro w _; rcases r13 h w with e | e <;> simp [e]
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, card_R h hab cab hcd ccd dj]
    simp
  have st : ∑ w ∈ R, ∑ x ∈ R, τ w x = 2 * ((R.filter (fun x => redDef 13 A x = 1)).card : ℤ) := by
    rw [sum_congr rfl tight_row, sum_sub_distrib, sr, sum_const, card_R h hab cab hcd ccd dj]; simp
  have sp := sum_le_sum (fun w (hw : w ∈ R) => sum_le_sum (fun x (_ : x ∈ R) => pair w x))
  rw [st] at sp
  simp only [sum_add_distrib] at sp
  rw [sum_comm (s := R) (t := R) (f := fun w x => tt x w)] at sp
  have : ∑ w ∈ R, pcS A R w = ∑ w ∈ R, ∑ x ∈ R, tt w x := rfl
  linarith

/-- **Two ten-sets.** -/
theorem two_set : 2 * (42 - 2 * (((Rs A a b c d).filter (fun x => redDef 13 A x = 1)).card : ℤ)) ≤
    6 * (20 - (J2 A : ℤ)) + (((Rs A a b c d).filter (fun x => redDef 13 A x = 1)).card : ℤ) := by
  set R := Rs A a b c d
  set pR := ((R.filter (fun x => redDef 13 A x = 1)).card : ℤ)
  -- ordered marked pairs inside R
  have mR : ∑ x ∈ R, ∑ y ∈ R, mkI A x y = 42 - 2 * pR := by
    rw [sum_congr rfl (fun x hx => R_mk h hab cab hcd ccd dj hall hx)]
    have : ∀ w ∈ R, redDef 13 A w = 3 - 2 * (if redDef 13 A w = 1 then 1 else 0) := by
      intro w _; rcases r13 h w with e | e <;> simp [e]
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, card_R h hab cab hcd ccd dj]
    simp [pR]
  -- page incidences
  have inc : 2 * ∑ x ∈ R, ∑ y ∈ R, mkI A x y = ∑ w, pcS A R w := by
    have t2 : ∀ x y, 2 * mkI A x y = ∑ w, mkI A x y * A w x * A w y := by
      intro x y
      have : 2 * mkI A x y = mkI A x y * common A x y := by
        unfold mkI
        split_ifs with c
        · have := red_common h x y c.1; rw [c.2] at this; rw [this]; ring
        · ring
      rw [this]; unfold common; rw [mul_sum]; apply sum_congr rfl; intro w _; rw [h.symm x w]; ring
    rw [mul_sum]; simp only [mul_sum, t2]; unfold pcS
    rw [sum_congr rfl (fun x _ => sum_comm), sum_comm]
  -- split the pages
  have split : ∑ w, pcS A R w = ∑ w ∈ Ws A a b, pcS A R w + ∑ w ∈ Ws A c d, pcS A R w + ∑ w ∈ R, pcS A R w := by
    have e : (univ : Finset (Fin 34)) = Ws A a b ∪ Ws A c d ∪ R := by
      ext x; simp only [mem_univ, mem_union, true_iff, R, Rs, mem_sdiff]; tauto
    rw [e, sum_union, sum_union dj]
    rw [disjoint_left]; intro x h1 h2; simp only [R, Rs, mem_sdiff] at h2; exact h2.2 h1
  have wb : ∀ (S : Finset (Fin 34)), (∀ w ∈ S, (Nb A w ∩ R).card = 7) →
      ∑ w ∈ S, pcS A R w ≤ 6 * ((S \ Eset A).card : ℤ) := by
    intro S hS
    have : ∀ w ∈ S, pcS A R w ≤ if isZPv A w then 0 else 6 := by
      intro w hw
      split_ifs with hz
      · rw [pcS_zp h hab cab hcd ccd dj hall R hz]
      · have le := pcS_le h hab cab hcd ccd dj hall R w
        rw [hS w hw] at le
        obtain ⟨k, hk⟩ := pcS_even h R w
        omega
    have s := sum_le_sum this
    rw [sum_ite, sum_const_zero, zero_add, sum_const] at s
    have : S.filter (fun w => ¬ isZPv A w) = S \ Eset A := by ext x; simp [Eset]
    rw [this] at s; simp only [nsmul_eq_mul] at s; linarith
  have b1 := wb (Ws A a b) (fun w hw => W1_R h hab cab hcd ccd dj hw)
  have b2 := wb (Ws A c d) (fun w hw => W2_R h hab cab hcd ccd dj hw)
  have b3 := R_pages h hab cab hcd ccd dj hall
  -- |W1 \ E| + |W2 \ E| = 20 - J2
  have cE : ((Ws A a b \ Eset A).card : ℤ) + ((Ws A c d \ Eset A).card : ℤ) = 20 - (J2 A : ℤ) := by
    have e1 := card_sdiff_add_card_inter (Ws A a b) (Eset A)
    have e2 := card_sdiff_add_card_inter (Ws A c d) (Eset A)
    rw [card_W h hab cab] at e1; rw [card_W h hcd ccd] at e2
    have hJ : J2 A = (Eset A ∩ Ws A a b).card + (Eset A ∩ Ws A c d).card := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right dj)), ← inter_union_distrib_left]
      have : Eset A ∩ (Ws A a b ∪ Ws A c d) = Eset A := by
        apply inter_eq_left.mpr; intro e he
        have := hall e (by simpa [Eset] using he); simpa using this
      rw [this]; rfl
    rw [inter_comm] at e1 e2
    omega
  rw [← mR] at *
  linarith

end

end LeapsInBounds.Proofs.BookRamseyRow4.C13
