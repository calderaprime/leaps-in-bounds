module

public import LeapsInBounds.Proofs.BookRamseyRow4.Ten13

@[expose] public section

/-!
# `(4,13)@34`: one ten-set

If all zero-page endpoints lie in one ten-set `W` (with `2j` of them), the pages inside `W` support at most 10 ordered
marked pairs each and the pages outside at most `10 - j` (`out_bound`), an even number (`pcS_even`). So
`2 (102 - 2P - 6j) ≤ 10 (10 - 2j) + e (P - 10 + 2j)` with `e` the largest even number `≤ 10 - j` (`one_set`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C13

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 34 → Fin 34 → ℤ}

section

variable (h : Avoiding 3 (13 - 1) A)
include h

/-- The ordered marked pairs inside `S ∩ N(w)` are even in number. -/
theorem pcS_even (S : Finset (Fin 34)) (w : Fin 34) : Even (pcS A S w) := by
  set T : Fin 34 → Fin 34 → ℤ := fun x y => mkI A x y * A w x * A w y
  have sym : ∀ x y, T x y = T y x := by intro x y; simp only [T]; rw [mkI_symm h]; ring
  have dg : ∀ x, T x x = 0 := by
    intro x; simp only [T, mkI]; rw [h.loopless]; simp
  have e2 : pcS A S w = 2 * ∑ x ∈ S, ∑ y ∈ S, if x < y then T x y else 0 := by
    unfold pcS
    have sw : ∑ x ∈ S, ∑ y ∈ S, (if y < x then T x y else 0) = ∑ x ∈ S, ∑ y ∈ S, (if x < y then T x y else 0) := by
      rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; rw [sym]
    have split : ∀ x y, T x y = (if x < y then T x y else 0) + (if y < x then T x y else 0) := by
      intro x y
      rcases lt_trichotomy x y with c | c | c
      · rw [ite_eq_left c, ite_eq_right (not_lt.mpr c.le)]; ring
      · subst c; rw [dg]; simp
      · rw [ite_eq_right (not_lt.mpr c.le), ite_eq_left c]; ring
    change ∑ x ∈ S, ∑ y ∈ S, T x y = _
    rw [sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => split x y))]
    simp only [sum_add_distrib, sw]; ring
  rw [e2]; exact even_two_mul _

/-- Pages outside a ten-set holding all endpoints. -/
theorem out_bound {a b w : Fin 34} (hab : A a b = 1) (cab : common A a b = 0)
    (_hall : ∀ e, isZPv A e → e ∈ Ws A a b) (hw : w ∉ Ws A a b) (hr : redDef 13 A w = 1) :
    2 * pcS A univ w + ((Eset A ∩ Ws A a b).card : ℤ) ≤ 20 := by
  have cf := cap_full h hr
  have ho := half_out h hab cab hw
  have zw : ∑ e ∈ Eset A ∩ Ws A a b, A w e ≤ ((univ.filter (fun x => A w x = 1 ∧ isZPv A x)).card : ℤ) := by
    rw [card_filter]; push_cast
    have e1 : ∑ e ∈ Eset A ∩ Ws A a b, A w e =
        ∑ e ∈ Eset A ∩ Ws A a b, (if A w e = 1 ∧ isZPv A e then (1 : ℤ) else 0) := by
      apply sum_congr rfl; intro e he
      have he' : isZPv A e := by simpa [Eset] using (mem_inter.mp he).1
      rcases h.binary w e with x | x <;> simp [x, he']
    rw [e1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => by split_ifs <;> norm_num)
  linarith

/-- A zero-page endpoint has red deficit 3. -/
theorem zp_r3 {x : Fin 34} (hz : isZPv A x) : redDef 13 A x = 3 := by
  obtain ⟨b, hb, cb⟩ := hz
  have := zp_le h x
  have : zp A x b = 1 := by unfold zp; rw [ite_eq_left ⟨hb, cb⟩]
  have nn : ∀ y, 0 ≤ zp A x y := fun y => by unfold zp; split_ifs <;> norm_num
  have := single_le_sum (fun y (_ : y ∈ univ) => nn y) (mem_univ b)
  have := r13 h x
  omega

/-- In a ten-set the rows of red deficit 1 are the non-endpoints. -/
theorem W_P {a b : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) :
    (Ws A a b).filter (fun w => redDef 13 A w = 1) = Ws A a b \ Eset A := by
  ext w
  simp only [mem_filter, mem_sdiff, Eset, mem_univ, true_and]
  constructor
  · rintro ⟨hw, hr⟩; refine ⟨hw, fun hz => ?_⟩; rw [zp_r3 h hz] at hr; omega
  · rintro ⟨hw, hz⟩; exact ⟨hw, W_r1 h hab cab hw hz⟩

/-- **One ten-set.** -/
theorem one_set {a b : Fin 34} (hab : A a b = 1) (cab : common A a b = 0)
    (hall : ∀ e, isZPv A e → e ∈ Ws A a b) (c : ℤ) (_hc0 : 0 ≤ c)
    (hc : ∀ w, w ∉ Ws A a b → redDef 13 A w = 1 → pcS A univ w ≤ c) :
    2 * (102 - 2 * (Pc A : ℤ) - 3 * (J2 A : ℤ)) ≤ 10 * (10 - (J2 A : ℤ)) + c * ((Pc A : ℤ) - (10 - (J2 A : ℤ))) := by
  set W := Ws A a b
  have hJ : (J2 A : ℤ) = ((Eset A ∩ W).card : ℤ) := by
    have : Eset A ∩ W = Eset A := inter_eq_left.mpr (fun e he => hall e (by simpa [Eset] using he))
    rw [this]; rfl
  have hWE : ((W \ Eset A).card : ℤ) = 10 - (J2 A : ℤ) := by
    have := card_sdiff_add_card_inter W (Eset A)
    rw [card_W h hab cab, inter_comm] at this
    rw [hJ]; omega
  -- the count of the rows with red deficit 1 inside and outside W
  have hP : (Pc A : ℤ) = ((W \ Eset A).card : ℤ) + ((univ.filter (fun w => w ∉ W ∧ redDef 13 A w = 1)).card : ℤ) := by
    unfold Pc
    rw [← W_P h hab cab]
    have : univ.filter (fun v => redDef 13 A v = 1) =
        W.filter (fun w => redDef 13 A w = 1) ∪ univ.filter (fun w => w ∉ W ∧ redDef 13 A w = 1) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
    rw [this, card_union_of_disjoint]
    · push_cast; ring
    · rw [disjoint_left]; intro v h1 h2; simp only [mem_filter] at h1 h2; exact h2.2.1 h1.1
  have e8 := eight h
  rw [← M2_eq h] at e8 ⊢
  have tot : 2 * ∑ x, ∑ y, mkI A x y = ∑ w, pcS A univ w := by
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
  rw [tot]
  have bd : ∀ w, pcS A univ w ≤ (if w ∈ W ∧ redDef 13 A w = 1 then 10 else 0) +
      (if w ∉ W ∧ redDef 13 A w = 1 then c else 0) := by
    intro w
    by_cases hr : redDef 13 A w = 1
    · have cf := cap_full h hr
      have : (0 : ℤ) ≤ ((univ.filter (fun x => A w x = 1 ∧ isZPv A x)).card : ℤ) := by positivity
      by_cases hw : w ∈ W
      · rw [ite_eq_left ⟨hw, hr⟩, ite_eq_right (fun c => c.1 hw)]; linarith
      · rw [ite_eq_right (fun c => hw c.1), ite_eq_left ⟨hw, hr⟩]; linarith [hc w hw hr]
    · rw [pc_zero h hr, ite_eq_right (fun c => hr c.2), ite_eq_right (fun c => hr c.2)]; norm_num
  have s := sum_le_sum (fun w (_ : w ∈ univ) => bd w)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const] at s
  simp only [nsmul_eq_mul] at s
  have f1 : univ.filter (fun w => w ∈ W ∧ redDef 13 A w = 1) = W \ Eset A := by
    rw [← W_P h hab cab]; ext v; simp [W]
  rw [f1] at s
  rw [hWE] at s
  have : ((univ.filter (fun w => w ∉ W ∧ redDef 13 A w = 1)).card : ℤ) = (Pc A : ℤ) - (10 - (J2 A : ℤ)) := by
    rw [hP, hWE]; ring
  rw [this] at s
  linarith

end

end LeapsInBounds.Proofs.BookRamseyRow4.C13
