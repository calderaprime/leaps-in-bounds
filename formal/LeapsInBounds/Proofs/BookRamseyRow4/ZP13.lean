module

public import LeapsInBounds.Proofs.BookRamseyRow4.Marked13

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# `(4,13)@34`: zero-page pairs and their ten-sets

Let `ab` be a zero-page edge (`c_ab = 0`, `D_ab = 3`). With `AD = DA`:

* `Z_D`: the eight vertices `Z` adjacent to neither `a` nor `b` carry all their deficit inside `Z`;
* `Z_nbr`: each has one neighbour in `Z` (six in `N(a)`, six in `N(b)`, by tightness);
* `W = Z ∪ {a, b}` is closed under `D` (`W_D`), each vertex of `W` has one neighbour in `W` (`W_nbr`), and each vertex
  outside `W` has five (`out_five`), one of them in `{a, b}` (`out_ab`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C13

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 34 → Fin 34 → ℤ}

/-- The red neighbourhood. -/
def Nb (A : Fin 34 → Fin 34 → ℤ) (x : Fin 34) : Finset (Fin 34) := univ.filter (fun y => A x y = 1)

/-- The vertices adjacent to neither `a` nor `b`. -/
def Zs (A : Fin 34 → Fin 34 → ℤ) (a b : Fin 34) : Finset (Fin 34) := univ.filter (fun x => A x a = 0 ∧ A x b = 0)

/-- The ten-set of the pair `a, b`. -/
def Ws (A : Fin 34 → Fin 34 → ℤ) (a b : Fin 34) : Finset (Fin 34) := insert a (insert b (Zs A a b))

section

variable (h : Avoiding 3 (13 - 1) A) {a b : Fin 34} (hab : A a b = 1) (cab : common A a b = 0)
include h

theorem card_Nb_inter (x : Fin 34) (S : Finset (Fin 34)) : ((Nb A x ∩ S).card : ℤ) = ∑ y ∈ S, A x y := by
  rw [show Nb A x ∩ S = S.filter (fun y => A x y = 1) by ext y; simp [Nb, and_comm], card_filter]
  push_cast
  apply sum_congr rfl; intro y _
  rcases h.binary x y with e | e <;> simp [e]

include hab cab

theorem not_both (x : Fin 34) : ¬ (A x a = 1 ∧ A x b = 1) := by
  rintro ⟨h1, h2⟩
  have : A a x * A x b ≤ common A a b :=
    single_le_sum (fun k (_ : k ∈ univ) => mul_nonneg (A_nonneg h a k) (A_nonneg h k b)) (mem_univ x)
  rw [h.symm a x, h1, h2] at this; omega

/-- `A y a + A y b + [y ∈ Z] = 1`. -/
theorem partition (y : Fin 34) : A y a + A y b + (if y ∈ Zs A a b then 1 else 0) = 1 := by
  have := not_both h hab cab y
  simp only [Zs, mem_filter, mem_univ, true_and]
  rcases h.binary y a with e1 | e1 <;> rcases h.binary y b with e2 | e2 <;> simp_all

theorem row_a (y : Fin 34) : deficit 3 (13 - 1) A a y = if y = b then 3 else 0 := by
  have d3 : deficit 3 (13 - 1) A a b = 3 := by have := red_common h a b hab; omega
  have s := row_sum3 h a
  split_ifs with e
  · subst e; exact d3
  · have : deficit 3 (13 - 1) A a y + deficit 3 (13 - 1) A a b ≤ ∑ z, deficit 3 (13 - 1) A a z := by
      rw [← sum_pair (f := fun z => deficit 3 (13 - 1) A a z) e]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => Dnn h a z)
    have := Dnn h a y
    omega

theorem row_b (y : Fin 34) : deficit 3 (13 - 1) A b y = if y = a then 3 else 0 :=
  row_a h (a := b) (b := a) (by rw [h.symm]; exact hab) (by rw [common_comm h]; exact cab) y

/-- `Σ_{y ∈ N(a)} D_xy = 3 A_xb`. -/
theorem sum_Na (x : Fin 34) : ∑ y, deficit 3 (13 - 1) A x y * A y a = 3 * A x b := by
  rw [← comm_AD h]
  simp only [Dsym h _ a, row_a h hab cab, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

theorem sum_Nb (x : Fin 34) : ∑ y, deficit 3 (13 - 1) A x y * A y b = 3 * A x a :=
  sum_Na h (a := b) (b := a) (by rw [h.symm]; exact hab) (by rw [common_comm h]; exact cab) x

theorem a_notin_Z : a ∉ Zs A a b := by simp [Zs, hab]

theorem b_notin_Z : b ∉ Zs A a b := by
  have : A b a = 1 := by rw [h.symm]; exact hab
  simp [Zs, this]

/-- A vertex of `Z` has no deficit outside `Z`. -/
theorem Z_D {x y : Fin 34} (hx : x ∈ Zs A a b) (hy : y ∉ Zs A a b) : deficit 3 (13 - 1) A x y = 0 := by
  have hx' : A x a = 0 ∧ A x b = 0 := by simpa [Zs] using hx
  have s1 := sum_Na h hab cab x
  have s2 := sum_Nb h hab cab x
  rw [hx'.2] at s1; rw [hx'.1] at s2
  have p := partition h hab cab y
  rw [ite_eq_right hy] at p
  have nn : ∀ z, 0 ≤ deficit 3 (13 - 1) A x z := Dnn h x
  rcases h.binary y a with e | e
  · have yb : A y b = 1 := by omega
    have := single_le_sum (fun z (_ : z ∈ univ) => mul_nonneg (nn z) (A_nonneg h z b)) (mem_univ y)
    rw [yb] at this; linarith [nn y]
  · have := single_le_sum (fun z (_ : z ∈ univ) => mul_nonneg (nn z) (A_nonneg h z a)) (mem_univ y)
    rw [e] at this; linarith [nn y]

theorem card_Z : (Zs A a b).card = 8 := by
  have p : ∑ y, (A y a + A y b + (if y ∈ Zs A a b then (1 : ℤ) else 0)) = 34 := by
    rw [sum_congr rfl (fun y _ => partition h hab cab y)]; simp
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const] at p
  have da : ∑ y, A y a = 13 := by rw [← reg13 h a]; unfold deg; exact sum_congr rfl (fun y _ => h.symm y a)
  have db : ∑ y, A y b = 13 := by rw [← reg13 h b]; unfold deg; exact sum_congr rfl (fun y _ => h.symm y b)
  rw [da, db] at p
  simp only [filter_mem_eq_inter, univ_inter, nsmul_eq_mul, mul_one] at p
  omega

/-- The degree splits over `N(a)`, `N(b)` and `Z`. -/
theorem deg_split (x : Fin 34) :
    13 = common A x a + common A x b + ((Nb A x ∩ Zs A a b).card : ℤ) := by
  rw [card_Nb_inter h]
  have : ∑ y, A x y = 13 := reg13 h x
  rw [← this]
  have e : ∀ y, A x y = A x y * A y a + A x y * A y b + (if y ∈ Zs A a b then A x y else 0) := by
    intro y; have := partition h hab cab y
    split_ifs at this ⊢ <;> linear_combination (-(A x y)) * this
  rw [sum_congr rfl (fun y _ => e y), sum_add_distrib, sum_add_distrib, ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter]
  rfl

/-- A vertex of `Z` has one neighbour in `Z`. -/
theorem Z_nbr {x : Fin 34} (hx : x ∈ Zs A a b) : (Nb A x ∩ Zs A a b).card = 1 := by
  have hx' : A x a = 0 ∧ A x b = 0 := by simpa [Zs] using hx
  have xa : x ≠ a := by rintro rfl; exact a_notin_Z h hab cab hx
  have xb : x ≠ b := by rintro rfl; exact b_notin_Z h hab cab hx
  have ca := blue_pair_red_common 3 (13 - 1) x a xa hx'.1
  have cb := blue_pair_red_common 3 (13 - 1) x b xb hx'.2
  rw [Z_D h hab cab hx (a_notin_Z h hab cab), reg13 h, reg13 h] at ca
  rw [Z_D h hab cab hx (b_notin_Z h hab cab), reg13 h, reg13 h] at cb
  have := deg_split h hab cab x
  push_cast at ca cb
  omega

theorem mem_W {x : Fin 34} : x ∈ Ws A a b ↔ x = a ∨ x = b ∨ x ∈ Zs A a b := by simp [Ws]

theorem card_W : (Ws A a b).card = 10 := by
  unfold Ws
  rw [card_insert_of_notMem, card_insert_of_notMem (b_notin_Z h hab cab), card_Z h hab cab]
  simp only [mem_insert, not_or]
  exact ⟨fun e => by rw [e, h.loopless] at hab; norm_num at hab, a_notin_Z h hab cab⟩

/-- `W` is closed under `D`. -/
theorem W_D {x y : Fin 34} (hx : x ∈ Ws A a b) (hy : y ∉ Ws A a b) : deficit 3 (13 - 1) A x y = 0 := by
  rw [mem_W h hab cab] at hx hy
  push Not at hy
  rcases hx with rfl | rfl | hx
  · rw [row_a h hab cab, ite_eq_right hy.2.1]
  · rw [row_b h hab cab, ite_eq_right hy.1]
  · exact Z_D h hab cab hx hy.2.2

theorem a_ne_b : a ≠ b := fun e => by rw [e, h.loopless] at hab; norm_num at hab

theorem sum_W (x : Fin 34) : ∑ y ∈ Ws A a b, A x y = A x a + A x b + ∑ y ∈ Zs A a b, A x y := by
  unfold Ws
  rw [sum_insert, sum_insert (b_notin_Z h hab cab)]
  · ring
  · simp only [mem_insert, not_or]; exact ⟨a_ne_b h hab cab, a_notin_Z h hab cab⟩

/-- Each vertex of `W` has one neighbour in `W`. -/
theorem W_nbr {x : Fin 34} (hx : x ∈ Ws A a b) : (Nb A x ∩ Ws A a b).card = 1 := by
  have e := card_Nb_inter h x (Ws A a b)
  rw [sum_W h hab cab] at e
  have zs : ∀ v, v = a ∨ v = b → ∑ y ∈ Zs A a b, A v y = 0 := by
    intro v hv
    apply sum_eq_zero; intro y hy
    have hy' : A y a = 0 ∧ A y b = 0 := by simpa [Zs] using hy
    rcases hv with rfl | rfl
    · rw [h.symm]; exact hy'.1
    · rw [h.symm]; exact hy'.2
  rw [mem_W h hab cab] at hx
  rcases hx with rfl | rfl | hx
  · rw [zs x (Or.inl rfl), h.loopless, hab] at e; omega
  · rw [zs x (Or.inr rfl), h.loopless, h.symm, hab] at e; omega
  · have hx' : A x a = 0 ∧ A x b = 0 := by simpa [Zs] using hx
    have z1 := Z_nbr h hab cab hx
    rw [hx'.1, hx'.2] at e
    have : ((Nb A x ∩ Zs A a b).card : ℤ) = 1 := by exact_mod_cast z1
    rw [card_Nb_inter h] at this
    omega

/-- A vertex outside `W` is adjacent to exactly one of `a, b`. -/
theorem out_ab {x : Fin 34} (hx : x ∉ Ws A a b) : A x a + A x b = 1 := by
  rw [mem_W h hab cab] at hx; push Not at hx
  have p := partition h hab cab x
  rw [ite_eq_right hx.2.2] at p; linarith

/-- A vertex outside `W` has five neighbours in `W`. -/
theorem out_five {x : Fin 34} (hx : x ∉ Ws A a b) : (Nb A x ∩ Ws A a b).card = 5 := by
  have hx' := hx
  rw [mem_W h hab cab] at hx'; push Not at hx'
  have dxa : deficit 3 (13 - 1) A x a = 0 := by
    rw [Dsym h]; exact W_D h hab cab ((mem_W h hab cab).mpr (Or.inl rfl)) hx
  have dxb : deficit 3 (13 - 1) A x b = 0 := by
    rw [Dsym h]; exact W_D h hab cab ((mem_W h hab cab).mpr (Or.inr (Or.inl rfl))) hx
  have ds := deg_split h hab cab x
  have e := card_Nb_inter h x (Ws A a b)
  rw [sum_W h hab cab] at e
  have ez := card_Nb_inter h x (Zs A a b)
  have o := out_ab h hab cab hx
  rcases h.binary x a with e1 | e1
  · have e2 : A x b = 1 := by omega
    have ca := blue_pair_red_common 3 (13 - 1) x a hx'.1 e1
    have cb := red_common h x b e2
    rw [dxa, reg13 h, reg13 h] at ca
    rw [dxb] at cb
    push_cast at ca
    omega
  · have e2 : A x b = 0 := by omega
    have cb := blue_pair_red_common 3 (13 - 1) x b hx'.2.1 e2
    have ca := red_common h x a e1
    rw [dxb, reg13 h, reg13 h] at cb
    rw [dxa] at ca
    push_cast at cb
    omega

end

section Two

variable (h : Avoiding 3 (13 - 1) A)
include h

/-- The unique `W`-neighbour. -/
theorem W_unique {a b x y : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (hx : x ∈ Ws A a b)
    (hy : y ∈ Ws A a b) (hxy : A x y = 1) {z : Fin 34} (hz : z ∈ Ws A a b) (hxz : A x z = 1) : z = y := by
  have c1 := W_nbr h hab cab hx
  rw [card_eq_one] at c1
  obtain ⟨u, hu⟩ := c1
  have my : y ∈ Nb A x ∩ Ws A a b := by simp [Nb, hxy, hy]
  have mz : z ∈ Nb A x ∩ Ws A a b := by simp [Nb, hxz, hz]
  rw [hu, mem_singleton] at my mz
  rw [my, mz]

/-- A zero-page pair meeting `W` lies in `W`. -/
theorem straddle {a b c d : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (hcd : A c d = 1)
    (ccd : common A c d = 0) (hc : c ∈ Ws A a b) : d ∈ Ws A a b := by
  by_contra hd
  have := W_D h hab cab hc hd
  have := red_common h c d hcd
  omega

/-- A zero-page pair inside `W` has the same ten-set. -/
theorem inside {a b c d : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (hcd : A c d = 1)
    (ccd : common A c d = 0) (hc : c ∈ Ws A a b) (hd : d ∈ Ws A a b) : Ws A c d = Ws A a b := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    rw [mem_W h hcd ccd]
    by_cases e1 : x = c
    · left; exact e1
    by_cases e2 : x = d
    · right; left; exact e2
    right; right
    simp only [Zs, mem_filter, mem_univ, true_and]
    constructor
    · rcases h.binary x c with e | e
      · exact e
      · exfalso; apply e2
        exact W_unique h hab cab hc hd hcd hx (by rw [h.symm]; exact e)
    · rcases h.binary x d with e | e
      · exact e
      · exfalso; apply e1
        exact W_unique h hab cab hd hc (by rw [h.symm]; exact hcd) hx (by rw [h.symm]; exact e)
  · rw [card_W h hab cab, card_W h hcd ccd]

/-- A zero-page pair outside `W` has a disjoint ten-set. -/
theorem outside {a b c d : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (hcd : A c d = 1)
    (ccd : common A c d = 0) (hc : c ∉ Ws A a b) (hd : d ∉ Ws A a b) : Disjoint (Ws A c d) (Ws A a b) := by
  have f1 := out_five h hab cab hc
  have f2 := out_five h hab cab hd
  have dj : Disjoint (Nb A c ∩ Ws A a b) (Nb A d ∩ Ws A a b) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [Nb, mem_inter, mem_filter, mem_univ, true_and] at h1 h2
    exact not_both h hcd ccd x ⟨by rw [h.symm]; exact h1.1, by rw [h.symm]; exact h2.1⟩
  have cov : Ws A a b ⊆ Nb A c ∪ Nb A d := by
    have u := card_union_of_disjoint dj
    rw [f1, f2, ← union_inter_distrib_right] at u
    have : (Nb A c ∪ Nb A d) ∩ Ws A a b = Ws A a b :=
      eq_of_subset_of_card_le inter_subset_right (by rw [u, card_W h hab cab])
    rw [← this]; exact inter_subset_left
  rw [disjoint_left]
  intro y hy hy'
  rw [mem_W h hcd ccd] at hy
  rcases hy with rfl | rfl | hy
  · exact hc hy'
  · exact hd hy'
  · have := cov hy'
    simp only [Zs, mem_filter, mem_univ, true_and] at hy
    simp only [Nb, mem_union, mem_filter, mem_univ, true_and] at this
    rcases this with e | e
    · rw [h.symm] at e; rw [e] at hy; norm_num at hy
    · rw [h.symm] at e; rw [e] at hy; norm_num at hy

/-- Three pairwise disjoint ten-sets are impossible. -/
theorem no_three {a b c d e f : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (hcd : A c d = 1)
    (ccd : common A c d = 0) (hef : A e f = 1) (cef : common A e f = 0)
    (d1 : Disjoint (Ws A a b) (Ws A c d)) (d2 : Disjoint (Ws A a b) (Ws A e f))
    (d3 : Disjoint (Ws A c d) (Ws A e f)) : False := by
  have u1 := card_union_of_disjoint d1
  have u2 := card_union_of_disjoint (disjoint_union_left.mpr ⟨d2, d3⟩)
  rw [card_W h hab cab, card_W h hcd ccd] at u1
  rw [u1, card_W h hef cef] at u2
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Ws A a b ∪ Ws A c d ∪ Ws A e f := by
    by_contra hno; push Not at hno
    have : (univ : Finset (Fin 34)) ⊆ Ws A a b ∪ Ws A c d ∪ Ws A e f := fun x _ => hno x
    have := card_le_card this
    simp only [card_univ, Fintype.card_fin] at this
    omega
  simp only [mem_union, not_or] at hv
  have f1 := out_five h hab cab hv.1.1
  have f2 := out_five h hcd ccd hv.1.2
  have f3 := out_five h hef cef hv.2
  have sub : (Nb A v ∩ Ws A a b) ∪ (Nb A v ∩ Ws A c d) ∪ (Nb A v ∩ Ws A e f) ⊆ Nb A v := by
    intro x hx; simp only [mem_union, mem_inter] at hx; rcases hx with (h1 | h1) | h1 <;> exact h1.1
  have dd1 : Disjoint (Nb A v ∩ Ws A a b) (Nb A v ∩ Ws A c d) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right d1)
  have dd2 : Disjoint (Nb A v ∩ Ws A a b ∪ Nb A v ∩ Ws A c d) (Nb A v ∩ Ws A e f) := by
    rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right d2),
      disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right d3)⟩
  have := card_le_card sub
  rw [card_union_of_disjoint dd2, card_union_of_disjoint dd1, f1, f2, f3] at this
  have dg : (Nb A v).card = 13 := by
    have := reg13 h v
    have e : ((Nb A v).card : ℤ) = deg A v := by
      have := card_Nb_inter h v univ; simp only [inter_univ] at this; rw [this]; rfl
    omega
  omega

/-- A vertex of a ten-set that is not a zero-page endpoint has red deficit 1. -/
theorem W_r1 {a b x : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (hx : x ∈ Ws A a b)
    (nz : ¬ isZPv A x) : redDef 13 A x = 1 := by
  -- the partner of x in W
  have c1 := W_nbr h hab cab hx
  rw [card_eq_one] at c1
  obtain ⟨p, hp⟩ := c1
  have pm : p ∈ Nb A x ∩ Ws A a b := by rw [hp]; exact mem_singleton_self p
  simp only [Nb, mem_inter, mem_filter, mem_univ, true_and] at pm
  have e : redDef 13 A x = deficit 3 (13 - 1) A x p := by
    unfold redDef
    rw [sum_eq_single p]
    · rw [pm.1, one_mul]
    · intro y _ hy
      by_cases yw : y ∈ Ws A a b
      · rcases h.binary x y with e | e
        · rw [e]; ring
        · exfalso; exact hy (W_unique h hab cab hx pm.2 pm.1 yw e)
      · rw [W_D h hab cab hx yw]; ring
    · intro hp'; exact absurd (mem_univ p) hp'
  have r := r13 h x
  rcases red_D h pm.1 with d | d | d
  · omega
  · omega
  · exfalso; apply nz; refine ⟨p, pm.1, ?_⟩
    have := red_common h x p pm.1; omega

end Two

end LeapsInBounds.Proofs.BookRamseyRow4.C13
