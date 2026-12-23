module

public import LeapsInBounds.Proofs.BookRamseyRow4.Base13

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# `(4,13)@34`: marked edges and their pages

A red edge is *marked* if it has two pages (`D = 1`). In the 13-regular colouring:

* `comm_AD`: `AD = DA` (the common-neighbour formula makes `D` a polynomial in `A` and `J`);
* `spokes_tight`: the four spokes of a marked edge are tight;
* `page_r1`: a page of a marked edge has red deficit 1;
* `cap_full`: a page `w` supports at most `10 - z_w` ordered marked pairs, `z_w` the number of its neighbours that are
  zero-page endpoints (the marked edges inside `N(w)` form a matching that avoids `w`'s marked neighbour, its two
  pages and the zero-page endpoints);
* `eight`: the marked-edge count, `102 - 2P - 6j ≤ 5P`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C13

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 34 → Fin 34 → ℤ}

/-- The marked indicator of an ordered pair. -/
def mkI (A : Fin 34 → Fin 34 → ℤ) (x y : Fin 34) : ℤ :=
  if A x y = 1 ∧ deficit 3 (13 - 1) A x y = 1 then 1 else 0

/-- Zero-page endpoints. -/
abbrev isZPv (A : Fin 34 → Fin 34 → ℤ) (v : Fin 34) : Prop := ∃ x, A v x = 1 ∧ common A v x = 0

/-- The ordered marked pairs inside `S ∩ N(w)`. -/
def pcS (A : Fin 34 → Fin 34 → ℤ) (S : Finset (Fin 34)) (w : Fin 34) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ S, mkI A x y * A w x * A w y

section

variable (h : Avoiding 3 (13 - 1) A)
include h

theorem ps13 {o x y z : Fin 34} (hox : A o x = 1) (hy : y ∈ pages A o x) (hz : z ∈ pages A o x) (hne : y ≠ z) :
    deficit 3 (13 - 1) A o y + deficit 3 (13 - 1) A o z + deficit 3 (13 - 1) A x y + deficit 3 (13 - 1) A x z +
      deficit 3 (13 - 1) A y z ≤ common A o x - 2 :=
  page_slack h (reg13 h) (by norm_num) (by norm_num) hox hy hz hne

theorem Dnn (x y : Fin 34) : 0 ≤ deficit 3 (13 - 1) A x y := deficit_nonnegative h x y

theorem Dsym (x y : Fin 34) : deficit 3 (13 - 1) A x y = deficit 3 (13 - 1) A y x :=
  deficit_symm h (reg13 h) x y

theorem mkI_nn (x y : Fin 34) : 0 ≤ mkI A x y := by unfold mkI; split_ifs <;> norm_num

theorem mkI_symm (x y : Fin 34) : mkI A x y = mkI A y x := by
  unfold mkI; rw [h.symm x y, Dsym h x y]

theorem mkI_one {x y : Fin 34} (hm : mkI A x y ≠ 0) : A x y = 1 ∧ deficit 3 (13 - 1) A x y = 1 := by
  unfold mkI at hm; split_ifs at hm with c; exact c; exact absurd rfl hm

/-- `D = 7I - 3A + 6J - A^2` entrywise. -/
theorem D_formula (x y : Fin 34) :
    deficit 3 (13 - 1) A x y = 7 * (if x = y then 1 else 0) - 3 * A x y + 6 - common A x y := by
  have := common_formula h (reg13 h) x y
  have e : (2 * (13 : ℤ) - (((34 : ℕ) : ℤ) - 1 - 13)) = 6 := by norm_num
  rw [e] at this
  by_cases c : x = y
  · subst c
    have d0 := deficit_diag h (r := 3) (b := 13 - 1) x
    simp only [ite_true, h.loopless, d0] at this ⊢; linarith
  · rw [ite_eq_right c] at this ⊢; rw [ite_eq_right c] at this; linarith

/-- `AD = DA`. -/
theorem comm_AD (x w : Fin 34) :
    ∑ k, A x k * deficit 3 (13 - 1) A k w = ∑ k, deficit 3 (13 - 1) A x k * A k w := by
  have hreg := reg13 h
  simp only [D_formula h]
  have l : ∑ k, A x k * (7 * (if k = w then 1 else 0) - 3 * A k w + 6 - common A k w) =
      7 * A x w - 3 * common A x w + 6 * 13 - ∑ k, A x k * common A k w := by
    have e1 : ∑ k, A x k * (if k = w then (1 : ℤ) else 0) = A x w := by simp
    have e2 : ∑ k, A x k * A k w = common A x w := rfl
    have e3 : ∑ k, A x k = 13 := hreg x
    rw [show ∑ k, A x k * (7 * (if k = w then 1 else 0) - 3 * A k w + 6 - common A k w) =
      7 * ∑ k, A x k * (if k = w then (1 : ℤ) else 0) - 3 * ∑ k, A x k * A k w + 6 * ∑ k, A x k -
        ∑ k, A x k * common A k w by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring]
    rw [e1, e2, e3]
  have r : ∑ k, (7 * (if x = k then 1 else 0) - 3 * A x k + 6 - common A x k) * A k w =
      7 * A x w - 3 * common A x w + 6 * 13 - ∑ k, common A x k * A k w := by
    have e1 : ∑ k, (if x = k then (1 : ℤ) else 0) * A k w = A x w := by simp
    have e2 : ∑ k, A x k * A k w = common A x w := rfl
    have e3 : ∑ k, A k w = 13 := by
      rw [← hreg w]; unfold deg; exact sum_congr rfl (fun k _ => h.symm k w)
    rw [show ∑ k, (7 * (if x = k then 1 else 0) - 3 * A x k + 6 - common A x k) * A k w =
      7 * ∑ k, (if x = k then (1 : ℤ) else 0) * A k w - 3 * ∑ k, A x k * A k w + 6 * ∑ k, A k w -
        ∑ k, common A x k * A k w by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring]
    rw [e1, e2, e3]
  rw [l, r]
  have : ∑ k, A x k * common A k w = ∑ k, common A x k * A k w := by
    unfold common
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro l _; apply sum_congr rfl; intro k _; ring
  rw [this]

/-- The four spokes of a marked edge are tight. -/
theorem spokes_tight {x y w : Fin 34} (hxy : A x y = 1) (dxy : deficit 3 (13 - 1) A x y = 1)
    (hw : w ∈ pages A x y) : deficit 3 (13 - 1) A x w = 0 ∧ deficit 3 (13 - 1) A y w = 0 := by
  have c2 : common A x y = 2 := by have := red_common h x y hxy; omega
  obtain ⟨z, hz, hzw⟩ := other_page h hw (by omega)
  have := ps13 h hxy hw hz (Ne.symm hzw)
  have := Dnn h x z; have := Dnn h y z; have := Dnn h w z; have := Dnn h x w; have := Dnn h y w
  omega

/-- A page of a marked edge has red deficit 1. -/
theorem page_r1 {x y w : Fin 34} (hxy : A x y = 1) (dxy : deficit 3 (13 - 1) A x y = 1)
    (hw : w ∈ pages A x y) : redDef 13 A w = 1 := by
  have hw' := (mem_pages h).mp hw
  obtain ⟨t1, t2⟩ := spokes_tight h hxy dxy hw
  -- (DA)_xw ≥ D_xy A_yw = 1
  have da : 1 ≤ ∑ k, deficit 3 (13 - 1) A x k * A k w := by
    have := single_le_sum (fun k (_ : k ∈ univ) => mul_nonneg (Dnn h x k) (A_nonneg h k w)) (mem_univ y)
    rw [dxy, hw'.2] at this; linarith
  rw [← comm_AD h] at da
  obtain ⟨k, hk⟩ : ∃ k, A x k = 1 ∧ 1 ≤ deficit 3 (13 - 1) A k w := by
    by_contra hno; push Not at hno
    have : ∑ k, A x k * deficit 3 (13 - 1) A k w ≤ 0 := by
      apply sum_nonpos; intro k _
      rcases h.binary x k with e | e
      · rw [e]; simp
      · rw [e]; have := hno k e; omega
    linarith
  -- the deficit at w towards k is blue
  have kw : A k w = 0 := by
    rcases h.binary k w with e | e
    · exact e
    · exfalso
      have cxw : common A x w = 3 := by have := red_common h x w hw'.1; omega
      have kp : k ∈ pages A x w := (mem_pages h).mpr ⟨hk.1, by rw [h.symm]; exact e⟩
      have yp : y ∈ pages A x w := (mem_pages h).mpr ⟨hxy, by rw [h.symm]; exact hw'.2⟩
      have kney : k ≠ y := by
        rintro rfl
        have := hk.2; omega
      have := ps13 h hw'.1 yp kp (Ne.symm kney)
      have := Dnn h x k; have := Dnn h w y; have := Dnn h y k
      rw [Dsym h k w] at hk
      omega
  have bs := blue_sum h w
  have : 1 ≤ ∑ v, (1 - A w v) * deficit 3 (13 - 1) A w v := by
    have := single_le_sum (fun v (_ : v ∈ univ) => (mul_nonneg
      (show (0 : ℤ) ≤ 1 - A w v by rcases h.binary w v with e | e <;> rw [e] <;> norm_num) (Dnn h w v) :
        0 ≤ (1 - A w v) * deficit 3 (13 - 1) A w v)) (mem_univ k)
    rw [h.symm w k, kw, Dsym h w k] at this; linarith [hk.2]
  have := r13 h w
  omega

/-- Two marked edges inside `N(w)` do not share a vertex. -/
theorem match_one (w x : Fin 34) : ∑ y, mkI A x y * A w x * A w y ≤ 1 := by
  by_contra hc; push Not at hc
  obtain ⟨y1, y2, hne, h1, h2⟩ : ∃ y1 y2, y1 ≠ y2 ∧ mkI A x y1 * A w x * A w y1 = 1 ∧
      mkI A x y2 * A w x * A w y2 = 1 := by
    have t01 : ∀ y, mkI A x y * A w x * A w y = 0 ∨ mkI A x y * A w x * A w y = 1 := by
      intro y; unfold mkI
      rcases h.binary w x with e1 | e1 <;> rcases h.binary w y with e2 | e2 <;> split_ifs <;> simp [e1, e2]
    obtain ⟨y1, hy1⟩ : ∃ y, mkI A x y * A w x * A w y = 1 := by
      by_contra hno; push Not at hno
      have : ∑ y, mkI A x y * A w x * A w y = 0 :=
        sum_eq_zero (fun y _ => by rcases t01 y with e | e; exact e; exact absurd e (hno y))
      omega
    obtain ⟨y2, hy2, hne⟩ : ∃ y, mkI A x y * A w x * A w y = 1 ∧ y ≠ y1 := by
      by_contra hno; push Not at hno
      have : ∑ y, mkI A x y * A w x * A w y = 1 := by
        rw [sum_eq_single y1]; exact hy1
        intro y _ hy; rcases t01 y with e | e; exact e; exact absurd (hno y e) hy
        intro hy; exact absurd (mem_univ y1) hy
      omega
    exact ⟨y1, y2, Ne.symm hne, hy1, hy2⟩
  have ex : ∀ y, mkI A x y * A w x * A w y = 1 → (A x y = 1 ∧ deficit 3 (13 - 1) A x y = 1) ∧ A w x = 1 ∧
      A w y = 1 := by
    intro y hy
    have m1 : mkI A x y ≠ 0 := by intro e; rw [e] at hy; simp at hy
    have a1 : A w x ≠ 0 := by intro e; rw [e] at hy; simp at hy
    have a2 : A w y ≠ 0 := by intro e; rw [e] at hy; simp at hy
    refine ⟨mkI_one h m1, ?_, ?_⟩
    · rcases h.binary w x with e | e; exact absurd e a1; exact e
    · rcases h.binary w y with e | e; exact absurd e a2; exact e
  obtain ⟨⟨hx1, d1⟩, wx, wy1⟩ := ex y1 h1
  obtain ⟨⟨hx2, d2⟩, -, wy2⟩ := ex y2 h2
  have wp1 : w ∈ pages A x y1 := (mem_pages h).mpr ⟨by rw [h.symm]; exact wx, by rw [h.symm]; exact wy1⟩
  have t := (spokes_tight h hx1 d1 wp1).1
  have cxw : common A x w = 3 := by
    have := red_common h x w (by rw [h.symm]; exact wx); omega
  have yp1 : y1 ∈ pages A x w := (mem_pages h).mpr ⟨hx1, wy1⟩
  have yp2 : y2 ∈ pages A x w := (mem_pages h).mpr ⟨hx2, wy2⟩
  have := ps13 h (by rw [h.symm]; exact wx) yp1 yp2 hne
  have := Dnn h w y1; have := Dnn h w y2; have := Dnn h y1 y2
  omega

/-- A zero-page endpoint has no marked edge. -/
theorem zp_no_mk {x : Fin 34} (hz : isZPv A x) (y : Fin 34) : mkI A x y = 0 := by
  obtain ⟨b, hb, cb⟩ := hz
  by_contra hm
  obtain ⟨hy, dy⟩ := mkI_one h hm
  have db : deficit 3 (13 - 1) A x b = 3 := by have := red_common h x b hb; omega
  have yb : y ≠ b := by rintro rfl; omega
  have r3 := r13 h x
  have two : A x y * deficit 3 (13 - 1) A x y + A x b * deficit 3 (13 - 1) A x b ≤ redDef 13 A x := by
    unfold redDef
    rw [← sum_pair (f := fun v => A x v * deficit 3 (13 - 1) A x v) yb]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun v _ _ => mul_nonneg (A_nonneg h x v) (Dnn h x v))
  rw [hy, dy, hb, db] at two
  omega

/-- `w`'s marked neighbour supports no marked edge inside `N(w)`. -/
theorem excl_m {w m : Fin 34} (hm : A w m = 1) (dm : deficit 3 (13 - 1) A w m = 1) :
    ∑ y, mkI A m y * A w m * A w y = 0 := by
  apply sum_eq_zero; intro y _
  by_contra hne
  have m1 : mkI A m y ≠ 0 := by intro e; rw [e] at hne; simp at hne
  have a2 : A w y ≠ 0 := by intro e; rw [e] at hne; simp at hne
  have wy : A w y = 1 := by rcases h.binary w y with e | e; exact absurd e a2; exact e
  obtain ⟨hmy, dmy⟩ := mkI_one h m1
  have wp : w ∈ pages A m y := (mem_pages h).mpr ⟨by rw [h.symm]; exact hm, by rw [h.symm]; exact wy⟩
  have := (spokes_tight h hmy dmy wp).1
  rw [Dsym h] at this; omega

/-- A page of `w`'s marked edge supports no marked edge inside `N(w)`. -/
theorem excl_p {w m p : Fin 34} (hm : A w m = 1) (dm : deficit 3 (13 - 1) A w m = 1) (hp : p ∈ pages A w m) :
    ∑ y, mkI A p y * A w p * A w y = 0 := by
  apply sum_eq_zero; intro y _
  by_contra hne
  have m1 : mkI A p y ≠ 0 := by intro e; rw [e] at hne; simp at hne
  have a2 : A w y ≠ 0 := by intro e; rw [e] at hne; simp at hne
  have wy : A w y = 1 := by rcases h.binary w y with e | e; exact absurd e a2; exact e
  obtain ⟨hpy, dpy⟩ := mkI_one h m1
  have hp' := (mem_pages h).mp hp
  have wp : w ∈ pages A p y := (mem_pages h).mpr ⟨by rw [h.symm]; exact hp'.1, by rw [h.symm]; exact wy⟩
  obtain ⟨t1, t2⟩ := spokes_tight h hpy dpy wp
  have cwp : common A w p = 3 := by have := red_common h w p hp'.1; rw [Dsym h] at t1; omega
  have mp : m ∈ pages A w p := (mem_pages h).mpr ⟨hm, by rw [h.symm]; exact hp'.2⟩
  have yp : y ∈ pages A w p := (mem_pages h).mpr ⟨wy, hpy⟩
  have ymne : m ≠ y := by rintro rfl; rw [Dsym h] at t2; omega
  have := ps13 h hp'.1 mp yp ymne
  have := Dnn h w y; have := Dnn h p m; have := Dnn h m y
  omega

/-- A vertex with red deficit 1 has a marked neighbour. -/
theorem marked_nbr {w : Fin 34} (hr : redDef 13 A w = 1) : ∃ m, A w m = 1 ∧ deficit 3 (13 - 1) A w m = 1 := by
  by_contra hno; push Not at hno
  have : ∀ x, A w x * deficit 3 (13 - 1) A w x = 0 ∨ 3 ≤ A w x * deficit 3 (13 - 1) A w x := by
    intro x
    rcases h.binary w x with e | e
    · left; rw [e]; ring
    · rw [e, one_mul]
      rcases red_D h e with d | d | d
      · left; exact d
      · exact absurd d (hno x e)
      · right; omega
  have nn : ∀ x, 0 ≤ A w x * deficit 3 (13 - 1) A w x := fun x => mul_nonneg (A_nonneg h w x) (Dnn h w x)
  rcases (show (∀ x, A w x * deficit 3 (13 - 1) A w x = 0) ∨ ∃ x, 3 ≤ A w x * deficit 3 (13 - 1) A w x by
    by_contra hc; push Not at hc
    obtain ⟨⟨x, hx⟩, hy⟩ := hc
    rcases this x with e | e; exact hx e; exact absurd e (by have := hy x; omega)) with z | ⟨x, hx⟩
  · have : redDef 13 A w = 0 := sum_eq_zero (fun x _ => z x)
    omega
  · have := single_le_sum (fun y (_ : y ∈ univ) => nn y) (mem_univ x)
    unfold redDef at hr
    omega

/-- **Page capacity.** A vertex with red deficit 1 supports at most `10 - z_w` ordered marked pairs inside `N(w)`. -/
theorem cap_full {w : Fin 34} (hr : redDef 13 A w = 1) :
    pcS A univ w + ((univ.filter (fun x => A w x = 1 ∧ isZPv A x)).card : ℤ) ≤ 10 := by
  obtain ⟨m, hm, dm⟩ := marked_nbr h hr
  have cm : common A w m = 2 := by have := red_common h w m hm; omega
  obtain ⟨p1, hp1⟩ := some_page h (by omega : 1 ≤ common A w m)
  obtain ⟨p2, hp2, hne⟩ := other_page h hp1 (by omega)
  have hp1' := (mem_pages h).mp hp1
  have hp2' := (mem_pages h).mp hp2
  have m1 : m ≠ p1 := by rintro rfl; rw [h.loopless] at hp1'; norm_num at hp1'
  have m2 : m ≠ p2 := by rintro rfl; rw [h.loopless] at hp2'; norm_num at hp2'
  -- none of m, p1, p2 is a zero-page endpoint
  have nzp : ∀ x, x = m ∨ x = p1 ∨ x = p2 → ¬ isZPv A x := by
    intro x hx hz
    have := zp_no_mk h hz
    rcases hx with rfl | rfl | rfl
    · -- r_m ≥ 1 (D_mw = 1) and a zero-page edge gives 3 more
      obtain ⟨b, hb, cb⟩ := hz
      have db : deficit 3 (13 - 1) A x b = 3 := by have := red_common h x b hb; omega
      have bw : b ≠ w := by rintro rfl; rw [Dsym h] at db; omega
      have two : A x w * deficit 3 (13 - 1) A x w + A x b * deficit 3 (13 - 1) A x b ≤ redDef 13 A x := by
        unfold redDef
        rw [← sum_pair (f := fun v => A x v * deficit 3 (13 - 1) A x v) (Ne.symm bw)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun v _ _ => mul_nonneg (A_nonneg h x v) (Dnn h x v))
      rw [h.symm x w, hm, Dsym h x w, dm, hb, db] at two
      have := r13 h x; omega
    · have := page_r1 h hm dm hp1
      obtain ⟨b, hb, cb⟩ := hz
      have := zp_le h x
      have : zp A x b = 1 := by unfold zp; rw [ite_eq_left ⟨hb, cb⟩]
      have nn : ∀ y, 0 ≤ zp A x y := fun y => by unfold zp; split_ifs <;> norm_num
      have := single_le_sum (fun y (_ : y ∈ univ) => nn y) (mem_univ b)
      omega
    · have := page_r1 h hm dm hp2
      obtain ⟨b, hb, cb⟩ := hz
      have := zp_le h x
      have : zp A x b = 1 := by unfold zp; rw [ite_eq_left ⟨hb, cb⟩]
      have nn : ∀ y, 0 ≤ zp A x y := fun y => by unfold zp; split_ifs <;> norm_num
      have := single_le_sum (fun y (_ : y ∈ univ) => nn y) (mem_univ b)
      omega
  -- pointwise bound
  set f : Fin 34 → ℤ := fun x => ∑ y, mkI A x y * A w x * A w y
  set g : Fin 34 → ℤ := fun x => if A w x = 1 ∧ isZPv A x then 1 else 0
  set e : Fin 34 → ℤ := fun x => if x = m ∨ x = p1 ∨ x = p2 then 1 else 0
  have pt : ∀ x, f x + g x + e x ≤ A w x := by
    intro x
    have f1 := match_one h w x
    have f0 : 0 ≤ f x := sum_nonneg (fun y _ => mul_nonneg (mul_nonneg (mkI_nn h x y) (A_nonneg h w x))
      (A_nonneg h w y))
    simp only [f, g, e] at f1 f0 ⊢
    by_cases ex : x = m ∨ x = p1 ∨ x = p2
    · have fx : ∑ y, mkI A x y * A w x * A w y = 0 := by
        rcases ex with rfl | rfl | rfl
        · exact excl_m h hm dm
        · exact excl_p h hm dm hp1
        · exact excl_p h hm dm hp2
      have wx : A w x = 1 := by rcases ex with rfl | rfl | rfl; exact hm; exact hp1'.1; exact hp2'.1
      rw [fx, ite_eq_right (fun c => nzp x ex c.2), ite_eq_left ex, wx]; norm_num
    · rw [ite_eq_right ex]
      by_cases zx : isZPv A x
      · have : ∑ y, mkI A x y * A w x * A w y = 0 := sum_eq_zero (fun y _ => by rw [zp_no_mk h zx y]; ring)
        rw [this]
        split_ifs with c
        · rw [c.1]; norm_num
        · have := A_nonneg h w x; linarith
      · rw [ite_eq_right (fun c => zx c.2)]
        rcases h.binary w x with wx | wx
        · have : ∑ y, mkI A x y * A w x * A w y = 0 := sum_eq_zero (fun y _ => by rw [wx]; ring)
          rw [this, wx]; norm_num
        · linarith [wx]
  have s := sum_le_sum (fun x (_ : x ∈ univ) => pt x)
  simp only [sum_add_distrib] at s
  have se : ∑ x, e x = 3 := by
    simp only [e]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : univ.filter (fun x => x = m ∨ x = p1 ∨ x = p2) = {m, p1, p2} := by
      ext x; simp
    rw [this, card_insert_of_notMem (by simp [m1, m2]), card_pair hne.symm]; norm_num
  have sg : ∑ x, g x = ((univ.filter (fun x => A w x = 1 ∧ isZPv A x)).card : ℤ) := by
    simp only [g]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have sA : ∑ x, A w x = 13 := reg13 h w
  have pf : pcS A univ w = ∑ x, f x := rfl
  linarith

/-- Only vertices with red deficit 1 support marked pairs. -/
theorem pc_zero {w : Fin 34} (hr : redDef 13 A w ≠ 1) : pcS A univ w = 0 := by
  apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
  by_contra hne
  have m1 : mkI A x y ≠ 0 := by intro e; rw [e] at hne; simp at hne
  have a1 : A w x ≠ 0 := by intro e; rw [e] at hne; simp at hne
  have a2 : A w y ≠ 0 := by intro e; rw [e] at hne; simp at hne
  obtain ⟨hxy, dxy⟩ := mkI_one h m1
  have wx : A w x = 1 := by rcases h.binary w x with e | e; exact absurd e a1; exact e
  have wy : A w y = 1 := by rcases h.binary w y with e | e; exact absurd e a2; exact e
  have wp : w ∈ pages A x y := (mem_pages h).mpr ⟨by rw [h.symm]; exact wx, by rw [h.symm]; exact wy⟩
  exact hr (page_r1 h hxy dxy wp)

/-- The number of ordered marked pairs is `102 - 2P - 3 J2`. -/
theorem M2_eq : ∑ x, ∑ y, mkI A x y = 102 - 2 * (Pc A : ℤ) - 3 * (J2 A : ℤ) := by
  have pt : ∀ x y, A x y * deficit 3 (13 - 1) A x y = mkI A x y + 3 * zp A x y := by
    intro x y
    unfold mkI zp
    rcases h.binary x y with e | e
    · simp [e]
    · have rc := red_common h x y e
      rcases red_D h e with d | d | d
      · rw [ite_eq_right (fun c : A x y = 1 ∧ deficit 3 (13 - 1) A x y = 1 => by omega),
          ite_eq_right (fun c : A x y = 1 ∧ common A x y = 0 => by omega), d, e]; ring
      · rw [ite_eq_left ⟨e, d⟩, ite_eq_right (fun c : A x y = 1 ∧ common A x y = 0 => by omega), d, e]; ring
      · rw [ite_eq_right (fun c : A x y = 1 ∧ deficit 3 (13 - 1) A x y = 1 => by omega),
          ite_eq_left ⟨e, by omega⟩, d, e]; ring
  have row : ∀ x, ∑ y, mkI A x y = redDef 13 A x - 3 * (if isZPv A x then 1 else 0) := by
    intro x
    unfold redDef
    rw [sum_congr rfl (fun y _ => pt x y), sum_add_distrib, ← mul_sum, zp_row h x]
    unfold isZPv; ring
  rw [sum_congr rfl (fun x _ => row x), sum_sub_distrib, sumR h, ← mul_sum, ← sum_filter, sum_const]
  simp [J2, isZPv]

/-- **The marked-edge count**: `2 (102 - 2P - 3 J2) ≤ 10 P`. -/
theorem eight : 2 * (102 - 2 * (Pc A : ℤ) - 3 * (J2 A : ℤ)) ≤ 10 * (Pc A : ℤ) := by
  rw [← M2_eq h]
  have e : 2 * ∑ x, ∑ y, mkI A x y = ∑ w, pcS A univ w := by
    have t2 : ∀ x y, 2 * mkI A x y = ∑ w, mkI A x y * A w x * A w y := by
      intro x y
      have : 2 * mkI A x y = mkI A x y * common A x y := by
        unfold mkI
        split_ifs with c
        · have := red_common h x y c.1; rw [c.2] at this; rw [this]; ring
        · ring
      rw [this]; unfold common; rw [mul_sum]; apply sum_congr rfl; intro w _; rw [h.symm x w]; ring
    rw [mul_sum]
    simp only [mul_sum, t2]
    unfold pcS
    rw [sum_congr rfl (fun x _ => sum_comm), sum_comm]
  rw [e]
  have b : ∀ w, pcS A univ w ≤ 10 * (if redDef 13 A w = 1 then 1 else 0) := by
    intro w
    split_ifs with c
    · have := cap_full h c
      have : (0 : ℤ) ≤ ((univ.filter (fun x => A w x = 1 ∧ isZPv A x)).card : ℤ) := by positivity
      linarith
    · rw [pc_zero h c]; norm_num
  have := sum_le_sum (fun w (_ : w ∈ univ) => b w)
  rw [← mul_sum, ← sum_filter, sum_const] at this
  simp only [nsmul_eq_mul, mul_one] at this
  exact this

end

end LeapsInBounds.Proofs.BookRamseyRow4.C13
