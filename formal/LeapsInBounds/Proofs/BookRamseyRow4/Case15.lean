module

public import LeapsInBounds.Proofs.BookRamseyRow4.Local20

@[expose] public section

/-!
# `(4, 20)@47`, `k = 17`: the 15-vertex component

The words `IFL` and `FBL` leave a set `C` of 15 local vertices: a vertex `v₀` with two neighbours in `C`, and 14 good
vertices, closed under local adjacency. Label the depth-three tree at `v₀` breadth-first, `0` for `v₀` and the
parent of `i` equal to `⌊(i - 1)/2⌋`. The leaves `7..14` carry an 8-cycle of cross edges, in the canonical order
`7, 11, 9, 14, 8, 12, 10, 13` up to symmetry. At the good edge `7–11` take an exterior page `w`; along the path
`1, 4, 10, 12, 8, 14, 6, 2` of the double tree of `7–11` the memberships in `M_w` alternate, and the sibling pairs
`(1, 8)` and `(2, 12)` cannot both meet `M_w` (`core15`).

-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

section K17

variable {A : Fin 47 → Fin 47 → ℤ} (h : Avoiding 3 (20 - 1) A) (u : Fin 47)
  (hmax : ∀ v, deg A v ≤ deg A u) (hk : deg A u = 17)
include h hmax hk

/-! ## Walks from `v₀` -/

omit hmax hk in
theorem w2_nonneg (L v x : Fin 47) : 0 ≤ w2t A u L v x := by
  rcases w2t_cases h u L v x with e | ⟨e, -⟩ <;> simp [e]

omit hmax hk in
theorem w3_nonneg (L v x y : Fin 47) : 0 ≤ w3t A u L v x y := by
  rcases w3t_cases h u L v x y with e | ⟨e, -⟩ <;> simp [e]

omit hmax hk in
theorem w2_le (L v x : Fin 47) : w2t A u L v x ≤ ∑ x, w2t A u L v x :=
  Finset.single_le_sum (fun y _ => w2_nonneg h u L v y) (Finset.mem_univ x)

omit hmax hk in
theorem w2_le2 (L v : Fin 47) {x x' : Fin 47} (hne : x ≠ x') :
    w2t A u L v x + w2t A u L v x' ≤ ∑ x, w2t A u L v x := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (s := {x, x'}) (Finset.subset_univ _)
    (fun y _ _ => w2_nonneg h u L v y)
  rwa [Finset.sum_pair hne] at this

omit hmax hk in
theorem w3_le (L v x y : Fin 47) : w3t A u L v x y ≤ ∑ x, ∑ y, w3t A u L v x y :=
  le_trans (Finset.single_le_sum (fun y _ => w3_nonneg h u L v x y) (Finset.mem_univ y))
    (Finset.single_le_sum (f := fun x => ∑ y, w3t A u L v x y)
      (fun x _ => Finset.sum_nonneg fun y _ => w3_nonneg h u L v x y) (Finset.mem_univ x))

omit hmax hk in
theorem w3_le2 (L v : Fin 47) {x y x' y' : Fin 47} (hne : x ≠ x' ∨ y ≠ y') :
    w3t A u L v x y + w3t A u L v x' y' ≤ ∑ x, ∑ y, w3t A u L v x y := by
  have inner : ∀ a b, w3t A u L v a b ≤ ∑ y, w3t A u L v a y := fun a b =>
    Finset.single_le_sum (fun y _ => w3_nonneg h u L v a y) (Finset.mem_univ b)
  have outer : ∀ {a a' : Fin 47}, a ≠ a' →
      (∑ y, w3t A u L v a y) + (∑ y, w3t A u L v a' y) ≤ ∑ x, ∑ y, w3t A u L v x y := by
    intro a a' hne
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := {a, a'}) (f := fun x => ∑ y, w3t A u L v x y)
      (Finset.subset_univ _) (fun x _ _ => Finset.sum_nonneg fun y _ => w3_nonneg h u L v x y)
    rwa [Finset.sum_pair hne] at this
  by_cases hx : x = x'
  · subst hx
    have hy : y ≠ y' := by rcases hne with e | e; exact absurd rfl e; exact e
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := {y, y'}) (f := fun y => w3t A u L v x y)
      (Finset.subset_univ _) (fun y _ _ => w3_nonneg h u L v x y)
    rw [Finset.sum_pair hy] at this
    exact le_trans this (Finset.single_le_sum (f := fun x => ∑ y, w3t A u L v x y)
      (fun x _ => Finset.sum_nonneg fun y _ => w3_nonneg h u L v x y) (Finset.mem_univ x))
  · linarith [inner x y, inner x' y', outer hx]

omit hmax hk in
theorem walk_nonneg (L v : Fin 47) : 0 ≤ (if v = L then (1 : ℤ) else 0) ∧ 0 ≤ A u v * A L v ∧
    0 ≤ ∑ x, w2t A u L v x ∧ 0 ≤ ∑ x, ∑ y, w3t A u L v x y := by
  refine ⟨by split_ifs <;> norm_num, ?_, Finset.sum_nonneg fun x _ => w2_nonneg h u L v x,
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => w3_nonneg h u L v x y⟩
  rcases h.binary u v with a | a <;> rcases h.binary L v with b | b <;> rw [a, b] <;> norm_num

omit h hmax hk in
theorem w2_one {L v x : Fin 47} (hux : A u x = 1) (hLx : A L x = 1) (hxv : A x v = 1) (huv : A u v = 1)
    (hvL : v ≠ L) : w2t A u L v x = 1 := by
  unfold w2t; rw [hux, hLx, hxv, huv, ite_eq_right hvL]; norm_num

omit h hmax hk in
theorem w3_one {L v x y : Fin 47} (hux : A u x = 1) (hLx : A L x = 1) (huy : A u y = 1) (hxy : A x y = 1)
    (hyL : y ≠ L) (hyv : A y v = 1) (huv : A u v = 1) (hvx : v ≠ x) : w3t A u L v x y = 1 := by
  unfold w3t; rw [hux, hLx, huy, hxy, ite_eq_right hyL, hyv, huv, ite_eq_right hvx]; norm_num

/-- **The depth-three tree at `v₀` has 15 distinct vertices** (no 6-cycle through `v₀`, `walk_le_one`). -/
theorem inj15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Fin 47)
    (l0 : A u x0 = 1) (l1 : A u x1 = 1) (l2 : A u x2 = 1) (l3 : A u x3 = 1) (l4 : A u x4 = 1) (l5 : A u x5 = 1) (l6 : A u x6 = 1) (l7 : A u x7 = 1) (l8 : A u x8 = 1) (l9 : A u x9 = 1) (l10 : A u x10 = 1) (l11 : A u x11 = 1) (l12 : A u x12 = 1) (l13 : A u x13 = 1) (l14 : A u x14 = 1)
    (e1 : A x0 x1 = 1) (e2 : A x0 x2 = 1) (e3 : A x1 x3 = 1) (e4 : A x1 x4 = 1) (e5 : A x2 x5 = 1) (e6 : A x2 x6 = 1) (e7 : A x3 x7 = 1) (e8 : A x3 x8 = 1) (e9 : A x4 x9 = 1) (e10 : A x4 x10 = 1) (e11 : A x5 x11 = 1) (e12 : A x5 x12 = 1) (e13 : A x6 x13 = 1) (e14 : A x6 x14 = 1)
    (s1_2 : x1 ≠ x2) (s3_4 : x3 ≠ x4) (s5_6 : x5 ≠ x6) (s7_8 : x7 ≠ x8) (s9_10 : x9 ≠ x10) (s11_12 : x11 ≠ x12) (s13_14 : x13 ≠ x14)
    (g3 : x3 ≠ x0) (g4 : x4 ≠ x0) (g5 : x5 ≠ x0) (g6 : x6 ≠ x0) (g7 : x7 ≠ x1) (g8 : x8 ≠ x1) (g9 : x9 ≠ x1) (g10 : x10 ≠ x1) (g11 : x11 ≠ x2) (g12 : x12 ≠ x2) (g13 : x13 ≠ x2) (g14 : x14 ≠ x2)
    (hdL : deg A x0 < 17) :
    ∀ i j : Fin 15, i ≠ j → ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] i ≠ ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] j := by
  have o1 : A u x1 * A x0 x1 = 1 := by rw [l1, e1]; norm_num
  have o2 : A u x2 * A x0 x2 = 1 := by rw [l2, e2]; norm_num
  have o3 : w2t A u x0 x3 x1 = 1 := w2_one u l1 e1 e3 l3 g3
  have o4 : w2t A u x0 x4 x1 = 1 := w2_one u l1 e1 e4 l4 g4
  have o5 : w2t A u x0 x5 x2 = 1 := w2_one u l2 e2 e5 l5 g5
  have o6 : w2t A u x0 x6 x2 = 1 := w2_one u l2 e2 e6 l6 g6
  have o7 : w3t A u x0 x7 x1 x3 = 1 := w3_one u l1 e1 l3 e3 g3 e7 l7 g7
  have o8 : w3t A u x0 x8 x1 x3 = 1 := w3_one u l1 e1 l3 e3 g3 e8 l8 g8
  have o9 : w3t A u x0 x9 x1 x4 = 1 := w3_one u l1 e1 l4 e4 g4 e9 l9 g9
  have o10 : w3t A u x0 x10 x1 x4 = 1 := w3_one u l1 e1 l4 e4 g4 e10 l10 g10
  have o11 : w3t A u x0 x11 x2 x5 = 1 := w3_one u l2 e2 l5 e5 g5 e11 l11 g11
  have o12 : w3t A u x0 x12 x2 x5 = 1 := w3_one u l2 e2 l5 e5 g5 e12 l12 g12
  have o13 : w3t A u x0 x13 x2 x6 = 1 := w3_one u l2 e2 l6 e6 g6 e13 l13 g13
  have o14 : w3t A u x0 x14 x2 x6 = 1 := w3_one u l2 e2 l6 e6 g6 e14 l14 g14
  have d0_1 : x0 ≠ x1 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x1
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x1
    rw [ite_eq_left e.symm] at W
    linarith [o1]
  have d0_2 : x0 ≠ x2 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x2
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x2
    rw [ite_eq_left e.symm] at W
    linarith [o2]
  have d0_3 : x0 ≠ x3 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x3
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x3
    rw [ite_eq_left e.symm] at W
    linarith [o3, w2_le h u x0 x3 x1]
  have d0_4 : x0 ≠ x4 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x4
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x4
    rw [ite_eq_left e.symm] at W
    linarith [o4, w2_le h u x0 x4 x1]
  have d0_5 : x0 ≠ x5 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x5
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x5
    rw [ite_eq_left e.symm] at W
    linarith [o5, w2_le h u x0 x5 x2]
  have d0_6 : x0 ≠ x6 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x6
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x6
    rw [ite_eq_left e.symm] at W
    linarith [o6, w2_le h u x0 x6 x2]
  have d0_7 : x0 ≠ x7 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x7
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x7
    rw [ite_eq_left e.symm] at W
    linarith [o7, w3_le h u x0 x7 x1 x3]
  have d0_8 : x0 ≠ x8 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x8
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x8
    rw [ite_eq_left e.symm] at W
    linarith [o8, w3_le h u x0 x8 x1 x3]
  have d0_9 : x0 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    rw [ite_eq_left e.symm] at W
    linarith [o9, w3_le h u x0 x9 x1 x4]
  have d0_10 : x0 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    rw [ite_eq_left e.symm] at W
    linarith [o10, w3_le h u x0 x10 x1 x4]
  have d0_11 : x0 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    rw [ite_eq_left e.symm] at W
    linarith [o11, w3_le h u x0 x11 x2 x5]
  have d0_12 : x0 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    rw [ite_eq_left e.symm] at W
    linarith [o12, w3_le h u x0 x12 x2 x5]
  have d0_13 : x0 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    rw [ite_eq_left e.symm] at W
    linarith [o13, w3_le h u x0 x13 x2 x6]
  have d0_14 : x0 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    rw [ite_eq_left e.symm] at W
    linarith [o14, w3_le h u x0 x14 x2 x6]
  have d1_2 : x1 ≠ x2 := by
    exact s1_2
  have d1_3 : x1 ≠ x3 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x3
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x3
    have a := o1
    rw [e] at a
    linarith [o3, w2_le h u x0 x3 x1, a]
  have d1_4 : x1 ≠ x4 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x4
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x4
    have a := o1
    rw [e] at a
    linarith [o4, w2_le h u x0 x4 x1, a]
  have d1_5 : x1 ≠ x5 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x5
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x5
    have a := o1
    rw [e] at a
    linarith [o5, w2_le h u x0 x5 x2, a]
  have d1_6 : x1 ≠ x6 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x6
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x6
    have a := o1
    rw [e] at a
    linarith [o6, w2_le h u x0 x6 x2, a]
  have d1_7 : x1 ≠ x7 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x7
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x7
    have a := o1
    rw [e] at a
    linarith [o7, w3_le h u x0 x7 x1 x3, a]
  have d1_8 : x1 ≠ x8 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x8
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x8
    have a := o1
    rw [e] at a
    linarith [o8, w3_le h u x0 x8 x1 x3, a]
  have d1_9 : x1 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    have a := o1
    rw [e] at a
    linarith [o9, w3_le h u x0 x9 x1 x4, a]
  have d1_10 : x1 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    have a := o1
    rw [e] at a
    linarith [o10, w3_le h u x0 x10 x1 x4, a]
  have d1_11 : x1 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o1
    rw [e] at a
    linarith [o11, w3_le h u x0 x11 x2 x5, a]
  have d1_12 : x1 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o1
    rw [e] at a
    linarith [o12, w3_le h u x0 x12 x2 x5, a]
  have d1_13 : x1 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o1
    rw [e] at a
    linarith [o13, w3_le h u x0 x13 x2 x6, a]
  have d1_14 : x1 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o1
    rw [e] at a
    linarith [o14, w3_le h u x0 x14 x2 x6, a]
  have d2_3 : x2 ≠ x3 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x3
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x3
    have a := o2
    rw [e] at a
    linarith [o3, w2_le h u x0 x3 x1, a]
  have d2_4 : x2 ≠ x4 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x4
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x4
    have a := o2
    rw [e] at a
    linarith [o4, w2_le h u x0 x4 x1, a]
  have d2_5 : x2 ≠ x5 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x5
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x5
    have a := o2
    rw [e] at a
    linarith [o5, w2_le h u x0 x5 x2, a]
  have d2_6 : x2 ≠ x6 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x6
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x6
    have a := o2
    rw [e] at a
    linarith [o6, w2_le h u x0 x6 x2, a]
  have d2_7 : x2 ≠ x7 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x7
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x7
    have a := o2
    rw [e] at a
    linarith [o7, w3_le h u x0 x7 x1 x3, a]
  have d2_8 : x2 ≠ x8 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x8
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x8
    have a := o2
    rw [e] at a
    linarith [o8, w3_le h u x0 x8 x1 x3, a]
  have d2_9 : x2 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    have a := o2
    rw [e] at a
    linarith [o9, w3_le h u x0 x9 x1 x4, a]
  have d2_10 : x2 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    have a := o2
    rw [e] at a
    linarith [o10, w3_le h u x0 x10 x1 x4, a]
  have d2_11 : x2 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o2
    rw [e] at a
    linarith [o11, w3_le h u x0 x11 x2 x5, a]
  have d2_12 : x2 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o2
    rw [e] at a
    linarith [o12, w3_le h u x0 x12 x2 x5, a]
  have d2_13 : x2 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o2
    rw [e] at a
    linarith [o13, w3_le h u x0 x13 x2 x6, a]
  have d2_14 : x2 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o2
    rw [e] at a
    linarith [o14, w3_le h u x0 x14 x2 x6, a]
  have d3_4 : x3 ≠ x4 := by
    exact s3_4
  have d3_5 : x3 ≠ x5 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x5
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x5
    have a := o3
    rw [e] at a
    linarith [o5, a, w2_le2 h u x0 x5 s1_2]
  have d3_6 : x3 ≠ x6 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x6
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x6
    have a := o3
    rw [e] at a
    linarith [o6, a, w2_le2 h u x0 x6 s1_2]
  have d3_7 : x3 ≠ x7 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x7
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x7
    have a := o3
    rw [e] at a
    linarith [o7, w3_le h u x0 x7 x1 x3, a, w2_le h u x0 x7 x1]
  have d3_8 : x3 ≠ x8 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x8
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x8
    have a := o3
    rw [e] at a
    linarith [o8, w3_le h u x0 x8 x1 x3, a, w2_le h u x0 x8 x1]
  have d3_9 : x3 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    have a := o3
    rw [e] at a
    linarith [o9, w3_le h u x0 x9 x1 x4, a, w2_le h u x0 x9 x1]
  have d3_10 : x3 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    have a := o3
    rw [e] at a
    linarith [o10, w3_le h u x0 x10 x1 x4, a, w2_le h u x0 x10 x1]
  have d3_11 : x3 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o3
    rw [e] at a
    linarith [o11, w3_le h u x0 x11 x2 x5, a, w2_le h u x0 x11 x1]
  have d3_12 : x3 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o3
    rw [e] at a
    linarith [o12, w3_le h u x0 x12 x2 x5, a, w2_le h u x0 x12 x1]
  have d3_13 : x3 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o3
    rw [e] at a
    linarith [o13, w3_le h u x0 x13 x2 x6, a, w2_le h u x0 x13 x1]
  have d3_14 : x3 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o3
    rw [e] at a
    linarith [o14, w3_le h u x0 x14 x2 x6, a, w2_le h u x0 x14 x1]
  have d4_5 : x4 ≠ x5 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x5
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x5
    have a := o4
    rw [e] at a
    linarith [o5, a, w2_le2 h u x0 x5 s1_2]
  have d4_6 : x4 ≠ x6 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x6
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x6
    have a := o4
    rw [e] at a
    linarith [o6, a, w2_le2 h u x0 x6 s1_2]
  have d4_7 : x4 ≠ x7 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x7
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x7
    have a := o4
    rw [e] at a
    linarith [o7, w3_le h u x0 x7 x1 x3, a, w2_le h u x0 x7 x1]
  have d4_8 : x4 ≠ x8 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x8
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x8
    have a := o4
    rw [e] at a
    linarith [o8, w3_le h u x0 x8 x1 x3, a, w2_le h u x0 x8 x1]
  have d4_9 : x4 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    have a := o4
    rw [e] at a
    linarith [o9, w3_le h u x0 x9 x1 x4, a, w2_le h u x0 x9 x1]
  have d4_10 : x4 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    have a := o4
    rw [e] at a
    linarith [o10, w3_le h u x0 x10 x1 x4, a, w2_le h u x0 x10 x1]
  have d4_11 : x4 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o4
    rw [e] at a
    linarith [o11, w3_le h u x0 x11 x2 x5, a, w2_le h u x0 x11 x1]
  have d4_12 : x4 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o4
    rw [e] at a
    linarith [o12, w3_le h u x0 x12 x2 x5, a, w2_le h u x0 x12 x1]
  have d4_13 : x4 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o4
    rw [e] at a
    linarith [o13, w3_le h u x0 x13 x2 x6, a, w2_le h u x0 x13 x1]
  have d4_14 : x4 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o4
    rw [e] at a
    linarith [o14, w3_le h u x0 x14 x2 x6, a, w2_le h u x0 x14 x1]
  have d5_6 : x5 ≠ x6 := by
    exact s5_6
  have d5_7 : x5 ≠ x7 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x7
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x7
    have a := o5
    rw [e] at a
    linarith [o7, w3_le h u x0 x7 x1 x3, a, w2_le h u x0 x7 x2]
  have d5_8 : x5 ≠ x8 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x8
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x8
    have a := o5
    rw [e] at a
    linarith [o8, w3_le h u x0 x8 x1 x3, a, w2_le h u x0 x8 x2]
  have d5_9 : x5 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    have a := o5
    rw [e] at a
    linarith [o9, w3_le h u x0 x9 x1 x4, a, w2_le h u x0 x9 x2]
  have d5_10 : x5 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    have a := o5
    rw [e] at a
    linarith [o10, w3_le h u x0 x10 x1 x4, a, w2_le h u x0 x10 x2]
  have d5_11 : x5 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o5
    rw [e] at a
    linarith [o11, w3_le h u x0 x11 x2 x5, a, w2_le h u x0 x11 x2]
  have d5_12 : x5 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o5
    rw [e] at a
    linarith [o12, w3_le h u x0 x12 x2 x5, a, w2_le h u x0 x12 x2]
  have d5_13 : x5 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o5
    rw [e] at a
    linarith [o13, w3_le h u x0 x13 x2 x6, a, w2_le h u x0 x13 x2]
  have d5_14 : x5 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o5
    rw [e] at a
    linarith [o14, w3_le h u x0 x14 x2 x6, a, w2_le h u x0 x14 x2]
  have d6_7 : x6 ≠ x7 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x7
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x7
    have a := o6
    rw [e] at a
    linarith [o7, w3_le h u x0 x7 x1 x3, a, w2_le h u x0 x7 x2]
  have d6_8 : x6 ≠ x8 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x8
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x8
    have a := o6
    rw [e] at a
    linarith [o8, w3_le h u x0 x8 x1 x3, a, w2_le h u x0 x8 x2]
  have d6_9 : x6 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    have a := o6
    rw [e] at a
    linarith [o9, w3_le h u x0 x9 x1 x4, a, w2_le h u x0 x9 x2]
  have d6_10 : x6 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    have a := o6
    rw [e] at a
    linarith [o10, w3_le h u x0 x10 x1 x4, a, w2_le h u x0 x10 x2]
  have d6_11 : x6 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o6
    rw [e] at a
    linarith [o11, w3_le h u x0 x11 x2 x5, a, w2_le h u x0 x11 x2]
  have d6_12 : x6 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o6
    rw [e] at a
    linarith [o12, w3_le h u x0 x12 x2 x5, a, w2_le h u x0 x12 x2]
  have d6_13 : x6 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o6
    rw [e] at a
    linarith [o13, w3_le h u x0 x13 x2 x6, a, w2_le h u x0 x13 x2]
  have d6_14 : x6 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o6
    rw [e] at a
    linarith [o14, w3_le h u x0 x14 x2 x6, a, w2_le h u x0 x14 x2]
  have d7_8 : x7 ≠ x8 := by
    exact s7_8
  have d7_9 : x7 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    have a := o7
    rw [e] at a
    linarith [o9, a, w3_le2 h u x0 x9 (x := x1) (y := x3) (x' := x1) (y' := x4) (Or.inr s3_4)]
  have d7_10 : x7 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    have a := o7
    rw [e] at a
    linarith [o10, a, w3_le2 h u x0 x10 (x := x1) (y := x3) (x' := x1) (y' := x4) (Or.inr s3_4)]
  have d7_11 : x7 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o7
    rw [e] at a
    linarith [o11, a, w3_le2 h u x0 x11 (x := x1) (y := x3) (x' := x2) (y' := x5) (Or.inl s1_2)]
  have d7_12 : x7 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o7
    rw [e] at a
    linarith [o12, a, w3_le2 h u x0 x12 (x := x1) (y := x3) (x' := x2) (y' := x5) (Or.inl s1_2)]
  have d7_13 : x7 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o7
    rw [e] at a
    linarith [o13, a, w3_le2 h u x0 x13 (x := x1) (y := x3) (x' := x2) (y' := x6) (Or.inl s1_2)]
  have d7_14 : x7 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o7
    rw [e] at a
    linarith [o14, a, w3_le2 h u x0 x14 (x := x1) (y := x3) (x' := x2) (y' := x6) (Or.inl s1_2)]
  have d8_9 : x8 ≠ x9 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x9
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x9
    have a := o8
    rw [e] at a
    linarith [o9, a, w3_le2 h u x0 x9 (x := x1) (y := x3) (x' := x1) (y' := x4) (Or.inr s3_4)]
  have d8_10 : x8 ≠ x10 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x10
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x10
    have a := o8
    rw [e] at a
    linarith [o10, a, w3_le2 h u x0 x10 (x := x1) (y := x3) (x' := x1) (y' := x4) (Or.inr s3_4)]
  have d8_11 : x8 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o8
    rw [e] at a
    linarith [o11, a, w3_le2 h u x0 x11 (x := x1) (y := x3) (x' := x2) (y' := x5) (Or.inl s1_2)]
  have d8_12 : x8 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o8
    rw [e] at a
    linarith [o12, a, w3_le2 h u x0 x12 (x := x1) (y := x3) (x' := x2) (y' := x5) (Or.inl s1_2)]
  have d8_13 : x8 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o8
    rw [e] at a
    linarith [o13, a, w3_le2 h u x0 x13 (x := x1) (y := x3) (x' := x2) (y' := x6) (Or.inl s1_2)]
  have d8_14 : x8 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o8
    rw [e] at a
    linarith [o14, a, w3_le2 h u x0 x14 (x := x1) (y := x3) (x' := x2) (y' := x6) (Or.inl s1_2)]
  have d9_10 : x9 ≠ x10 := by
    exact s9_10
  have d9_11 : x9 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o9
    rw [e] at a
    linarith [o11, a, w3_le2 h u x0 x11 (x := x1) (y := x4) (x' := x2) (y' := x5) (Or.inl s1_2)]
  have d9_12 : x9 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o9
    rw [e] at a
    linarith [o12, a, w3_le2 h u x0 x12 (x := x1) (y := x4) (x' := x2) (y' := x5) (Or.inl s1_2)]
  have d9_13 : x9 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o9
    rw [e] at a
    linarith [o13, a, w3_le2 h u x0 x13 (x := x1) (y := x4) (x' := x2) (y' := x6) (Or.inl s1_2)]
  have d9_14 : x9 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o9
    rw [e] at a
    linarith [o14, a, w3_le2 h u x0 x14 (x := x1) (y := x4) (x' := x2) (y' := x6) (Or.inl s1_2)]
  have d10_11 : x10 ≠ x11 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x11
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x11
    have a := o10
    rw [e] at a
    linarith [o11, a, w3_le2 h u x0 x11 (x := x1) (y := x4) (x' := x2) (y' := x5) (Or.inl s1_2)]
  have d10_12 : x10 ≠ x12 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x12
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x12
    have a := o10
    rw [e] at a
    linarith [o12, a, w3_le2 h u x0 x12 (x := x1) (y := x4) (x' := x2) (y' := x5) (Or.inl s1_2)]
  have d10_13 : x10 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o10
    rw [e] at a
    linarith [o13, a, w3_le2 h u x0 x13 (x := x1) (y := x4) (x' := x2) (y' := x6) (Or.inl s1_2)]
  have d10_14 : x10 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o10
    rw [e] at a
    linarith [o14, a, w3_le2 h u x0 x14 (x := x1) (y := x4) (x' := x2) (y' := x6) (Or.inl s1_2)]
  have d11_12 : x11 ≠ x12 := by
    exact s11_12
  have d11_13 : x11 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o11
    rw [e] at a
    linarith [o13, a, w3_le2 h u x0 x13 (x := x2) (y := x5) (x' := x2) (y' := x6) (Or.inr s5_6)]
  have d11_14 : x11 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o11
    rw [e] at a
    linarith [o14, a, w3_le2 h u x0 x14 (x := x2) (y := x5) (x' := x2) (y' := x6) (Or.inr s5_6)]
  have d12_13 : x12 ≠ x13 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x13
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x13
    have a := o12
    rw [e] at a
    linarith [o13, a, w3_le2 h u x0 x13 (x := x2) (y := x5) (x' := x2) (y' := x6) (Or.inr s5_6)]
  have d12_14 : x12 ≠ x14 := by
    intro e
    have W := walk_le_one h u hmax hk l0 hdL x14
    obtain ⟨n0, n1, n2, n3⟩ := walk_nonneg h u x0 x14
    have a := o12
    rw [e] at a
    linarith [o14, a, w3_le2 h u x0 x14 (x := x2) (y := x5) (x' := x2) (y' := x6) (Or.inr s5_6)]
  have d13_14 : x13 ≠ x14 := by
    exact s13_14
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact d0_1
  · exact d0_2
  · exact d0_3
  · exact d0_4
  · exact d0_5
  · exact d0_6
  · exact d0_7
  · exact d0_8
  · exact d0_9
  · exact d0_10
  · exact d0_11
  · exact d0_12
  · exact d0_13
  · exact d0_14
  · exact (d0_1).symm
  · exact absurd rfl hij
  · exact d1_2
  · exact d1_3
  · exact d1_4
  · exact d1_5
  · exact d1_6
  · exact d1_7
  · exact d1_8
  · exact d1_9
  · exact d1_10
  · exact d1_11
  · exact d1_12
  · exact d1_13
  · exact d1_14
  · exact (d0_2).symm
  · exact (d1_2).symm
  · exact absurd rfl hij
  · exact d2_3
  · exact d2_4
  · exact d2_5
  · exact d2_6
  · exact d2_7
  · exact d2_8
  · exact d2_9
  · exact d2_10
  · exact d2_11
  · exact d2_12
  · exact d2_13
  · exact d2_14
  · exact (d0_3).symm
  · exact (d1_3).symm
  · exact (d2_3).symm
  · exact absurd rfl hij
  · exact d3_4
  · exact d3_5
  · exact d3_6
  · exact d3_7
  · exact d3_8
  · exact d3_9
  · exact d3_10
  · exact d3_11
  · exact d3_12
  · exact d3_13
  · exact d3_14
  · exact (d0_4).symm
  · exact (d1_4).symm
  · exact (d2_4).symm
  · exact (d3_4).symm
  · exact absurd rfl hij
  · exact d4_5
  · exact d4_6
  · exact d4_7
  · exact d4_8
  · exact d4_9
  · exact d4_10
  · exact d4_11
  · exact d4_12
  · exact d4_13
  · exact d4_14
  · exact (d0_5).symm
  · exact (d1_5).symm
  · exact (d2_5).symm
  · exact (d3_5).symm
  · exact (d4_5).symm
  · exact absurd rfl hij
  · exact d5_6
  · exact d5_7
  · exact d5_8
  · exact d5_9
  · exact d5_10
  · exact d5_11
  · exact d5_12
  · exact d5_13
  · exact d5_14
  · exact (d0_6).symm
  · exact (d1_6).symm
  · exact (d2_6).symm
  · exact (d3_6).symm
  · exact (d4_6).symm
  · exact (d5_6).symm
  · exact absurd rfl hij
  · exact d6_7
  · exact d6_8
  · exact d6_9
  · exact d6_10
  · exact d6_11
  · exact d6_12
  · exact d6_13
  · exact d6_14
  · exact (d0_7).symm
  · exact (d1_7).symm
  · exact (d2_7).symm
  · exact (d3_7).symm
  · exact (d4_7).symm
  · exact (d5_7).symm
  · exact (d6_7).symm
  · exact absurd rfl hij
  · exact d7_8
  · exact d7_9
  · exact d7_10
  · exact d7_11
  · exact d7_12
  · exact d7_13
  · exact d7_14
  · exact (d0_8).symm
  · exact (d1_8).symm
  · exact (d2_8).symm
  · exact (d3_8).symm
  · exact (d4_8).symm
  · exact (d5_8).symm
  · exact (d6_8).symm
  · exact (d7_8).symm
  · exact absurd rfl hij
  · exact d8_9
  · exact d8_10
  · exact d8_11
  · exact d8_12
  · exact d8_13
  · exact d8_14
  · exact (d0_9).symm
  · exact (d1_9).symm
  · exact (d2_9).symm
  · exact (d3_9).symm
  · exact (d4_9).symm
  · exact (d5_9).symm
  · exact (d6_9).symm
  · exact (d7_9).symm
  · exact (d8_9).symm
  · exact absurd rfl hij
  · exact d9_10
  · exact d9_11
  · exact d9_12
  · exact d9_13
  · exact d9_14
  · exact (d0_10).symm
  · exact (d1_10).symm
  · exact (d2_10).symm
  · exact (d3_10).symm
  · exact (d4_10).symm
  · exact (d5_10).symm
  · exact (d6_10).symm
  · exact (d7_10).symm
  · exact (d8_10).symm
  · exact (d9_10).symm
  · exact absurd rfl hij
  · exact d10_11
  · exact d10_12
  · exact d10_13
  · exact d10_14
  · exact (d0_11).symm
  · exact (d1_11).symm
  · exact (d2_11).symm
  · exact (d3_11).symm
  · exact (d4_11).symm
  · exact (d5_11).symm
  · exact (d6_11).symm
  · exact (d7_11).symm
  · exact (d8_11).symm
  · exact (d9_11).symm
  · exact (d10_11).symm
  · exact absurd rfl hij
  · exact d11_12
  · exact d11_13
  · exact d11_14
  · exact (d0_12).symm
  · exact (d1_12).symm
  · exact (d2_12).symm
  · exact (d3_12).symm
  · exact (d4_12).symm
  · exact (d5_12).symm
  · exact (d6_12).symm
  · exact (d7_12).symm
  · exact (d8_12).symm
  · exact (d9_12).symm
  · exact (d10_12).symm
  · exact (d11_12).symm
  · exact absurd rfl hij
  · exact d12_13
  · exact d12_14
  · exact (d0_13).symm
  · exact (d1_13).symm
  · exact (d2_13).symm
  · exact (d3_13).symm
  · exact (d4_13).symm
  · exact (d5_13).symm
  · exact (d6_13).symm
  · exact (d7_13).symm
  · exact (d8_13).symm
  · exact (d9_13).symm
  · exact (d10_13).symm
  · exact (d11_13).symm
  · exact (d12_13).symm
  · exact absurd rfl hij
  · exact d13_14
  · exact (d0_14).symm
  · exact (d1_14).symm
  · exact (d2_14).symm
  · exact (d3_14).symm
  · exact (d4_14).symm
  · exact (d5_14).symm
  · exact (d6_14).symm
  · exact (d7_14).symm
  · exact (d8_14).symm
  · exact (d9_14).symm
  · exact (d10_14).symm
  · exact (d11_14).symm
  · exact (d12_14).symm
  · exact (d13_14).symm
  · exact absurd rfl hij

/-- **The mask argument at the edge `7–11`**, in the canonical labelling: the tree edges `⌊(i-1)/2⌋ – i`
and the cross edges `7–11, 7–13, 9–11, 9–14, 8–12, 8–14, 10–12, 10–13`. -/
theorem core15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 w : Fin 47)
    (hd : ∀ i j : Fin 15, i ≠ j →
      ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] i ≠
        ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] j)
    (g1 : Good A u x1) (g2 : Good A u x2) (g3 : Good A u x3) (g4 : Good A u x4) (g5 : Good A u x5) (g6 : Good A u x6) (g7 : Good A u x7) (g8 : Good A u x8) (g9 : Good A u x9) (g10 : Good A u x10) (g11 : Good A u x11) (g12 : Good A u x12) (g13 : Good A u x13) (g14 : Good A u x14)
    (e13 : A x1 x3 = 1) (e14 : A x1 x4 = 1) (e25 : A x2 x5 = 1) (e26 : A x2 x6 = 1)
    (e37 : A x3 x7 = 1) (e38 : A x3 x8 = 1) (e49 : A x4 x9 = 1) (e4a : A x4 x10 = 1)
    (e5b : A x5 x11 = 1) (e5c : A x5 x12 = 1) (e6d : A x6 x13 = 1) (e6e : A x6 x14 = 1)
    (c7b : A x7 x11 = 1) (c7d : A x7 x13 = 1) (c9b : A x9 x11 = 1) (c9e : A x9 x14 = 1)
    (c8c : A x8 x12 = 1) (c8e : A x8 x14 = 1) (cac : A x10 x12 = 1) (cad : A x10 x13 = 1)
    (hwu : w ≠ u) (huw : A u w = 0) (h7 : A x7 w = 1) (h11 : A x11 w = 1) : False := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have D : ∀ i j : Fin 15, i ≠ j →
      ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] i ≠
        ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] j := hd
  have b : ∀ v : Fin 47, A v w = 0 ∨ A v w = 1 := fun v => h.binary v w
  -- the same-membership rule at `7` and `11` (both in the mask)
  have n3 : A x3 w = 0 := by
    rcases same_in h u hmax hk g7 g11.1 g3.1 c7b (s e37) (D 11 3 (by decide)) hwu huw h7 with e | e
    · rw [h11] at e; norm_num at e
    · exact e
  have n13 : A x13 w = 0 := by
    rcases same_in h u hmax hk g7 g11.1 g13.1 c7b c7d (D 11 13 (by decide)) hwu huw h7 with e | e
    · rw [h11] at e; norm_num at e
    · exact e
  have n5 : A x5 w = 0 := by
    rcases same_in h u hmax hk g11 g7.1 g5.1 (s c7b) (s e5b) (D 7 5 (by decide)) hwu huw h11 with e | e
    · rw [h7] at e; norm_num at e
    · exact e
  have n9 : A x9 w = 0 := by
    rcases same_in h u hmax hk g11 g7.1 g9.1 (s c7b) (s c9b) (D 7 9 (by decide)) hwu huw h11 with e | e
    · rw [h7] at e; norm_num at e
    · exact e
  -- every sibling pair of the double tree meets the mask
  have p18 := same_out h u hmax hk g3 g1.1 g8.1 (s e13) e38 (D 1 8 (by decide)) huw n3
  have p106 := same_out h u hmax hk g13 g10.1 g6.1 (s cad) (s e6d) (D 10 6 (by decide)) huw n13
  have p212 := same_out h u hmax hk g5 g2.1 g12.1 (s e25) e5c (D 2 12 (by decide)) huw n5
  have p144 := same_out h u hmax hk g9 g14.1 g4.1 c9e (s e49) (D 14 4 (by decide)) huw n9
  -- along the path `1, 4, 10, 12, 8, 14, 6, 2`: not both absent (the rule at the first leaf)
  have a14 := same_out (z := x4) h u hmax hk g1 g3.1 g4.1 e13 e14 (D 3 4 (by decide)) huw
  have a104 := same_out (z := x4) h u hmax hk g10 g13.1 g4.1 cad (s e4a) (D 13 4 (by decide)) huw
  have a1012 := same_out (z := x12) h u hmax hk g10 g13.1 g12.1 cad cac (D 13 12 (by decide)) huw
  have a812 := same_out (z := x12) h u hmax hk g8 g3.1 g12.1 (s e38) c8c (D 3 12 (by decide)) huw
  have a814 := same_out (z := x14) h u hmax hk g8 g3.1 g14.1 (s e38) c8e (D 3 14 (by decide)) huw
  have a614 := same_out (z := x14) h u hmax hk g6 g13.1 g14.1 e6d e6e (D 13 14 (by decide)) huw
  have a62 := same_out (z := x2) h u hmax hk g6 g13.1 g2.1 e6d (s e26) (D 13 2 (by decide)) huw
  -- not both present (four mask vertices on a 6-cycle through `7–11`)
  have c14 := c6_mask h u hmax hk g7.1 g3.1 g1.1 g4.1 g9.1 g11.1 (s e37) (s e13) e14 e49 c9b (s c7b)
    (D 7 1 (by decide)) (D 7 4 (by decide)) (D 7 9 (by decide)) (D 3 4 (by decide)) (D 3 9 (by decide))
    (D 3 11 (by decide)) (D 1 9 (by decide)) (D 1 11 (by decide)) (D 4 11 (by decide)) hwu huw
  have c104 := c6_mask h u hmax hk g7.1 g13.1 g10.1 g4.1 g9.1 g11.1 c7d (s cad) (s e4a) e49 c9b (s c7b)
    (D 7 10 (by decide)) (D 7 4 (by decide)) (D 7 9 (by decide)) (D 13 4 (by decide)) (D 13 9 (by decide))
    (D 13 11 (by decide)) (D 10 9 (by decide)) (D 10 11 (by decide)) (D 4 11 (by decide)) hwu huw
  have c1012 := c6_mask h u hmax hk g7.1 g13.1 g10.1 g12.1 g5.1 g11.1 c7d (s cad) cac (s e5c) e5b (s c7b)
    (D 7 10 (by decide)) (D 7 12 (by decide)) (D 7 5 (by decide)) (D 13 12 (by decide)) (D 13 5 (by decide))
    (D 13 11 (by decide)) (D 10 5 (by decide)) (D 10 11 (by decide)) (D 12 11 (by decide)) hwu huw
  have c812 := c6_mask h u hmax hk g7.1 g3.1 g8.1 g12.1 g5.1 g11.1 (s e37) e38 c8c (s e5c) e5b (s c7b)
    (D 7 8 (by decide)) (D 7 12 (by decide)) (D 7 5 (by decide)) (D 3 12 (by decide)) (D 3 5 (by decide))
    (D 3 11 (by decide)) (D 8 5 (by decide)) (D 8 11 (by decide)) (D 12 11 (by decide)) hwu huw
  have c814 := c6_mask h u hmax hk g7.1 g3.1 g8.1 g14.1 g9.1 g11.1 (s e37) e38 c8e (s c9e) c9b (s c7b)
    (D 7 8 (by decide)) (D 7 14 (by decide)) (D 7 9 (by decide)) (D 3 14 (by decide)) (D 3 9 (by decide))
    (D 3 11 (by decide)) (D 8 9 (by decide)) (D 8 11 (by decide)) (D 14 11 (by decide)) hwu huw
  have c614 := c6_mask h u hmax hk g7.1 g13.1 g6.1 g14.1 g9.1 g11.1 c7d (s e6d) e6e (s c9e) c9b (s c7b)
    (D 7 6 (by decide)) (D 7 14 (by decide)) (D 7 9 (by decide)) (D 13 14 (by decide)) (D 13 9 (by decide))
    (D 13 11 (by decide)) (D 6 9 (by decide)) (D 6 11 (by decide)) (D 14 11 (by decide)) hwu huw
  have c62 := c6_mask h u hmax hk g7.1 g13.1 g6.1 g2.1 g5.1 g11.1 c7d (s e6d) (s e26) e25 e5b (s c7b)
    (D 7 6 (by decide)) (D 7 2 (by decide)) (D 7 5 (by decide)) (D 13 2 (by decide)) (D 13 5 (by decide))
    (D 13 11 (by decide)) (D 6 5 (by decide)) (D 6 11 (by decide)) (D 2 11 (by decide)) hwu huw
  have := b x1; have := b x2; have := b x4; have := b x6
  have := b x8; have := b x10; have := b x12; have := b x14
  omega

end K17

end LeapsInBounds.Proofs.BookRamseyRow4
