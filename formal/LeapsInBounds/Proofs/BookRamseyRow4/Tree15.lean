module

public import LeapsInBounds.Proofs.BookRamseyRow4.Case15
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Tree

@[expose] public section

/-!
# `(4, 20)@47`, `k = 17`: the 15-vertex component, the tree and its leaves

The depth-three tree at `v₀` is all of `C`; every leaf `7..10` has one cross neighbour among `11, 12` and one among
`13, 14` (`leaves15`). Up to the symmetries of the tree the cross edges are the canonical ones of `core15`.

-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

section K17

variable {A : Fin 47 → Fin 47 → ℤ} (h : Avoiding 3 (20 - 1) A) (u : Fin 47)
  (hmax : ∀ v, deg A v ≤ deg A u) (hk : deg A u = 17)
include h hmax hk

/-- **The cross neighbours of the leaves** `7..10`: each has one neighbour among `11, 12` and one among `13, 14`. -/
theorem leaves15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Fin 47)
    (l0 : A u x0 = 1) (l1 : A u x1 = 1) (l2 : A u x2 = 1) (l3 : A u x3 = 1) (l4 : A u x4 = 1) (l5 : A u x5 = 1) (l6 : A u x6 = 1) (l7 : A u x7 = 1) (l8 : A u x8 = 1) (l9 : A u x9 = 1) (l10 : A u x10 = 1) (l11 : A u x11 = 1) (l12 : A u x12 = 1) (l13 : A u x13 = 1) (l14 : A u x14 = 1)
    (e1 : A x0 x1 = 1) (e2 : A x0 x2 = 1) (e3 : A x1 x3 = 1) (e4 : A x1 x4 = 1) (e5 : A x2 x5 = 1) (e6 : A x2 x6 = 1) (e7 : A x3 x7 = 1) (e8 : A x3 x8 = 1) (e9 : A x4 x9 = 1) (e10 : A x4 x10 = 1) (e11 : A x5 x11 = 1) (e12 : A x5 x12 = 1) (e13 : A x6 x13 = 1) (e14 : A x6 x14 = 1)
    (D : ∀ i j : Fin 15, i ≠ j → ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] i ≠ ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] j)
    (hg : ∀ v ∈ [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14], Good A u v)
    (hcl : ∀ z, A u z = 1 → ∀ v ∈ [x7, x8, x9, x10], A v z = 1 → z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 ∨ z = x5 ∨ z = x6 ∨ z = x7 ∨ z = x8 ∨ z = x9 ∨ z = x10 ∨ z = x11 ∨ z = x12 ∨ z = x13 ∨ z = x14)
    (z0 : ∀ v ∈ [x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14], A x0 v = 0) :
    ((A x7 x11 = 1 ∨ A x7 x12 = 1) ∧ (A x7 x13 = 1 ∨ A x7 x14 = 1)) ∧ ((A x8 x11 = 1 ∨ A x8 x12 = 1) ∧ (A x8 x13 = 1 ∨ A x8 x14 = 1)) ∧ ((A x9 x11 = 1 ∨ A x9 x12 = 1) ∧ (A x9 x13 = 1 ∨ A x9 x14 = 1)) ∧ ((A x10 x11 = 1 ∨ A x10 x12 = 1) ∧ (A x10 x13 = 1 ∨ A x10 x14 = 1)) := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have q : ∀ v ∈ [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14], cX A u v = 3 := fun v hv => by
    rw [← common_eq_cX h]; exact (hg v hv).2.1
  have N1 := exact3 h (q x1 (by simp)) l0 l3 l4 (s e1) e3 e4 (D 0 3 (by decide)) (D 0 4 (by decide)) (D 3 4 (by decide))
  have N2 := exact3 h (q x2 (by simp)) l0 l5 l6 (s e2) e5 e6 (D 0 5 (by decide)) (D 0 6 (by decide)) (D 5 6 (by decide))
  have N3 := exact3 h (q x3 (by simp)) l1 l7 l8 (s e3) e7 e8 (D 1 7 (by decide)) (D 1 8 (by decide)) (D 7 8 (by decide))
  have N4 := exact3 h (q x4 (by simp)) l1 l9 l10 (s e4) e9 e10 (D 1 9 (by decide)) (D 1 10 (by decide)) (D 9 10 (by decide))
  have N5 := exact3 h (q x5 (by simp)) l2 l11 l12 (s e5) e11 e12 (D 2 11 (by decide)) (D 2 12 (by decide)) (D 11 12 (by decide))
  have N6 := exact3 h (q x6 (by simp)) l2 l13 l14 (s e6) e13 e14 (D 2 13 (by decide)) (D 2 14 (by decide)) (D 13 14 (by decide))
  have L7 : ((A x7 x11 = 1 ∨ A x7 x12 = 1) ∧ (A x7 x13 = 1 ∨ A x7 x14 = 1)) := by
    obtain ⟨z1, z2, uz1, lz1, uz2, lz2, z12, pz1, pz2⟩ := nbrs3 h (q x7 (by simp)) l3 (s e7)
    have rz1 : z1 = x11 ∨ z1 = x12 ∨ z1 = x13 ∨ z1 = x14 := by
      rcases hcl z1 uz1 x7 (by simp) lz1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz1 pz1
      · exact absurd lz1 (by rw [h.symm, z0 x7 (by simp)]; norm_num)
      · rcases N1 x7 l7 (s lz1) with e' | e' | e' <;> [exact (D 7 0 (by decide) e').elim; exact (D 7 3 (by decide) e').elim; exact (D 7 4 (by decide) e').elim]
      · rcases N2 x7 l7 (s lz1) with e' | e' | e' <;> [exact (D 7 0 (by decide) e').elim; exact (D 7 5 (by decide) e').elim; exact (D 7 6 (by decide) e').elim]
      · exact absurd rfl pz1
      · rcases N4 x7 l7 (s lz1) with e' | e' | e' <;> [exact (D 7 1 (by decide) e').elim; exact (D 7 9 (by decide) e').elim; exact (D 7 10 (by decide) e').elim]
      · rcases N5 x7 l7 (s lz1) with e' | e' | e' <;> [exact (D 7 2 (by decide) e').elim; exact (D 7 11 (by decide) e').elim; exact (D 7 12 (by decide) e').elim]
      · rcases N6 x7 l7 (s lz1) with e' | e' | e' <;> [exact (D 7 2 (by decide) e').elim; exact (D 7 13 (by decide) e').elim; exact (D 7 14 (by decide) e').elim]
      · exact absurd lz1 (by rw [h.loopless]; norm_num)
      · exact (tri_false h u hmax hk l7 l8 l3 lz1 (s e8) (s e7)).elim
      · exact (no_local_c5 h u hmax hk x7 x3 x1 x4 x9 l7 l3 l1 l4 l9 (s e7) (s e3) e4 e9 (s lz1) (D 7 1 (by decide)) (D 7 4 (by decide)) (D 3 4 (by decide)) (D 3 9 (by decide)) (D 1 9 (by decide))).elim
      · exact (no_local_c5 h u hmax hk x7 x3 x1 x4 x10 l7 l3 l1 l4 l10 (s e7) (s e3) e4 e10 (s lz1) (D 7 1 (by decide)) (D 7 4 (by decide)) (D 3 4 (by decide)) (D 3 10 (by decide)) (D 1 10 (by decide))).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    have rz2 : z2 = x11 ∨ z2 = x12 ∨ z2 = x13 ∨ z2 = x14 := by
      rcases hcl z2 uz2 x7 (by simp) lz2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz2 pz2
      · exact absurd lz2 (by rw [h.symm, z0 x7 (by simp)]; norm_num)
      · rcases N1 x7 l7 (s lz2) with e' | e' | e' <;> [exact (D 7 0 (by decide) e').elim; exact (D 7 3 (by decide) e').elim; exact (D 7 4 (by decide) e').elim]
      · rcases N2 x7 l7 (s lz2) with e' | e' | e' <;> [exact (D 7 0 (by decide) e').elim; exact (D 7 5 (by decide) e').elim; exact (D 7 6 (by decide) e').elim]
      · exact absurd rfl pz2
      · rcases N4 x7 l7 (s lz2) with e' | e' | e' <;> [exact (D 7 1 (by decide) e').elim; exact (D 7 9 (by decide) e').elim; exact (D 7 10 (by decide) e').elim]
      · rcases N5 x7 l7 (s lz2) with e' | e' | e' <;> [exact (D 7 2 (by decide) e').elim; exact (D 7 11 (by decide) e').elim; exact (D 7 12 (by decide) e').elim]
      · rcases N6 x7 l7 (s lz2) with e' | e' | e' <;> [exact (D 7 2 (by decide) e').elim; exact (D 7 13 (by decide) e').elim; exact (D 7 14 (by decide) e').elim]
      · exact absurd lz2 (by rw [h.loopless]; norm_num)
      · exact (tri_false h u hmax hk l7 l8 l3 lz2 (s e8) (s e7)).elim
      · exact (no_local_c5 h u hmax hk x7 x3 x1 x4 x9 l7 l3 l1 l4 l9 (s e7) (s e3) e4 e9 (s lz2) (D 7 1 (by decide)) (D 7 4 (by decide)) (D 3 4 (by decide)) (D 3 9 (by decide)) (D 1 9 (by decide))).elim
      · exact (no_local_c5 h u hmax hk x7 x3 x1 x4 x10 l7 l3 l1 l4 l10 (s e7) (s e3) e4 e10 (s lz2) (D 7 1 (by decide)) (D 7 4 (by decide)) (D 3 4 (by decide)) (D 3 10 (by decide)) (D 1 10 (by decide))).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    rcases rz1 with e1 | e1 | e1 | e1 <;> rcases rz2 with e2 | e2 | e2 | e2 <;> rw [e1] at lz1 <;> rw [e2] at lz2
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk x7 x11 x5 x12 l7 l11 l5 l12 lz1 (s e11) e12 (s lz2) (D 7 5 (by decide)) (D 11 12 (by decide))).elim
    · exact ⟨Or.inl lz1, Or.inl lz2⟩
    · exact ⟨Or.inl lz1, Or.inr lz2⟩
    · exact (no_local_c4 h u hmax hk x7 x11 x5 x12 l7 l11 l5 l12 lz2 (s e11) e12 (s lz1) (D 7 5 (by decide)) (D 11 12 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
    · exact ⟨Or.inr lz1, Or.inl lz2⟩
    · exact ⟨Or.inr lz1, Or.inr lz2⟩
    · exact ⟨Or.inl lz2, Or.inl lz1⟩
    · exact ⟨Or.inr lz2, Or.inl lz1⟩
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk x7 x13 x6 x14 l7 l13 l6 l14 lz1 (s e13) e14 (s lz2) (D 7 6 (by decide)) (D 13 14 (by decide))).elim
    · exact ⟨Or.inl lz2, Or.inr lz1⟩
    · exact ⟨Or.inr lz2, Or.inr lz1⟩
    · exact (no_local_c4 h u hmax hk x7 x13 x6 x14 l7 l13 l6 l14 lz2 (s e13) e14 (s lz1) (D 7 6 (by decide)) (D 13 14 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
  have L8 : ((A x8 x11 = 1 ∨ A x8 x12 = 1) ∧ (A x8 x13 = 1 ∨ A x8 x14 = 1)) := by
    obtain ⟨z1, z2, uz1, lz1, uz2, lz2, z12, pz1, pz2⟩ := nbrs3 h (q x8 (by simp)) l3 (s e8)
    have rz1 : z1 = x11 ∨ z1 = x12 ∨ z1 = x13 ∨ z1 = x14 := by
      rcases hcl z1 uz1 x8 (by simp) lz1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz1 pz1
      · exact absurd lz1 (by rw [h.symm, z0 x8 (by simp)]; norm_num)
      · rcases N1 x8 l8 (s lz1) with e' | e' | e' <;> [exact (D 8 0 (by decide) e').elim; exact (D 8 3 (by decide) e').elim; exact (D 8 4 (by decide) e').elim]
      · rcases N2 x8 l8 (s lz1) with e' | e' | e' <;> [exact (D 8 0 (by decide) e').elim; exact (D 8 5 (by decide) e').elim; exact (D 8 6 (by decide) e').elim]
      · exact absurd rfl pz1
      · rcases N4 x8 l8 (s lz1) with e' | e' | e' <;> [exact (D 8 1 (by decide) e').elim; exact (D 8 9 (by decide) e').elim; exact (D 8 10 (by decide) e').elim]
      · rcases N5 x8 l8 (s lz1) with e' | e' | e' <;> [exact (D 8 2 (by decide) e').elim; exact (D 8 11 (by decide) e').elim; exact (D 8 12 (by decide) e').elim]
      · rcases N6 x8 l8 (s lz1) with e' | e' | e' <;> [exact (D 8 2 (by decide) e').elim; exact (D 8 13 (by decide) e').elim; exact (D 8 14 (by decide) e').elim]
      · exact (tri_false h u hmax hk l8 l7 l3 lz1 (s e7) (s e8)).elim
      · exact absurd lz1 (by rw [h.loopless]; norm_num)
      · exact (no_local_c5 h u hmax hk x8 x3 x1 x4 x9 l8 l3 l1 l4 l9 (s e8) (s e3) e4 e9 (s lz1) (D 8 1 (by decide)) (D 8 4 (by decide)) (D 3 4 (by decide)) (D 3 9 (by decide)) (D 1 9 (by decide))).elim
      · exact (no_local_c5 h u hmax hk x8 x3 x1 x4 x10 l8 l3 l1 l4 l10 (s e8) (s e3) e4 e10 (s lz1) (D 8 1 (by decide)) (D 8 4 (by decide)) (D 3 4 (by decide)) (D 3 10 (by decide)) (D 1 10 (by decide))).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    have rz2 : z2 = x11 ∨ z2 = x12 ∨ z2 = x13 ∨ z2 = x14 := by
      rcases hcl z2 uz2 x8 (by simp) lz2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz2 pz2
      · exact absurd lz2 (by rw [h.symm, z0 x8 (by simp)]; norm_num)
      · rcases N1 x8 l8 (s lz2) with e' | e' | e' <;> [exact (D 8 0 (by decide) e').elim; exact (D 8 3 (by decide) e').elim; exact (D 8 4 (by decide) e').elim]
      · rcases N2 x8 l8 (s lz2) with e' | e' | e' <;> [exact (D 8 0 (by decide) e').elim; exact (D 8 5 (by decide) e').elim; exact (D 8 6 (by decide) e').elim]
      · exact absurd rfl pz2
      · rcases N4 x8 l8 (s lz2) with e' | e' | e' <;> [exact (D 8 1 (by decide) e').elim; exact (D 8 9 (by decide) e').elim; exact (D 8 10 (by decide) e').elim]
      · rcases N5 x8 l8 (s lz2) with e' | e' | e' <;> [exact (D 8 2 (by decide) e').elim; exact (D 8 11 (by decide) e').elim; exact (D 8 12 (by decide) e').elim]
      · rcases N6 x8 l8 (s lz2) with e' | e' | e' <;> [exact (D 8 2 (by decide) e').elim; exact (D 8 13 (by decide) e').elim; exact (D 8 14 (by decide) e').elim]
      · exact (tri_false h u hmax hk l8 l7 l3 lz2 (s e7) (s e8)).elim
      · exact absurd lz2 (by rw [h.loopless]; norm_num)
      · exact (no_local_c5 h u hmax hk x8 x3 x1 x4 x9 l8 l3 l1 l4 l9 (s e8) (s e3) e4 e9 (s lz2) (D 8 1 (by decide)) (D 8 4 (by decide)) (D 3 4 (by decide)) (D 3 9 (by decide)) (D 1 9 (by decide))).elim
      · exact (no_local_c5 h u hmax hk x8 x3 x1 x4 x10 l8 l3 l1 l4 l10 (s e8) (s e3) e4 e10 (s lz2) (D 8 1 (by decide)) (D 8 4 (by decide)) (D 3 4 (by decide)) (D 3 10 (by decide)) (D 1 10 (by decide))).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    rcases rz1 with e1 | e1 | e1 | e1 <;> rcases rz2 with e2 | e2 | e2 | e2 <;> rw [e1] at lz1 <;> rw [e2] at lz2
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk x8 x11 x5 x12 l8 l11 l5 l12 lz1 (s e11) e12 (s lz2) (D 8 5 (by decide)) (D 11 12 (by decide))).elim
    · exact ⟨Or.inl lz1, Or.inl lz2⟩
    · exact ⟨Or.inl lz1, Or.inr lz2⟩
    · exact (no_local_c4 h u hmax hk x8 x11 x5 x12 l8 l11 l5 l12 lz2 (s e11) e12 (s lz1) (D 8 5 (by decide)) (D 11 12 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
    · exact ⟨Or.inr lz1, Or.inl lz2⟩
    · exact ⟨Or.inr lz1, Or.inr lz2⟩
    · exact ⟨Or.inl lz2, Or.inl lz1⟩
    · exact ⟨Or.inr lz2, Or.inl lz1⟩
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk x8 x13 x6 x14 l8 l13 l6 l14 lz1 (s e13) e14 (s lz2) (D 8 6 (by decide)) (D 13 14 (by decide))).elim
    · exact ⟨Or.inl lz2, Or.inr lz1⟩
    · exact ⟨Or.inr lz2, Or.inr lz1⟩
    · exact (no_local_c4 h u hmax hk x8 x13 x6 x14 l8 l13 l6 l14 lz2 (s e13) e14 (s lz1) (D 8 6 (by decide)) (D 13 14 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
  have L9 : ((A x9 x11 = 1 ∨ A x9 x12 = 1) ∧ (A x9 x13 = 1 ∨ A x9 x14 = 1)) := by
    obtain ⟨z1, z2, uz1, lz1, uz2, lz2, z12, pz1, pz2⟩ := nbrs3 h (q x9 (by simp)) l4 (s e9)
    have rz1 : z1 = x11 ∨ z1 = x12 ∨ z1 = x13 ∨ z1 = x14 := by
      rcases hcl z1 uz1 x9 (by simp) lz1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz1 pz1
      · exact absurd lz1 (by rw [h.symm, z0 x9 (by simp)]; norm_num)
      · rcases N1 x9 l9 (s lz1) with e' | e' | e' <;> [exact (D 9 0 (by decide) e').elim; exact (D 9 3 (by decide) e').elim; exact (D 9 4 (by decide) e').elim]
      · rcases N2 x9 l9 (s lz1) with e' | e' | e' <;> [exact (D 9 0 (by decide) e').elim; exact (D 9 5 (by decide) e').elim; exact (D 9 6 (by decide) e').elim]
      · rcases N3 x9 l9 (s lz1) with e' | e' | e' <;> [exact (D 9 1 (by decide) e').elim; exact (D 9 7 (by decide) e').elim; exact (D 9 8 (by decide) e').elim]
      · exact absurd rfl pz1
      · rcases N5 x9 l9 (s lz1) with e' | e' | e' <;> [exact (D 9 2 (by decide) e').elim; exact (D 9 11 (by decide) e').elim; exact (D 9 12 (by decide) e').elim]
      · rcases N6 x9 l9 (s lz1) with e' | e' | e' <;> [exact (D 9 2 (by decide) e').elim; exact (D 9 13 (by decide) e').elim; exact (D 9 14 (by decide) e').elim]
      · exact (no_local_c5 h u hmax hk x9 x4 x1 x3 x7 l9 l4 l1 l3 l7 (s e9) (s e4) e3 e7 (s lz1) (D 9 1 (by decide)) (D 9 3 (by decide)) (D 4 3 (by decide)) (D 4 7 (by decide)) (D 1 7 (by decide))).elim
      · exact (no_local_c5 h u hmax hk x9 x4 x1 x3 x8 l9 l4 l1 l3 l8 (s e9) (s e4) e3 e8 (s lz1) (D 9 1 (by decide)) (D 9 3 (by decide)) (D 4 3 (by decide)) (D 4 8 (by decide)) (D 1 8 (by decide))).elim
      · exact absurd lz1 (by rw [h.loopless]; norm_num)
      · exact (tri_false h u hmax hk l9 l10 l4 lz1 (s e10) (s e9)).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    have rz2 : z2 = x11 ∨ z2 = x12 ∨ z2 = x13 ∨ z2 = x14 := by
      rcases hcl z2 uz2 x9 (by simp) lz2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz2 pz2
      · exact absurd lz2 (by rw [h.symm, z0 x9 (by simp)]; norm_num)
      · rcases N1 x9 l9 (s lz2) with e' | e' | e' <;> [exact (D 9 0 (by decide) e').elim; exact (D 9 3 (by decide) e').elim; exact (D 9 4 (by decide) e').elim]
      · rcases N2 x9 l9 (s lz2) with e' | e' | e' <;> [exact (D 9 0 (by decide) e').elim; exact (D 9 5 (by decide) e').elim; exact (D 9 6 (by decide) e').elim]
      · rcases N3 x9 l9 (s lz2) with e' | e' | e' <;> [exact (D 9 1 (by decide) e').elim; exact (D 9 7 (by decide) e').elim; exact (D 9 8 (by decide) e').elim]
      · exact absurd rfl pz2
      · rcases N5 x9 l9 (s lz2) with e' | e' | e' <;> [exact (D 9 2 (by decide) e').elim; exact (D 9 11 (by decide) e').elim; exact (D 9 12 (by decide) e').elim]
      · rcases N6 x9 l9 (s lz2) with e' | e' | e' <;> [exact (D 9 2 (by decide) e').elim; exact (D 9 13 (by decide) e').elim; exact (D 9 14 (by decide) e').elim]
      · exact (no_local_c5 h u hmax hk x9 x4 x1 x3 x7 l9 l4 l1 l3 l7 (s e9) (s e4) e3 e7 (s lz2) (D 9 1 (by decide)) (D 9 3 (by decide)) (D 4 3 (by decide)) (D 4 7 (by decide)) (D 1 7 (by decide))).elim
      · exact (no_local_c5 h u hmax hk x9 x4 x1 x3 x8 l9 l4 l1 l3 l8 (s e9) (s e4) e3 e8 (s lz2) (D 9 1 (by decide)) (D 9 3 (by decide)) (D 4 3 (by decide)) (D 4 8 (by decide)) (D 1 8 (by decide))).elim
      · exact absurd lz2 (by rw [h.loopless]; norm_num)
      · exact (tri_false h u hmax hk l9 l10 l4 lz2 (s e10) (s e9)).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    rcases rz1 with e1 | e1 | e1 | e1 <;> rcases rz2 with e2 | e2 | e2 | e2 <;> rw [e1] at lz1 <;> rw [e2] at lz2
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk x9 x11 x5 x12 l9 l11 l5 l12 lz1 (s e11) e12 (s lz2) (D 9 5 (by decide)) (D 11 12 (by decide))).elim
    · exact ⟨Or.inl lz1, Or.inl lz2⟩
    · exact ⟨Or.inl lz1, Or.inr lz2⟩
    · exact (no_local_c4 h u hmax hk x9 x11 x5 x12 l9 l11 l5 l12 lz2 (s e11) e12 (s lz1) (D 9 5 (by decide)) (D 11 12 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
    · exact ⟨Or.inr lz1, Or.inl lz2⟩
    · exact ⟨Or.inr lz1, Or.inr lz2⟩
    · exact ⟨Or.inl lz2, Or.inl lz1⟩
    · exact ⟨Or.inr lz2, Or.inl lz1⟩
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk x9 x13 x6 x14 l9 l13 l6 l14 lz1 (s e13) e14 (s lz2) (D 9 6 (by decide)) (D 13 14 (by decide))).elim
    · exact ⟨Or.inl lz2, Or.inr lz1⟩
    · exact ⟨Or.inr lz2, Or.inr lz1⟩
    · exact (no_local_c4 h u hmax hk x9 x13 x6 x14 l9 l13 l6 l14 lz2 (s e13) e14 (s lz1) (D 9 6 (by decide)) (D 13 14 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
  have L10 : ((A x10 x11 = 1 ∨ A x10 x12 = 1) ∧ (A x10 x13 = 1 ∨ A x10 x14 = 1)) := by
    obtain ⟨z1, z2, uz1, lz1, uz2, lz2, z12, pz1, pz2⟩ := nbrs3 h (q x10 (by simp)) l4 (s e10)
    have rz1 : z1 = x11 ∨ z1 = x12 ∨ z1 = x13 ∨ z1 = x14 := by
      rcases hcl z1 uz1 x10 (by simp) lz1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz1 pz1
      · exact absurd lz1 (by rw [h.symm, z0 x10 (by simp)]; norm_num)
      · rcases N1 x10 l10 (s lz1) with e' | e' | e' <;> [exact (D 10 0 (by decide) e').elim; exact (D 10 3 (by decide) e').elim; exact (D 10 4 (by decide) e').elim]
      · rcases N2 x10 l10 (s lz1) with e' | e' | e' <;> [exact (D 10 0 (by decide) e').elim; exact (D 10 5 (by decide) e').elim; exact (D 10 6 (by decide) e').elim]
      · rcases N3 x10 l10 (s lz1) with e' | e' | e' <;> [exact (D 10 1 (by decide) e').elim; exact (D 10 7 (by decide) e').elim; exact (D 10 8 (by decide) e').elim]
      · exact absurd rfl pz1
      · rcases N5 x10 l10 (s lz1) with e' | e' | e' <;> [exact (D 10 2 (by decide) e').elim; exact (D 10 11 (by decide) e').elim; exact (D 10 12 (by decide) e').elim]
      · rcases N6 x10 l10 (s lz1) with e' | e' | e' <;> [exact (D 10 2 (by decide) e').elim; exact (D 10 13 (by decide) e').elim; exact (D 10 14 (by decide) e').elim]
      · exact (no_local_c5 h u hmax hk x10 x4 x1 x3 x7 l10 l4 l1 l3 l7 (s e10) (s e4) e3 e7 (s lz1) (D 10 1 (by decide)) (D 10 3 (by decide)) (D 4 3 (by decide)) (D 4 7 (by decide)) (D 1 7 (by decide))).elim
      · exact (no_local_c5 h u hmax hk x10 x4 x1 x3 x8 l10 l4 l1 l3 l8 (s e10) (s e4) e3 e8 (s lz1) (D 10 1 (by decide)) (D 10 3 (by decide)) (D 4 3 (by decide)) (D 4 8 (by decide)) (D 1 8 (by decide))).elim
      · exact (tri_false h u hmax hk l10 l9 l4 lz1 (s e9) (s e10)).elim
      · exact absurd lz1 (by rw [h.loopless]; norm_num)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    have rz2 : z2 = x11 ∨ z2 = x12 ∨ z2 = x13 ∨ z2 = x14 := by
      rcases hcl z2 uz2 x10 (by simp) lz2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz2 pz2
      · exact absurd lz2 (by rw [h.symm, z0 x10 (by simp)]; norm_num)
      · rcases N1 x10 l10 (s lz2) with e' | e' | e' <;> [exact (D 10 0 (by decide) e').elim; exact (D 10 3 (by decide) e').elim; exact (D 10 4 (by decide) e').elim]
      · rcases N2 x10 l10 (s lz2) with e' | e' | e' <;> [exact (D 10 0 (by decide) e').elim; exact (D 10 5 (by decide) e').elim; exact (D 10 6 (by decide) e').elim]
      · rcases N3 x10 l10 (s lz2) with e' | e' | e' <;> [exact (D 10 1 (by decide) e').elim; exact (D 10 7 (by decide) e').elim; exact (D 10 8 (by decide) e').elim]
      · exact absurd rfl pz2
      · rcases N5 x10 l10 (s lz2) with e' | e' | e' <;> [exact (D 10 2 (by decide) e').elim; exact (D 10 11 (by decide) e').elim; exact (D 10 12 (by decide) e').elim]
      · rcases N6 x10 l10 (s lz2) with e' | e' | e' <;> [exact (D 10 2 (by decide) e').elim; exact (D 10 13 (by decide) e').elim; exact (D 10 14 (by decide) e').elim]
      · exact (no_local_c5 h u hmax hk x10 x4 x1 x3 x7 l10 l4 l1 l3 l7 (s e10) (s e4) e3 e7 (s lz2) (D 10 1 (by decide)) (D 10 3 (by decide)) (D 4 3 (by decide)) (D 4 7 (by decide)) (D 1 7 (by decide))).elim
      · exact (no_local_c5 h u hmax hk x10 x4 x1 x3 x8 l10 l4 l1 l3 l8 (s e10) (s e4) e3 e8 (s lz2) (D 10 1 (by decide)) (D 10 3 (by decide)) (D 4 3 (by decide)) (D 4 8 (by decide)) (D 1 8 (by decide))).elim
      · exact (tri_false h u hmax hk l10 l9 l4 lz2 (s e9) (s e10)).elim
      · exact absurd lz2 (by rw [h.loopless]; norm_num)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    rcases rz1 with e1 | e1 | e1 | e1 <;> rcases rz2 with e2 | e2 | e2 | e2 <;> rw [e1] at lz1 <;> rw [e2] at lz2
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk x10 x11 x5 x12 l10 l11 l5 l12 lz1 (s e11) e12 (s lz2) (D 10 5 (by decide)) (D 11 12 (by decide))).elim
    · exact ⟨Or.inl lz1, Or.inl lz2⟩
    · exact ⟨Or.inl lz1, Or.inr lz2⟩
    · exact (no_local_c4 h u hmax hk x10 x11 x5 x12 l10 l11 l5 l12 lz2 (s e11) e12 (s lz1) (D 10 5 (by decide)) (D 11 12 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
    · exact ⟨Or.inr lz1, Or.inl lz2⟩
    · exact ⟨Or.inr lz1, Or.inr lz2⟩
    · exact ⟨Or.inl lz2, Or.inl lz1⟩
    · exact ⟨Or.inr lz2, Or.inl lz1⟩
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk x10 x13 x6 x14 l10 l13 l6 l14 lz1 (s e13) e14 (s lz2) (D 10 6 (by decide)) (D 13 14 (by decide))).elim
    · exact ⟨Or.inl lz2, Or.inr lz1⟩
    · exact ⟨Or.inr lz2, Or.inr lz1⟩
    · exact (no_local_c4 h u hmax hk x10 x13 x6 x14 l10 l13 l6 l14 lz2 (s e13) e14 (s lz1) (D 10 6 (by decide)) (D 13 14 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
  exact ⟨L7, L8, L9, L10⟩

omit h hmax hk in
/-- Two distinct vertices of `Fin 15`-labellings stay distinct under an injective relabelling. -/
theorem D_perm {v v' : Fin 15 → Fin 47} (hD : ∀ i j, i ≠ j → v i ≠ v j) (σ : Fin 15 → Fin 15)
    (hσ : Function.Injective σ) (hv : ∀ i, v' i = v (σ i)) : ∀ i j, i ≠ j → v' i ≠ v' j :=
  fun i j hij => by rw [hv, hv]; exact hD _ _ (hσ.ne hij)

/-- **An exterior page of a good edge**: a good vertex `x` and a local neighbour `y` have a common
neighbour outside `N[u]`. -/
theorem ext_page {x y : Fin 47} (hx : Good A u x) (hy : A u y = 1) (hxy : A x y = 1) :
    ∃ w, w ≠ u ∧ A u w = 0 ∧ A x w = 1 ∧ A y w = 1 := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  obtain ⟨z, hzy, huz, hzx⟩ := other_page h hy (s hxy) (by have := hx.2.1; omega)
  have hxz : A x z = 1 := s hzx
  have hyz := pages_blue h u (no_local_triangle h u hmax hk) hx.1 hy huz hxy hxz
  obtain ⟨-, -, c1, -⟩ := tight_pair h hx.1 hy huz hxy hxz hyz (Ne.symm hzy)
    (by rw [← common_eq_cX h]; exact hx.2.1) (by rw [hx.2.2, hk]; norm_num)
  have hcxy : 2 ≤ common A x y := by rw [common_eq_cX h]; omega
  obtain ⟨w, hwu, hxw, hwy⟩ := other_page h (s hx.1) hy hcxy
  refine ⟨w, hwu, ?_, hxw, s hwy⟩
  rcases h.binary u w with e | e
  · exact e
  · exact (tri_false h u hmax hk hx.1 hy e hxy (s hwy) hxw).elim

/-- The cross edges once `7 ∼ 11` and `7 ∼ 13`: the leaf `8` sees `12, 14`, and `9, 10` see `11, 14` and `12, 13`
in some order (no local 4-cycle); then `core15`. -/
theorem pat15a (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Fin 47)
    (_l0 : A u x0 = 1) (_l1 : A u x1 = 1) (_l2 : A u x2 = 1) (l3 : A u x3 = 1) (l4 : A u x4 = 1) (_l5 : A u x5 = 1) (_l6 : A u x6 = 1) (l7 : A u x7 = 1) (l8 : A u x8 = 1) (l9 : A u x9 = 1) (l10 : A u x10 = 1) (l11 : A u x11 = 1) (l12 : A u x12 = 1) (l13 : A u x13 = 1) (l14 : A u x14 = 1)
    (_e1 : A x0 x1 = 1) (_e2 : A x0 x2 = 1) (e3 : A x1 x3 = 1) (e4 : A x1 x4 = 1) (e5 : A x2 x5 = 1) (e6 : A x2 x6 = 1) (e7 : A x3 x7 = 1) (e8 : A x3 x8 = 1) (e9 : A x4 x9 = 1) (e10 : A x4 x10 = 1) (e11 : A x5 x11 = 1) (e12 : A x5 x12 = 1) (e13 : A x6 x13 = 1) (e14 : A x6 x14 = 1)
    (D : ∀ i j : Fin 15, i ≠ j → ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] i ≠ ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] j)
    (g1 : Good A u x1) (g2 : Good A u x2) (g3 : Good A u x3) (g4 : Good A u x4) (g5 : Good A u x5) (g6 : Good A u x6) (g7 : Good A u x7) (g8 : Good A u x8) (g9 : Good A u x9) (g10 : Good A u x10) (g11 : Good A u x11) (g12 : Good A u x12) (g13 : Good A u x13) (g14 : Good A u x14)
    (c7b : A x7 x11 = 1) (c7d : A x7 x13 = 1)
    (h8 : (A x8 x11 = 1 ∨ A x8 x12 = 1) ∧ (A x8 x13 = 1 ∨ A x8 x14 = 1))
    (h9 : (A x9 x11 = 1 ∨ A x9 x12 = 1) ∧ (A x9 x13 = 1 ∨ A x9 x14 = 1))
    (h10 : (A x10 x11 = 1 ∨ A x10 x12 = 1) ∧ (A x10 x13 = 1 ∨ A x10 x14 = 1)) : False := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have C4 := no_local_c4 h u hmax hk
  have c8c : A x8 x12 = 1 := by
    rcases h8.1 with e | e
    · exact (C4 x7 x11 x8 x3 l7 l11 l8 l3 c7b (s e) (s e8) e7 (D 7 8 (by decide)) (D 11 3 (by decide))).elim
    · exact e
  have c8e : A x8 x14 = 1 := by
    rcases h8.2 with e | e
    · exact (C4 x7 x13 x8 x3 l7 l13 l8 l3 c7d (s e) (s e8) e7 (D 7 8 (by decide)) (D 13 3 (by decide))).elim
    · exact e
  obtain ⟨w, hwu, huw, h7, h11⟩ := ext_page h u hmax hk g7 l11 c7b
  rcases h9 with ⟨a | a, b | b⟩
  · exact C4 x7 x11 x9 x13 l7 l11 l9 l13 c7b (s a) b (s c7d) (D 7 9 (by decide)) (D 11 13 (by decide))
  · -- `9 ∼ 11, 14`, so `10 ∼ 12, 13`: the canonical pattern
    have cac : A x10 x12 = 1 := by
      rcases h10.1 with e | e
      · exact (C4 x9 x11 x10 x4 l9 l11 l10 l4 a (s e) (s e10) e9 (D 9 10 (by decide)) (D 11 4 (by decide))).elim
      · exact e
    have cad : A x10 x13 = 1 := by
      rcases h10.2 with e | e
      · exact e
      · exact (C4 x9 x14 x10 x4 l9 l14 l10 l4 b (s e) (s e10) e9 (D 9 10 (by decide)) (D 14 4 (by decide))).elim
    exact core15 h u hmax hk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 w D g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 c7b c7d a b c8c c8e cac cad
      hwu huw h7 h11
  · -- `9 ∼ 12, 13`, so `10 ∼ 11, 14`: the canonical pattern with `9, 10` exchanged
    have c10b : A x10 x11 = 1 := by
      rcases h10.1 with e | e
      · exact e
      · exact (C4 x9 x12 x10 x4 l9 l12 l10 l4 a (s e) (s e10) e9 (D 9 10 (by decide)) (D 12 4 (by decide))).elim
    have c10e : A x10 x14 = 1 := by
      rcases h10.2 with e | e
      · exact (C4 x9 x13 x10 x4 l9 l13 l10 l4 b (s e) (s e10) e9 (D 9 10 (by decide)) (D 13 4 (by decide))).elim
      · exact e
    exact core15 h u hmax hk x0 x1 x2 x3 x4 x5 x6 x7 x8 x10 x9 x11 x12 x13 x14 w
      (D_perm D ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14] (Function.LeftInverse.injective (g := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14]) (fun i => by fin_cases i <;> rfl)) (by intro i; fin_cases i <;> simp))
      g1 g2 g3 g4 g5 g6 g7 g8 g10 g9 g11 g12 g13 g14
      e3 e4 e5 e6 e7 e8 e10 e9 e11 e12 e13 e14 c7b c7d c10b c10e c8c c8e a b hwu huw h7 h11
  · exact C4 x8 x12 x9 x14 l8 l12 l9 l14 c8c (s a) b (s c8e) (D 8 9 (by decide)) (D 12 14 (by decide))

/-- **The 15-vertex component**, from the tree and the leaf facts: every choice of the cross neighbours of `7` is the
canonical one up to exchanging `11, 12` or `13, 14`. -/
theorem pat15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Fin 47)
    (l0 : A u x0 = 1) (l1 : A u x1 = 1) (l2 : A u x2 = 1) (l3 : A u x3 = 1) (l4 : A u x4 = 1) (l5 : A u x5 = 1) (l6 : A u x6 = 1) (l7 : A u x7 = 1) (l8 : A u x8 = 1) (l9 : A u x9 = 1) (l10 : A u x10 = 1) (l11 : A u x11 = 1) (l12 : A u x12 = 1) (l13 : A u x13 = 1) (l14 : A u x14 = 1)
    (e1 : A x0 x1 = 1) (e2 : A x0 x2 = 1) (e3 : A x1 x3 = 1) (e4 : A x1 x4 = 1) (e5 : A x2 x5 = 1) (e6 : A x2 x6 = 1) (e7 : A x3 x7 = 1) (e8 : A x3 x8 = 1) (e9 : A x4 x9 = 1) (e10 : A x4 x10 = 1) (e11 : A x5 x11 = 1) (e12 : A x5 x12 = 1) (e13 : A x6 x13 = 1) (e14 : A x6 x14 = 1)
    (D : ∀ i j : Fin 15, i ≠ j → ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] i ≠ ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] j)
    (g1 : Good A u x1) (g2 : Good A u x2) (g3 : Good A u x3) (g4 : Good A u x4) (g5 : Good A u x5) (g6 : Good A u x6) (g7 : Good A u x7) (g8 : Good A u x8) (g9 : Good A u x9) (g10 : Good A u x10) (g11 : Good A u x11) (g12 : Good A u x12) (g13 : Good A u x13) (g14 : Good A u x14)
    (h7 : (A x7 x11 = 1 ∨ A x7 x12 = 1) ∧ (A x7 x13 = 1 ∨ A x7 x14 = 1))
    (h8 : (A x8 x11 = 1 ∨ A x8 x12 = 1) ∧ (A x8 x13 = 1 ∨ A x8 x14 = 1))
    (h9 : (A x9 x11 = 1 ∨ A x9 x12 = 1) ∧ (A x9 x13 = 1 ∨ A x9 x14 = 1))
    (h10 : (A x10 x11 = 1 ∨ A x10 x12 = 1) ∧ (A x10 x13 = 1 ∨ A x10 x14 = 1)) : False := by
  rcases h7 with ⟨a | a, b | b⟩
  · exact pat15a h u hmax hk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
      D
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14
      a b h8 h9 h10
  · exact pat15a h u hmax hk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x13 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l14 l13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e14 e13
      (D_perm D ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13] (Function.LeftInverse.injective (g := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13]) (fun i => by fin_cases i <;> rfl)) (by intro i; fin_cases i <;> simp))
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g14 g13
      a b ⟨h8.1, h8.2.symm⟩ ⟨h9.1, h9.2.symm⟩ ⟨h10.1, h10.2.symm⟩
  · exact pat15a h u hmax hk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x11 x13 x14 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l12 l11 l13 l14 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e12 e11 e13 e14
      (D_perm D ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14] (Function.LeftInverse.injective (g := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14]) (fun i => by fin_cases i <;> rfl)) (by intro i; fin_cases i <;> simp))
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g12 g11 g13 g14
      a b ⟨h8.1.symm, h8.2⟩ ⟨h9.1.symm, h9.2⟩ ⟨h10.1.symm, h10.2⟩
  · exact pat15a h u hmax hk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x11 x14 x13 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l12 l11 l14 l13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e12 e11 e14 e13
      (D_perm D ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 14, 13] (Function.LeftInverse.injective (g := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 14, 13]) (fun i => by fin_cases i <;> rfl)) (by intro i; fin_cases i <;> simp))
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g12 g11 g14 g13
      a b ⟨h8.1.symm, h8.2.symm⟩ ⟨h9.1.symm, h9.2.symm⟩ ⟨h10.1.symm, h10.2.symm⟩

/-- **The 15-vertex component is impossible**. -/
theorem comp15_false (C : Finset (Fin 47)) (v0 : Fin 47) (hC : C.card = 15) (hG : Comp15 A u C v0) : False := by
  obtain ⟨hv0, l0, hgood, hcl, hsum, hdv⟩ := hG
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have q : ∀ {x}, Good A u x → cX A u x = 3 := fun hg => by rw [← common_eq_cX h]; exact hg.2.1
  -- the two neighbours of `v₀` in `C`
  have hfil : (C.filter (fun y => A v0 y = 1)).card = 2 := by
    have e : ∑ y ∈ C, A v0 y = ∑ y ∈ C, if A v0 y = 1 then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl (fun y _ => by rcases h.binary v0 y with e | e <;> simp [e])
    rw [e, Finset.sum_boole] at hsum
    exact_mod_cast hsum
  obtain ⟨x1, x2, s1_2, hfeq⟩ := Finset.card_eq_two.mp hfil
  have hv0nb : ∀ y ∈ C, A v0 y = 1 → y = x1 ∨ y = x2 := fun y hy e => by
    have : y ∈ C.filter (fun y => A v0 y = 1) := Finset.mem_filter.mpr ⟨hy, e⟩
    rw [hfeq] at this; simpa using this
  have m1 : x1 ∈ C.filter (fun y => A v0 y = 1) := by rw [hfeq]; simp
  have m2 : x2 ∈ C.filter (fun y => A v0 y = 1) := by rw [hfeq]; simp
  obtain ⟨c1, e1⟩ := Finset.mem_filter.mp m1
  obtain ⟨c2, e2⟩ := Finset.mem_filter.mp m2
  have ne0 : ∀ {y}, A v0 y = 1 → y ≠ v0 := fun e hy => by rw [hy, h.loopless] at e; norm_num at e
  have G1 := hgood x1 c1 (ne0 e1)
  have G2 := hgood x2 c2 (ne0 e2)
  have l1 := G1.1
  have l2 := G2.1
  -- depth two
  obtain ⟨x3, x4, l3, e3, l4, e4, s3_4, g3, g4⟩ := nbrs3 h (q G1) l0 (s e1)
  obtain ⟨x5, x6, l5, e5, l6, e6, s5_6, g5, g6⟩ := nbrs3 h (q G2) l0 (s e2)
  have c3 := hcl x1 c1 (ne0 e1) x3 l3 e3
  have c4 := hcl x1 c1 (ne0 e1) x4 l4 e4
  have c5 := hcl x2 c2 (ne0 e2) x5 l5 e5
  have c6 := hcl x2 c2 (ne0 e2) x6 l6 e6
  have G3 := hgood x3 c3 (Ne.symm g3)
  have G4 := hgood x4 c4 (Ne.symm g4)
  have G5 := hgood x5 c5 (Ne.symm g5)
  have G6 := hgood x6 c6 (Ne.symm g6)
  -- depth three
  obtain ⟨x7, x8, l7, e7, l8, e8, s7_8, g7, g8⟩ := nbrs3 h (q G3) l1 (s e3)
  obtain ⟨x9, x10, l9, e9, l10, e10, s9_10, g9, g10⟩ := nbrs3 h (q G4) l1 (s e4)
  obtain ⟨x11, x12, l11, e11, l12, e12, s11_12, g11, g12⟩ := nbrs3 h (q G5) l2 (s e5)
  obtain ⟨x13, x14, l13, e13, l14, e14, s13_14, g13, g14⟩ := nbrs3 h (q G6) l2 (s e6)
  have c7 := hcl x3 c3 (Ne.symm g3) x7 l7 e7
  have c8 := hcl x3 c3 (Ne.symm g3) x8 l8 e8
  have c9 := hcl x4 c4 (Ne.symm g4) x9 l9 e9
  have c10 := hcl x4 c4 (Ne.symm g4) x10 l10 e10
  have c11 := hcl x5 c5 (Ne.symm g5) x11 l11 e11
  have c12 := hcl x5 c5 (Ne.symm g5) x12 l12 e12
  have c13 := hcl x6 c6 (Ne.symm g6) x13 l13 e13
  have c14 := hcl x6 c6 (Ne.symm g6) x14 l14 e14
  have D := inj15 h u hmax hk v0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 s1_2 s3_4 s5_6 s7_8 s9_10 s11_12 s13_14
    (Ne.symm g3) (Ne.symm g4) (Ne.symm g5) (Ne.symm g6) (Ne.symm g7) (Ne.symm g8) (Ne.symm g9) (Ne.symm g10)
    (Ne.symm g11) (Ne.symm g12) (Ne.symm g13) (Ne.symm g14) (by rw [← hk]; exact hdv)
  have G7 := hgood x7 c7 (D 7 0 (by decide))
  have G8 := hgood x8 c8 (D 8 0 (by decide))
  have G9 := hgood x9 c9 (D 9 0 (by decide))
  have G10 := hgood x10 c10 (D 10 0 (by decide))
  have G11 := hgood x11 c11 (D 11 0 (by decide))
  have G12 := hgood x12 c12 (D 12 0 (by decide))
  have G13 := hgood x13 c13 (D 13 0 (by decide))
  have G14 := hgood x14 c14 (D 14 0 (by decide))
  -- the tree is all of `C`
  have hinj : Function.Injective ![v0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] := fun i j e => by
    by_contra hij; exact D i j hij e
  have hsub : Finset.univ.image ![v0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] ⊆ C := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    fin_cases i <;> simpa
  have heq : Finset.univ.image ![v0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj, hC]; simp)
  have hmem : ∀ z ∈ C, z = v0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 ∨ z = x5 ∨ z = x6 ∨ z = x7 ∨ z = x8 ∨ z = x9 ∨ z = x10 ∨ z = x11 ∨ z = x12 ∨ z = x13 ∨ z = x14 := by
    intro z hz
    rw [← heq] at hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    fin_cases i <;> simp
  have hcl' : ∀ z, A u z = 1 → ∀ v ∈ [x7, x8, x9, x10], A v z = 1 → z = v0 ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 ∨ z = x5 ∨ z = x6 ∨ z = x7 ∨ z = x8 ∨ z = x9 ∨ z = x10 ∨ z = x11 ∨ z = x12 ∨ z = x13 ∨ z = x14 := by
    intro z hz v hv e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hmem z (hcl _ c7 (D 7 0 (by decide)) z hz e)
    · exact hmem z (hcl _ c8 (D 8 0 (by decide)) z hz e)
    · exact hmem z (hcl _ c9 (D 9 0 (by decide)) z hz e)
    · exact hmem z (hcl _ c10 (D 10 0 (by decide)) z hz e)
  have z0 : ∀ v ∈ [x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14], A v0 v = 0 := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c3 e with e' | e'
        · exact (D 3 1 (by decide) e').elim
        · exact (D 3 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c4 e with e' | e'
        · exact (D 4 1 (by decide) e').elim
        · exact (D 4 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c5 e with e' | e'
        · exact (D 5 1 (by decide) e').elim
        · exact (D 5 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c6 e with e' | e'
        · exact (D 6 1 (by decide) e').elim
        · exact (D 6 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c7 e with e' | e'
        · exact (D 7 1 (by decide) e').elim
        · exact (D 7 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c8 e with e' | e'
        · exact (D 8 1 (by decide) e').elim
        · exact (D 8 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c9 e with e' | e'
        · exact (D 9 1 (by decide) e').elim
        · exact (D 9 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c10 e with e' | e'
        · exact (D 10 1 (by decide) e').elim
        · exact (D 10 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c11 e with e' | e'
        · exact (D 11 1 (by decide) e').elim
        · exact (D 11 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c12 e with e' | e'
        · exact (D 12 1 (by decide) e').elim
        · exact (D 12 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c13 e with e' | e'
        · exact (D 13 1 (by decide) e').elim
        · exact (D 13 2 (by decide) e').elim
    · rcases h.binary v0 v with e | e
      · exact e
      · rcases hv0nb _ c14 e with e' | e'
        · exact (D 14 1 (by decide) e').elim
        · exact (D 14 2 (by decide) e').elim
  have hg : ∀ v ∈ [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14], Good A u v := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨L7, L8, L9, L10⟩ := leaves15 h u hmax hk v0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 D hg hcl' z0
  exact pat15 h u hmax hk v0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 D G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 L7 L8 L9 L10

end K17

end LeapsInBounds.Proofs.BookRamseyRow4
