module

public import LeapsInBounds.Proofs.BookRamseyRow4.Tree15
public import LeapsInBounds.Proofs.BookRamseyRow4.Heawood

@[expose] public section

/-!
# `(4, 20)@47`, `k = 17`: the 14 good vertices

The words `III` and `IFF` leave a set `C` of 14 good local vertices, closed under local adjacency. The double tree of
an edge of `C` is all of `C`, and its leaves carry the cross edges of the Heawood graph. Every vertex
is good, so `J(M_w) = 0` for every page `w` outside `N[u]`, and the Heawood mask bound (`heawood_masks`)
gives `|M_w ∩ C| ≥ 7`. Summed over the 29 pages this is `≥ 203`, against `14 · 13 = 182`.

-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

section K17

variable {A : Fin 47 → Fin 47 → ℤ} (h : Avoiding 3 (20 - 1) A) (u : Fin 47)
  (hmax : ∀ v, deg A v ≤ deg A u) (hk : deg A u = 17)
include h hmax hk

/-- At a good vertex the pair terms of the mask count vanish (the same-membership rule). -/
theorem pairT_zero {x y z w : Fin 47} (hg : Good A u x) (hy : A u y = 1) (hz : A u z = 1) (hxy : A x y = 1)
    (hxz : A x z = 1) (hne : y ≠ z) (hwu : w ≠ u) (huw : A u w = 0) : pairT A x y z w = 0 := by
  unfold pairT
  rcases h.binary x w with e | e
  · rcases same_out h u hmax hk hg hy hz hxy hxz hne huw e with a | a <;> rw [e, a] <;> ring
  · rcases same_in h u hmax hk hg hy hz hxy hxz hne hwu huw e with a | a <;> rw [e, a] <;> ring

/-- **Every mask has at least seven vertices on the Heawood graph**: in the canonical labelling,
for every page `w` outside `N[u]`. -/
theorem heawood14 (x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 : Fin 47)
    (D : ∀ i j : Fin 14, i ≠ j → ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] i ≠ ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] j)
    (g_x : Good A u x) (g_y : Good A u y) (g_a1 : Good A u a1) (g_a2 : Good A u a2) (g_b1 : Good A u b1) (g_b2 : Good A u b2) (g_l11 : Good A u l11) (g_l12 : Good A u l12) (g_l21 : Good A u l21) (g_l22 : Good A u l22) (g_m11 : Good A u m11) (g_m12 : Good A u m12) (g_m21 : Good A u m21) (g_m22 : Good A u m22)
    (e_x_y : A x y = 1) (e_x_a1 : A x a1 = 1) (e_x_a2 : A x a2 = 1) (e_y_b1 : A y b1 = 1) (e_y_b2 : A y b2 = 1) (e_a1_l11 : A a1 l11 = 1) (e_a1_l12 : A a1 l12 = 1) (e_a2_l21 : A a2 l21 = 1) (e_a2_l22 : A a2 l22 = 1) (e_b1_m11 : A b1 m11 = 1) (e_b1_m12 : A b1 m12 = 1) (e_b2_m21 : A b2 m21 = 1) (e_b2_m22 : A b2 m22 = 1) (e_l11_m11 : A l11 m11 = 1) (e_l11_m21 : A l11 m21 = 1) (e_l12_m12 : A l12 m12 = 1) (e_l12_m22 : A l12 m22 = 1) (e_l21_m11 : A l21 m11 = 1) (e_l21_m22 : A l21 m22 = 1) (e_l22_m12 : A l22 m12 = 1) (e_l22_m21 : A l22 m21 = 1)
    (w : Fin 47) (hwu : w ≠ u) (huw : A u w = 0) :
    7 ≤ A x w + A y w + A a1 w + A a2 w + A b1 w + A b2 w + A l11 w + A l12 w + A l21 w + A l22 w + A m11 w + A m12 w + A m21 w + A m22 w := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  by_contra hlt
  have ht : A x w + A y w + A a1 w + A a2 w + A b1 w + A b2 w + A l11 w + A l12 w + A l21 w + A l22 w + A m11 w + A m12 w + A m21 w + A m22 w ≤ 7 := by omega
  have hm := heawood_masks h x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 w ht
  have z0 := pairT_zero h u hmax hk g_x g_y.1 g_a1.1 e_x_y e_x_a1 (D 1 2 (by decide)) hwu huw
  have z1 := pairT_zero h u hmax hk g_x g_y.1 g_a2.1 e_x_y e_x_a2 (D 1 3 (by decide)) hwu huw
  have z2 := pairT_zero h u hmax hk g_x g_a1.1 g_a2.1 e_x_a1 e_x_a2 (D 2 3 (by decide)) hwu huw
  have z3 := pairT_zero h u hmax hk g_y g_x.1 g_b1.1 (s e_x_y) e_y_b1 (D 0 4 (by decide)) hwu huw
  have z4 := pairT_zero h u hmax hk g_y g_x.1 g_b2.1 (s e_x_y) e_y_b2 (D 0 5 (by decide)) hwu huw
  have z5 := pairT_zero h u hmax hk g_y g_b1.1 g_b2.1 e_y_b1 e_y_b2 (D 4 5 (by decide)) hwu huw
  have z6 := pairT_zero h u hmax hk g_a1 g_x.1 g_l11.1 (s e_x_a1) e_a1_l11 (D 0 6 (by decide)) hwu huw
  have z7 := pairT_zero h u hmax hk g_a1 g_x.1 g_l12.1 (s e_x_a1) e_a1_l12 (D 0 7 (by decide)) hwu huw
  have z8 := pairT_zero h u hmax hk g_a1 g_l11.1 g_l12.1 e_a1_l11 e_a1_l12 (D 6 7 (by decide)) hwu huw
  have z9 := pairT_zero h u hmax hk g_a2 g_x.1 g_l21.1 (s e_x_a2) e_a2_l21 (D 0 8 (by decide)) hwu huw
  have z10 := pairT_zero h u hmax hk g_a2 g_x.1 g_l22.1 (s e_x_a2) e_a2_l22 (D 0 9 (by decide)) hwu huw
  have z11 := pairT_zero h u hmax hk g_a2 g_l21.1 g_l22.1 e_a2_l21 e_a2_l22 (D 8 9 (by decide)) hwu huw
  have z12 := pairT_zero h u hmax hk g_b1 g_y.1 g_m11.1 (s e_y_b1) e_b1_m11 (D 1 10 (by decide)) hwu huw
  have z13 := pairT_zero h u hmax hk g_b1 g_y.1 g_m12.1 (s e_y_b1) e_b1_m12 (D 1 11 (by decide)) hwu huw
  have z14 := pairT_zero h u hmax hk g_b1 g_m11.1 g_m12.1 e_b1_m11 e_b1_m12 (D 10 11 (by decide)) hwu huw
  have z15 := pairT_zero h u hmax hk g_b2 g_y.1 g_m21.1 (s e_y_b2) e_b2_m21 (D 1 12 (by decide)) hwu huw
  have z16 := pairT_zero h u hmax hk g_b2 g_y.1 g_m22.1 (s e_y_b2) e_b2_m22 (D 1 13 (by decide)) hwu huw
  have z17 := pairT_zero h u hmax hk g_b2 g_m21.1 g_m22.1 e_b2_m21 e_b2_m22 (D 12 13 (by decide)) hwu huw
  have z18 := pairT_zero h u hmax hk g_l11 g_a1.1 g_m11.1 (s e_a1_l11) e_l11_m11 (D 2 10 (by decide)) hwu huw
  have z19 := pairT_zero h u hmax hk g_l11 g_a1.1 g_m21.1 (s e_a1_l11) e_l11_m21 (D 2 12 (by decide)) hwu huw
  have z20 := pairT_zero h u hmax hk g_l11 g_m11.1 g_m21.1 e_l11_m11 e_l11_m21 (D 10 12 (by decide)) hwu huw
  have z21 := pairT_zero h u hmax hk g_l12 g_a1.1 g_m12.1 (s e_a1_l12) e_l12_m12 (D 2 11 (by decide)) hwu huw
  have z22 := pairT_zero h u hmax hk g_l12 g_a1.1 g_m22.1 (s e_a1_l12) e_l12_m22 (D 2 13 (by decide)) hwu huw
  have z23 := pairT_zero h u hmax hk g_l12 g_m12.1 g_m22.1 e_l12_m12 e_l12_m22 (D 11 13 (by decide)) hwu huw
  have z24 := pairT_zero h u hmax hk g_l21 g_a2.1 g_m11.1 (s e_a2_l21) e_l21_m11 (D 3 10 (by decide)) hwu huw
  have z25 := pairT_zero h u hmax hk g_l21 g_a2.1 g_m22.1 (s e_a2_l21) e_l21_m22 (D 3 13 (by decide)) hwu huw
  have z26 := pairT_zero h u hmax hk g_l21 g_m11.1 g_m22.1 e_l21_m11 e_l21_m22 (D 10 13 (by decide)) hwu huw
  have z27 := pairT_zero h u hmax hk g_l22 g_a2.1 g_m12.1 (s e_a2_l22) e_l22_m12 (D 3 11 (by decide)) hwu huw
  have z28 := pairT_zero h u hmax hk g_l22 g_a2.1 g_m21.1 (s e_a2_l22) e_l22_m21 (D 3 12 (by decide)) hwu huw
  have z29 := pairT_zero h u hmax hk g_l22 g_m12.1 g_m21.1 e_l22_m12 e_l22_m21 (D 11 12 (by decide)) hwu huw
  have z30 := pairT_zero h u hmax hk g_m11 g_b1.1 g_l11.1 (s e_b1_m11) (s e_l11_m11) (D 4 6 (by decide)) hwu huw
  have z31 := pairT_zero h u hmax hk g_m11 g_b1.1 g_l21.1 (s e_b1_m11) (s e_l21_m11) (D 4 8 (by decide)) hwu huw
  have z32 := pairT_zero h u hmax hk g_m11 g_l11.1 g_l21.1 (s e_l11_m11) (s e_l21_m11) (D 6 8 (by decide)) hwu huw
  have z33 := pairT_zero h u hmax hk g_m12 g_b1.1 g_l12.1 (s e_b1_m12) (s e_l12_m12) (D 4 7 (by decide)) hwu huw
  have z34 := pairT_zero h u hmax hk g_m12 g_b1.1 g_l22.1 (s e_b1_m12) (s e_l22_m12) (D 4 9 (by decide)) hwu huw
  have z35 := pairT_zero h u hmax hk g_m12 g_l12.1 g_l22.1 (s e_l12_m12) (s e_l22_m12) (D 7 9 (by decide)) hwu huw
  have z36 := pairT_zero h u hmax hk g_m21 g_b2.1 g_l11.1 (s e_b2_m21) (s e_l11_m21) (D 5 6 (by decide)) hwu huw
  have z37 := pairT_zero h u hmax hk g_m21 g_b2.1 g_l22.1 (s e_b2_m21) (s e_l22_m21) (D 5 9 (by decide)) hwu huw
  have z38 := pairT_zero h u hmax hk g_m21 g_l11.1 g_l22.1 (s e_l11_m21) (s e_l22_m21) (D 6 9 (by decide)) hwu huw
  have z39 := pairT_zero h u hmax hk g_m22 g_b2.1 g_l12.1 (s e_b2_m22) (s e_l12_m22) (D 5 7 (by decide)) hwu huw
  have z40 := pairT_zero h u hmax hk g_m22 g_b2.1 g_l21.1 (s e_b2_m22) (s e_l21_m22) (D 5 8 (by decide)) hwu huw
  have z41 := pairT_zero h u hmax hk g_m22 g_l12.1 g_l21.1 (s e_l12_m22) (s e_l21_m22) (D 7 8 (by decide)) hwu huw
  linarith

/-- **The cross neighbours of the leaves of a double tree** covering `C`: each leaf `l_ij` has one neighbour among
`m₁₁, m₁₂` and one among `m₂₁, m₂₂`. -/
theorem leaves14 (x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 : Fin 47)
    (u_x : A u x = 1) (u_y : A u y = 1) (u_a1 : A u a1 = 1) (u_a2 : A u a2 = 1) (u_b1 : A u b1 = 1) (u_b2 : A u b2 = 1) (u_l11 : A u l11 = 1) (u_l12 : A u l12 = 1) (u_l21 : A u l21 = 1) (u_l22 : A u l22 = 1) (u_m11 : A u m11 = 1) (u_m12 : A u m12 = 1) (u_m21 : A u m21 = 1) (u_m22 : A u m22 = 1)
    (e_x_y : A x y = 1) (e_x_a1 : A x a1 = 1) (e_x_a2 : A x a2 = 1) (e_y_b1 : A y b1 = 1) (e_y_b2 : A y b2 = 1) (e_a1_l11 : A a1 l11 = 1) (e_a1_l12 : A a1 l12 = 1) (e_a2_l21 : A a2 l21 = 1) (e_a2_l22 : A a2 l22 = 1) (e_b1_m11 : A b1 m11 = 1) (e_b1_m12 : A b1 m12 = 1) (e_b2_m21 : A b2 m21 = 1) (e_b2_m22 : A b2 m22 = 1)
    (D : ∀ i j : Fin 14, i ≠ j → ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] i ≠ ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] j)
    (g_x : Good A u x) (g_y : Good A u y) (g_a1 : Good A u a1) (g_a2 : Good A u a2) (g_b1 : Good A u b1) (g_b2 : Good A u b2) (g_l11 : Good A u l11) (g_l12 : Good A u l12) (g_l21 : Good A u l21) (g_l22 : Good A u l22) (_g_m11 : Good A u m11) (_g_m12 : Good A u m12) (_g_m21 : Good A u m21) (_g_m22 : Good A u m22)
    (hcl : ∀ z, A u z = 1 → ∀ v ∈ [l11, l12, l21, l22], A v z = 1 → z = x ∨ z = y ∨ z = a1 ∨ z = a2 ∨ z = b1 ∨ z = b2 ∨ z = l11 ∨ z = l12 ∨ z = l21 ∨ z = l22 ∨ z = m11 ∨ z = m12 ∨ z = m21 ∨ z = m22) :
    ((A l11 m11 = 1 ∨ A l11 m12 = 1) ∧ (A l11 m21 = 1 ∨ A l11 m22 = 1)) ∧ ((A l12 m11 = 1 ∨ A l12 m12 = 1) ∧ (A l12 m21 = 1 ∨ A l12 m22 = 1)) ∧ ((A l21 m11 = 1 ∨ A l21 m12 = 1) ∧ (A l21 m21 = 1 ∨ A l21 m22 = 1)) ∧ ((A l22 m11 = 1 ∨ A l22 m12 = 1) ∧ (A l22 m21 = 1 ∨ A l22 m22 = 1)) := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have q : ∀ {v}, Good A u v → cX A u v = 3 := fun hg => by rw [← common_eq_cX h]; exact hg.2.1
  have N_x := exact3 h (q g_x) u_y u_a1 u_a2 e_x_y e_x_a1 e_x_a2 (D 1 2 (by decide)) (D 1 3 (by decide)) (D 2 3 (by decide))
  have N_y := exact3 h (q g_y) u_x u_b1 u_b2 (s e_x_y) e_y_b1 e_y_b2 (D 0 4 (by decide)) (D 0 5 (by decide)) (D 4 5 (by decide))
  have N_a1 := exact3 h (q g_a1) u_x u_l11 u_l12 (s e_x_a1) e_a1_l11 e_a1_l12 (D 0 6 (by decide)) (D 0 7 (by decide)) (D 6 7 (by decide))
  have N_a2 := exact3 h (q g_a2) u_x u_l21 u_l22 (s e_x_a2) e_a2_l21 e_a2_l22 (D 0 8 (by decide)) (D 0 9 (by decide)) (D 8 9 (by decide))
  have N_b1 := exact3 h (q g_b1) u_y u_m11 u_m12 (s e_y_b1) e_b1_m11 e_b1_m12 (D 1 10 (by decide)) (D 1 11 (by decide)) (D 10 11 (by decide))
  have N_b2 := exact3 h (q g_b2) u_y u_m21 u_m22 (s e_y_b2) e_b2_m21 e_b2_m22 (D 1 12 (by decide)) (D 1 13 (by decide)) (D 12 13 (by decide))
  have L_l11 : ((A l11 m11 = 1 ∨ A l11 m12 = 1) ∧ (A l11 m21 = 1 ∨ A l11 m22 = 1)) := by
    obtain ⟨z1, z2, uz1, lz1, uz2, lz2, z12, pz1, pz2⟩ := nbrs3 h (q g_l11) u_a1 (s e_a1_l11)
    have rz1 : z1 = m11 ∨ z1 = m12 ∨ z1 = m21 ∨ z1 = m22 := by
      rcases hcl z1 uz1 l11 (by simp) lz1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz1 pz1
      · rcases N_x l11 u_l11 (s lz1) with e' | e' | e' <;> [exact (D 6 1 (by decide) e').elim; exact (D 6 2 (by decide) e').elim; exact (D 6 3 (by decide) e').elim]
      · rcases N_y l11 u_l11 (s lz1) with e' | e' | e' <;> [exact (D 6 0 (by decide) e').elim; exact (D 6 4 (by decide) e').elim; exact (D 6 5 (by decide) e').elim]
      · exact absurd rfl pz1
      · rcases N_a2 l11 u_l11 (s lz1) with e' | e' | e' <;> [exact (D 6 0 (by decide) e').elim; exact (D 6 8 (by decide) e').elim; exact (D 6 9 (by decide) e').elim]
      · rcases N_b1 l11 u_l11 (s lz1) with e' | e' | e' <;> [exact (D 6 1 (by decide) e').elim; exact (D 6 10 (by decide) e').elim; exact (D 6 11 (by decide) e').elim]
      · rcases N_b2 l11 u_l11 (s lz1) with e' | e' | e' <;> [exact (D 6 1 (by decide) e').elim; exact (D 6 12 (by decide) e').elim; exact (D 6 13 (by decide) e').elim]
      · exact absurd lz1 (by rw [h.loopless]; norm_num)
      · exact (tri_false h u hmax hk u_l11 u_l12 u_a1 lz1 (s e_a1_l12) (s e_a1_l11)).elim
      · exact (no_local_c5 h u hmax hk l11 a1 x a2 l21 u_l11 u_a1 u_x u_a2 u_l21 (s e_a1_l11) (s e_x_a1) e_x_a2 e_a2_l21 (s lz1) (D 6 0 (by decide)) (D 6 3 (by decide)) (D 2 3 (by decide)) (D 2 8 (by decide)) (D 0 8 (by decide))).elim
      · exact (no_local_c5 h u hmax hk l11 a1 x a2 l22 u_l11 u_a1 u_x u_a2 u_l22 (s e_a1_l11) (s e_x_a1) e_x_a2 e_a2_l22 (s lz1) (D 6 0 (by decide)) (D 6 3 (by decide)) (D 2 3 (by decide)) (D 2 9 (by decide)) (D 0 9 (by decide))).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    have rz2 : z2 = m11 ∨ z2 = m12 ∨ z2 = m21 ∨ z2 = m22 := by
      rcases hcl z2 uz2 l11 (by simp) lz2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz2 pz2
      · rcases N_x l11 u_l11 (s lz2) with e' | e' | e' <;> [exact (D 6 1 (by decide) e').elim; exact (D 6 2 (by decide) e').elim; exact (D 6 3 (by decide) e').elim]
      · rcases N_y l11 u_l11 (s lz2) with e' | e' | e' <;> [exact (D 6 0 (by decide) e').elim; exact (D 6 4 (by decide) e').elim; exact (D 6 5 (by decide) e').elim]
      · exact absurd rfl pz2
      · rcases N_a2 l11 u_l11 (s lz2) with e' | e' | e' <;> [exact (D 6 0 (by decide) e').elim; exact (D 6 8 (by decide) e').elim; exact (D 6 9 (by decide) e').elim]
      · rcases N_b1 l11 u_l11 (s lz2) with e' | e' | e' <;> [exact (D 6 1 (by decide) e').elim; exact (D 6 10 (by decide) e').elim; exact (D 6 11 (by decide) e').elim]
      · rcases N_b2 l11 u_l11 (s lz2) with e' | e' | e' <;> [exact (D 6 1 (by decide) e').elim; exact (D 6 12 (by decide) e').elim; exact (D 6 13 (by decide) e').elim]
      · exact absurd lz2 (by rw [h.loopless]; norm_num)
      · exact (tri_false h u hmax hk u_l11 u_l12 u_a1 lz2 (s e_a1_l12) (s e_a1_l11)).elim
      · exact (no_local_c5 h u hmax hk l11 a1 x a2 l21 u_l11 u_a1 u_x u_a2 u_l21 (s e_a1_l11) (s e_x_a1) e_x_a2 e_a2_l21 (s lz2) (D 6 0 (by decide)) (D 6 3 (by decide)) (D 2 3 (by decide)) (D 2 8 (by decide)) (D 0 8 (by decide))).elim
      · exact (no_local_c5 h u hmax hk l11 a1 x a2 l22 u_l11 u_a1 u_x u_a2 u_l22 (s e_a1_l11) (s e_x_a1) e_x_a2 e_a2_l22 (s lz2) (D 6 0 (by decide)) (D 6 3 (by decide)) (D 2 3 (by decide)) (D 2 9 (by decide)) (D 0 9 (by decide))).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    rcases rz1 with e1 | e1 | e1 | e1 <;> rcases rz2 with e2 | e2 | e2 | e2 <;> rw [e1] at lz1 <;> rw [e2] at lz2
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk l11 m11 b1 m12 u_l11 u_m11 u_b1 u_m12 lz1 (s e_b1_m11) e_b1_m12 (s lz2) (D 6 4 (by decide)) (D 10 11 (by decide))).elim
    · exact ⟨Or.inl lz1, Or.inl lz2⟩
    · exact ⟨Or.inl lz1, Or.inr lz2⟩
    · exact (no_local_c4 h u hmax hk l11 m11 b1 m12 u_l11 u_m11 u_b1 u_m12 lz2 (s e_b1_m11) e_b1_m12 (s lz1) (D 6 4 (by decide)) (D 10 11 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
    · exact ⟨Or.inr lz1, Or.inl lz2⟩
    · exact ⟨Or.inr lz1, Or.inr lz2⟩
    · exact ⟨Or.inl lz2, Or.inl lz1⟩
    · exact ⟨Or.inr lz2, Or.inl lz1⟩
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk l11 m21 b2 m22 u_l11 u_m21 u_b2 u_m22 lz1 (s e_b2_m21) e_b2_m22 (s lz2) (D 6 5 (by decide)) (D 12 13 (by decide))).elim
    · exact ⟨Or.inl lz2, Or.inr lz1⟩
    · exact ⟨Or.inr lz2, Or.inr lz1⟩
    · exact (no_local_c4 h u hmax hk l11 m21 b2 m22 u_l11 u_m21 u_b2 u_m22 lz2 (s e_b2_m21) e_b2_m22 (s lz1) (D 6 5 (by decide)) (D 12 13 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
  have L_l12 : ((A l12 m11 = 1 ∨ A l12 m12 = 1) ∧ (A l12 m21 = 1 ∨ A l12 m22 = 1)) := by
    obtain ⟨z1, z2, uz1, lz1, uz2, lz2, z12, pz1, pz2⟩ := nbrs3 h (q g_l12) u_a1 (s e_a1_l12)
    have rz1 : z1 = m11 ∨ z1 = m12 ∨ z1 = m21 ∨ z1 = m22 := by
      rcases hcl z1 uz1 l12 (by simp) lz1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz1 pz1
      · rcases N_x l12 u_l12 (s lz1) with e' | e' | e' <;> [exact (D 7 1 (by decide) e').elim; exact (D 7 2 (by decide) e').elim; exact (D 7 3 (by decide) e').elim]
      · rcases N_y l12 u_l12 (s lz1) with e' | e' | e' <;> [exact (D 7 0 (by decide) e').elim; exact (D 7 4 (by decide) e').elim; exact (D 7 5 (by decide) e').elim]
      · exact absurd rfl pz1
      · rcases N_a2 l12 u_l12 (s lz1) with e' | e' | e' <;> [exact (D 7 0 (by decide) e').elim; exact (D 7 8 (by decide) e').elim; exact (D 7 9 (by decide) e').elim]
      · rcases N_b1 l12 u_l12 (s lz1) with e' | e' | e' <;> [exact (D 7 1 (by decide) e').elim; exact (D 7 10 (by decide) e').elim; exact (D 7 11 (by decide) e').elim]
      · rcases N_b2 l12 u_l12 (s lz1) with e' | e' | e' <;> [exact (D 7 1 (by decide) e').elim; exact (D 7 12 (by decide) e').elim; exact (D 7 13 (by decide) e').elim]
      · exact (tri_false h u hmax hk u_l12 u_l11 u_a1 lz1 (s e_a1_l11) (s e_a1_l12)).elim
      · exact absurd lz1 (by rw [h.loopless]; norm_num)
      · exact (no_local_c5 h u hmax hk l12 a1 x a2 l21 u_l12 u_a1 u_x u_a2 u_l21 (s e_a1_l12) (s e_x_a1) e_x_a2 e_a2_l21 (s lz1) (D 7 0 (by decide)) (D 7 3 (by decide)) (D 2 3 (by decide)) (D 2 8 (by decide)) (D 0 8 (by decide))).elim
      · exact (no_local_c5 h u hmax hk l12 a1 x a2 l22 u_l12 u_a1 u_x u_a2 u_l22 (s e_a1_l12) (s e_x_a1) e_x_a2 e_a2_l22 (s lz1) (D 7 0 (by decide)) (D 7 3 (by decide)) (D 2 3 (by decide)) (D 2 9 (by decide)) (D 0 9 (by decide))).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    have rz2 : z2 = m11 ∨ z2 = m12 ∨ z2 = m21 ∨ z2 = m22 := by
      rcases hcl z2 uz2 l12 (by simp) lz2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz2 pz2
      · rcases N_x l12 u_l12 (s lz2) with e' | e' | e' <;> [exact (D 7 1 (by decide) e').elim; exact (D 7 2 (by decide) e').elim; exact (D 7 3 (by decide) e').elim]
      · rcases N_y l12 u_l12 (s lz2) with e' | e' | e' <;> [exact (D 7 0 (by decide) e').elim; exact (D 7 4 (by decide) e').elim; exact (D 7 5 (by decide) e').elim]
      · exact absurd rfl pz2
      · rcases N_a2 l12 u_l12 (s lz2) with e' | e' | e' <;> [exact (D 7 0 (by decide) e').elim; exact (D 7 8 (by decide) e').elim; exact (D 7 9 (by decide) e').elim]
      · rcases N_b1 l12 u_l12 (s lz2) with e' | e' | e' <;> [exact (D 7 1 (by decide) e').elim; exact (D 7 10 (by decide) e').elim; exact (D 7 11 (by decide) e').elim]
      · rcases N_b2 l12 u_l12 (s lz2) with e' | e' | e' <;> [exact (D 7 1 (by decide) e').elim; exact (D 7 12 (by decide) e').elim; exact (D 7 13 (by decide) e').elim]
      · exact (tri_false h u hmax hk u_l12 u_l11 u_a1 lz2 (s e_a1_l11) (s e_a1_l12)).elim
      · exact absurd lz2 (by rw [h.loopless]; norm_num)
      · exact (no_local_c5 h u hmax hk l12 a1 x a2 l21 u_l12 u_a1 u_x u_a2 u_l21 (s e_a1_l12) (s e_x_a1) e_x_a2 e_a2_l21 (s lz2) (D 7 0 (by decide)) (D 7 3 (by decide)) (D 2 3 (by decide)) (D 2 8 (by decide)) (D 0 8 (by decide))).elim
      · exact (no_local_c5 h u hmax hk l12 a1 x a2 l22 u_l12 u_a1 u_x u_a2 u_l22 (s e_a1_l12) (s e_x_a1) e_x_a2 e_a2_l22 (s lz2) (D 7 0 (by decide)) (D 7 3 (by decide)) (D 2 3 (by decide)) (D 2 9 (by decide)) (D 0 9 (by decide))).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    rcases rz1 with e1 | e1 | e1 | e1 <;> rcases rz2 with e2 | e2 | e2 | e2 <;> rw [e1] at lz1 <;> rw [e2] at lz2
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk l12 m11 b1 m12 u_l12 u_m11 u_b1 u_m12 lz1 (s e_b1_m11) e_b1_m12 (s lz2) (D 7 4 (by decide)) (D 10 11 (by decide))).elim
    · exact ⟨Or.inl lz1, Or.inl lz2⟩
    · exact ⟨Or.inl lz1, Or.inr lz2⟩
    · exact (no_local_c4 h u hmax hk l12 m11 b1 m12 u_l12 u_m11 u_b1 u_m12 lz2 (s e_b1_m11) e_b1_m12 (s lz1) (D 7 4 (by decide)) (D 10 11 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
    · exact ⟨Or.inr lz1, Or.inl lz2⟩
    · exact ⟨Or.inr lz1, Or.inr lz2⟩
    · exact ⟨Or.inl lz2, Or.inl lz1⟩
    · exact ⟨Or.inr lz2, Or.inl lz1⟩
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk l12 m21 b2 m22 u_l12 u_m21 u_b2 u_m22 lz1 (s e_b2_m21) e_b2_m22 (s lz2) (D 7 5 (by decide)) (D 12 13 (by decide))).elim
    · exact ⟨Or.inl lz2, Or.inr lz1⟩
    · exact ⟨Or.inr lz2, Or.inr lz1⟩
    · exact (no_local_c4 h u hmax hk l12 m21 b2 m22 u_l12 u_m21 u_b2 u_m22 lz2 (s e_b2_m21) e_b2_m22 (s lz1) (D 7 5 (by decide)) (D 12 13 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
  have L_l21 : ((A l21 m11 = 1 ∨ A l21 m12 = 1) ∧ (A l21 m21 = 1 ∨ A l21 m22 = 1)) := by
    obtain ⟨z1, z2, uz1, lz1, uz2, lz2, z12, pz1, pz2⟩ := nbrs3 h (q g_l21) u_a2 (s e_a2_l21)
    have rz1 : z1 = m11 ∨ z1 = m12 ∨ z1 = m21 ∨ z1 = m22 := by
      rcases hcl z1 uz1 l21 (by simp) lz1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz1 pz1
      · rcases N_x l21 u_l21 (s lz1) with e' | e' | e' <;> [exact (D 8 1 (by decide) e').elim; exact (D 8 2 (by decide) e').elim; exact (D 8 3 (by decide) e').elim]
      · rcases N_y l21 u_l21 (s lz1) with e' | e' | e' <;> [exact (D 8 0 (by decide) e').elim; exact (D 8 4 (by decide) e').elim; exact (D 8 5 (by decide) e').elim]
      · rcases N_a1 l21 u_l21 (s lz1) with e' | e' | e' <;> [exact (D 8 0 (by decide) e').elim; exact (D 8 6 (by decide) e').elim; exact (D 8 7 (by decide) e').elim]
      · exact absurd rfl pz1
      · rcases N_b1 l21 u_l21 (s lz1) with e' | e' | e' <;> [exact (D 8 1 (by decide) e').elim; exact (D 8 10 (by decide) e').elim; exact (D 8 11 (by decide) e').elim]
      · rcases N_b2 l21 u_l21 (s lz1) with e' | e' | e' <;> [exact (D 8 1 (by decide) e').elim; exact (D 8 12 (by decide) e').elim; exact (D 8 13 (by decide) e').elim]
      · exact (no_local_c5 h u hmax hk l21 a2 x a1 l11 u_l21 u_a2 u_x u_a1 u_l11 (s e_a2_l21) (s e_x_a2) e_x_a1 e_a1_l11 (s lz1) (D 8 0 (by decide)) (D 8 2 (by decide)) (D 3 2 (by decide)) (D 3 6 (by decide)) (D 0 6 (by decide))).elim
      · exact (no_local_c5 h u hmax hk l21 a2 x a1 l12 u_l21 u_a2 u_x u_a1 u_l12 (s e_a2_l21) (s e_x_a2) e_x_a1 e_a1_l12 (s lz1) (D 8 0 (by decide)) (D 8 2 (by decide)) (D 3 2 (by decide)) (D 3 7 (by decide)) (D 0 7 (by decide))).elim
      · exact absurd lz1 (by rw [h.loopless]; norm_num)
      · exact (tri_false h u hmax hk u_l21 u_l22 u_a2 lz1 (s e_a2_l22) (s e_a2_l21)).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    have rz2 : z2 = m11 ∨ z2 = m12 ∨ z2 = m21 ∨ z2 = m22 := by
      rcases hcl z2 uz2 l21 (by simp) lz2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz2 pz2
      · rcases N_x l21 u_l21 (s lz2) with e' | e' | e' <;> [exact (D 8 1 (by decide) e').elim; exact (D 8 2 (by decide) e').elim; exact (D 8 3 (by decide) e').elim]
      · rcases N_y l21 u_l21 (s lz2) with e' | e' | e' <;> [exact (D 8 0 (by decide) e').elim; exact (D 8 4 (by decide) e').elim; exact (D 8 5 (by decide) e').elim]
      · rcases N_a1 l21 u_l21 (s lz2) with e' | e' | e' <;> [exact (D 8 0 (by decide) e').elim; exact (D 8 6 (by decide) e').elim; exact (D 8 7 (by decide) e').elim]
      · exact absurd rfl pz2
      · rcases N_b1 l21 u_l21 (s lz2) with e' | e' | e' <;> [exact (D 8 1 (by decide) e').elim; exact (D 8 10 (by decide) e').elim; exact (D 8 11 (by decide) e').elim]
      · rcases N_b2 l21 u_l21 (s lz2) with e' | e' | e' <;> [exact (D 8 1 (by decide) e').elim; exact (D 8 12 (by decide) e').elim; exact (D 8 13 (by decide) e').elim]
      · exact (no_local_c5 h u hmax hk l21 a2 x a1 l11 u_l21 u_a2 u_x u_a1 u_l11 (s e_a2_l21) (s e_x_a2) e_x_a1 e_a1_l11 (s lz2) (D 8 0 (by decide)) (D 8 2 (by decide)) (D 3 2 (by decide)) (D 3 6 (by decide)) (D 0 6 (by decide))).elim
      · exact (no_local_c5 h u hmax hk l21 a2 x a1 l12 u_l21 u_a2 u_x u_a1 u_l12 (s e_a2_l21) (s e_x_a2) e_x_a1 e_a1_l12 (s lz2) (D 8 0 (by decide)) (D 8 2 (by decide)) (D 3 2 (by decide)) (D 3 7 (by decide)) (D 0 7 (by decide))).elim
      · exact absurd lz2 (by rw [h.loopless]; norm_num)
      · exact (tri_false h u hmax hk u_l21 u_l22 u_a2 lz2 (s e_a2_l22) (s e_a2_l21)).elim
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    rcases rz1 with e1 | e1 | e1 | e1 <;> rcases rz2 with e2 | e2 | e2 | e2 <;> rw [e1] at lz1 <;> rw [e2] at lz2
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk l21 m11 b1 m12 u_l21 u_m11 u_b1 u_m12 lz1 (s e_b1_m11) e_b1_m12 (s lz2) (D 8 4 (by decide)) (D 10 11 (by decide))).elim
    · exact ⟨Or.inl lz1, Or.inl lz2⟩
    · exact ⟨Or.inl lz1, Or.inr lz2⟩
    · exact (no_local_c4 h u hmax hk l21 m11 b1 m12 u_l21 u_m11 u_b1 u_m12 lz2 (s e_b1_m11) e_b1_m12 (s lz1) (D 8 4 (by decide)) (D 10 11 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
    · exact ⟨Or.inr lz1, Or.inl lz2⟩
    · exact ⟨Or.inr lz1, Or.inr lz2⟩
    · exact ⟨Or.inl lz2, Or.inl lz1⟩
    · exact ⟨Or.inr lz2, Or.inl lz1⟩
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk l21 m21 b2 m22 u_l21 u_m21 u_b2 u_m22 lz1 (s e_b2_m21) e_b2_m22 (s lz2) (D 8 5 (by decide)) (D 12 13 (by decide))).elim
    · exact ⟨Or.inl lz2, Or.inr lz1⟩
    · exact ⟨Or.inr lz2, Or.inr lz1⟩
    · exact (no_local_c4 h u hmax hk l21 m21 b2 m22 u_l21 u_m21 u_b2 u_m22 lz2 (s e_b2_m21) e_b2_m22 (s lz1) (D 8 5 (by decide)) (D 12 13 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
  have L_l22 : ((A l22 m11 = 1 ∨ A l22 m12 = 1) ∧ (A l22 m21 = 1 ∨ A l22 m22 = 1)) := by
    obtain ⟨z1, z2, uz1, lz1, uz2, lz2, z12, pz1, pz2⟩ := nbrs3 h (q g_l22) u_a2 (s e_a2_l22)
    have rz1 : z1 = m11 ∨ z1 = m12 ∨ z1 = m21 ∨ z1 = m22 := by
      rcases hcl z1 uz1 l22 (by simp) lz1 with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz1 pz1
      · rcases N_x l22 u_l22 (s lz1) with e' | e' | e' <;> [exact (D 9 1 (by decide) e').elim; exact (D 9 2 (by decide) e').elim; exact (D 9 3 (by decide) e').elim]
      · rcases N_y l22 u_l22 (s lz1) with e' | e' | e' <;> [exact (D 9 0 (by decide) e').elim; exact (D 9 4 (by decide) e').elim; exact (D 9 5 (by decide) e').elim]
      · rcases N_a1 l22 u_l22 (s lz1) with e' | e' | e' <;> [exact (D 9 0 (by decide) e').elim; exact (D 9 6 (by decide) e').elim; exact (D 9 7 (by decide) e').elim]
      · exact absurd rfl pz1
      · rcases N_b1 l22 u_l22 (s lz1) with e' | e' | e' <;> [exact (D 9 1 (by decide) e').elim; exact (D 9 10 (by decide) e').elim; exact (D 9 11 (by decide) e').elim]
      · rcases N_b2 l22 u_l22 (s lz1) with e' | e' | e' <;> [exact (D 9 1 (by decide) e').elim; exact (D 9 12 (by decide) e').elim; exact (D 9 13 (by decide) e').elim]
      · exact (no_local_c5 h u hmax hk l22 a2 x a1 l11 u_l22 u_a2 u_x u_a1 u_l11 (s e_a2_l22) (s e_x_a2) e_x_a1 e_a1_l11 (s lz1) (D 9 0 (by decide)) (D 9 2 (by decide)) (D 3 2 (by decide)) (D 3 6 (by decide)) (D 0 6 (by decide))).elim
      · exact (no_local_c5 h u hmax hk l22 a2 x a1 l12 u_l22 u_a2 u_x u_a1 u_l12 (s e_a2_l22) (s e_x_a2) e_x_a1 e_a1_l12 (s lz1) (D 9 0 (by decide)) (D 9 2 (by decide)) (D 3 2 (by decide)) (D 3 7 (by decide)) (D 0 7 (by decide))).elim
      · exact (tri_false h u hmax hk u_l22 u_l21 u_a2 lz1 (s e_a2_l21) (s e_a2_l22)).elim
      · exact absurd lz1 (by rw [h.loopless]; norm_num)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    have rz2 : z2 = m11 ∨ z2 = m12 ∨ z2 = m21 ∨ z2 = m22 := by
      rcases hcl z2 uz2 l22 (by simp) lz2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at lz2 pz2
      · rcases N_x l22 u_l22 (s lz2) with e' | e' | e' <;> [exact (D 9 1 (by decide) e').elim; exact (D 9 2 (by decide) e').elim; exact (D 9 3 (by decide) e').elim]
      · rcases N_y l22 u_l22 (s lz2) with e' | e' | e' <;> [exact (D 9 0 (by decide) e').elim; exact (D 9 4 (by decide) e').elim; exact (D 9 5 (by decide) e').elim]
      · rcases N_a1 l22 u_l22 (s lz2) with e' | e' | e' <;> [exact (D 9 0 (by decide) e').elim; exact (D 9 6 (by decide) e').elim; exact (D 9 7 (by decide) e').elim]
      · exact absurd rfl pz2
      · rcases N_b1 l22 u_l22 (s lz2) with e' | e' | e' <;> [exact (D 9 1 (by decide) e').elim; exact (D 9 10 (by decide) e').elim; exact (D 9 11 (by decide) e').elim]
      · rcases N_b2 l22 u_l22 (s lz2) with e' | e' | e' <;> [exact (D 9 1 (by decide) e').elim; exact (D 9 12 (by decide) e').elim; exact (D 9 13 (by decide) e').elim]
      · exact (no_local_c5 h u hmax hk l22 a2 x a1 l11 u_l22 u_a2 u_x u_a1 u_l11 (s e_a2_l22) (s e_x_a2) e_x_a1 e_a1_l11 (s lz2) (D 9 0 (by decide)) (D 9 2 (by decide)) (D 3 2 (by decide)) (D 3 6 (by decide)) (D 0 6 (by decide))).elim
      · exact (no_local_c5 h u hmax hk l22 a2 x a1 l12 u_l22 u_a2 u_x u_a1 u_l12 (s e_a2_l22) (s e_x_a2) e_x_a1 e_a1_l12 (s lz2) (D 9 0 (by decide)) (D 9 2 (by decide)) (D 3 2 (by decide)) (D 3 7 (by decide)) (D 0 7 (by decide))).elim
      · exact (tri_false h u hmax hk u_l22 u_l21 u_a2 lz2 (s e_a2_l21) (s e_a2_l22)).elim
      · exact absurd lz2 (by rw [h.loopless]; norm_num)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    rcases rz1 with e1 | e1 | e1 | e1 <;> rcases rz2 with e2 | e2 | e2 | e2 <;> rw [e1] at lz1 <;> rw [e2] at lz2
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk l22 m11 b1 m12 u_l22 u_m11 u_b1 u_m12 lz1 (s e_b1_m11) e_b1_m12 (s lz2) (D 9 4 (by decide)) (D 10 11 (by decide))).elim
    · exact ⟨Or.inl lz1, Or.inl lz2⟩
    · exact ⟨Or.inl lz1, Or.inr lz2⟩
    · exact (no_local_c4 h u hmax hk l22 m11 b1 m12 u_l22 u_m11 u_b1 u_m12 lz2 (s e_b1_m11) e_b1_m12 (s lz1) (D 9 4 (by decide)) (D 10 11 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
    · exact ⟨Or.inr lz1, Or.inl lz2⟩
    · exact ⟨Or.inr lz1, Or.inr lz2⟩
    · exact ⟨Or.inl lz2, Or.inl lz1⟩
    · exact ⟨Or.inr lz2, Or.inl lz1⟩
    · exact absurd (e1.trans e2.symm) z12
    · exact (no_local_c4 h u hmax hk l22 m21 b2 m22 u_l22 u_m21 u_b2 u_m22 lz1 (s e_b2_m21) e_b2_m22 (s lz2) (D 9 5 (by decide)) (D 12 13 (by decide))).elim
    · exact ⟨Or.inl lz2, Or.inr lz1⟩
    · exact ⟨Or.inr lz2, Or.inr lz1⟩
    · exact (no_local_c4 h u hmax hk l22 m21 b2 m22 u_l22 u_m21 u_b2 u_m22 lz2 (s e_b2_m21) e_b2_m22 (s lz1) (D 9 5 (by decide)) (D 12 13 (by decide))).elim
    · exact absurd (e1.trans e2.symm) z12
  exact ⟨L_l11, L_l12, L_l21, L_l22⟩

omit h hmax hk in
theorem D_permN {n : ℕ} {v v' : Fin n → Fin 47} (hD : ∀ i j, i ≠ j → v i ≠ v j) (σ : Fin n → Fin n)
    (hσ : Function.Injective σ) (hv : ∀ i, v' i = v (σ i)) : ∀ i j, i ≠ j → v' i ≠ v' j :=
  fun i j hij => by rw [hv, hv]; exact hD _ _ (hσ.ne hij)

/-- The cross edges once `l₁₁ ∼ m₁₁, m₂₁`: the canonical Heawood labelling up to exchanging `l₂₁, l₂₂`. -/
theorem pat14a (x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 : Fin 47)
    (_u_x : A u x = 1) (_u_y : A u y = 1) (u_a1 : A u a1 = 1) (u_a2 : A u a2 = 1) (_u_b1 : A u b1 = 1) (_u_b2 : A u b2 = 1) (u_l11 : A u l11 = 1) (u_l12 : A u l12 = 1) (u_l21 : A u l21 = 1) (u_l22 : A u l22 = 1) (u_m11 : A u m11 = 1) (u_m12 : A u m12 = 1) (u_m21 : A u m21 = 1) (u_m22 : A u m22 = 1)
    (e_x_y : A x y = 1) (e_x_a1 : A x a1 = 1) (e_x_a2 : A x a2 = 1) (e_y_b1 : A y b1 = 1) (e_y_b2 : A y b2 = 1) (e_a1_l11 : A a1 l11 = 1) (e_a1_l12 : A a1 l12 = 1) (e_a2_l21 : A a2 l21 = 1) (e_a2_l22 : A a2 l22 = 1) (e_b1_m11 : A b1 m11 = 1) (e_b1_m12 : A b1 m12 = 1) (e_b2_m21 : A b2 m21 = 1) (e_b2_m22 : A b2 m22 = 1)
    (D : ∀ i j : Fin 14, i ≠ j → ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] i ≠ ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] j)
    (g_x : Good A u x) (g_y : Good A u y) (g_a1 : Good A u a1) (g_a2 : Good A u a2) (g_b1 : Good A u b1) (g_b2 : Good A u b2) (g_l11 : Good A u l11) (g_l12 : Good A u l12) (g_l21 : Good A u l21) (g_l22 : Good A u l22) (g_m11 : Good A u m11) (g_m12 : Good A u m12) (g_m21 : Good A u m21) (g_m22 : Good A u m22)
    (c11a : A l11 m11 = 1) (c11b : A l11 m21 = 1) (h_l12 : ((A l12 m11 = 1 ∨ A l12 m12 = 1) ∧ (A l12 m21 = 1 ∨ A l12 m22 = 1))) (h_l21 : ((A l21 m11 = 1 ∨ A l21 m12 = 1) ∧ (A l21 m21 = 1 ∨ A l21 m22 = 1))) (h_l22 : ((A l22 m11 = 1 ∨ A l22 m12 = 1) ∧ (A l22 m21 = 1 ∨ A l22 m22 = 1))) :
    ∀ w, w ≠ u → A u w = 0 → 7 ≤ A x w + A y w + A a1 w + A a2 w + A b1 w + A b2 w + A l11 w + A l12 w + A l21 w + A l22 w + A m11 w + A m12 w + A m21 w + A m22 w := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have C4 := no_local_c4 h u hmax hk
  have c12a : A l12 m12 = 1 := by
    rcases h_l12.1 with e | e
    · exact (C4 l11 m11 l12 a1 u_l11 u_m11 u_l12 u_a1 c11a (s e) (s e_a1_l12) e_a1_l11 (D 6 7 (by decide)) (D 10 2 (by decide))).elim
    · exact e
  have c12b : A l12 m22 = 1 := by
    rcases h_l12.2 with e | e
    · exact (C4 l11 m21 l12 a1 u_l11 u_m21 u_l12 u_a1 c11b (s e) (s e_a1_l12) e_a1_l11 (D 6 7 (by decide)) (D 12 2 (by decide))).elim
    · exact e
  intro w hwu huw
  rcases h_l21 with ⟨a | a, b | b⟩
  · exact (C4 l11 m11 l21 m21 u_l11 u_m11 u_l21 u_m21 c11a (s a) b (s c11b) (D 6 8 (by decide)) (D 10 12 (by decide))).elim
  · have c22a : A l22 m12 = 1 := by
      rcases h_l22.1 with e | e
      · exact (C4 l21 m11 l22 a2 u_l21 u_m11 u_l22 u_a2 a (s e) (s e_a2_l22) e_a2_l21 (D 8 9 (by decide)) (D 10 3 (by decide))).elim
      · exact e
    have c22b : A l22 m21 = 1 := by
      rcases h_l22.2 with e | e
      · exact e
      · exact (C4 l21 m22 l22 a2 u_l21 u_m22 u_l22 u_a2 b (s e) (s e_a2_l22) e_a2_l21 (D 8 9 (by decide)) (D 13 3 (by decide))).elim
    exact heawood14 h u hmax hk x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 D g_x g_y g_a1 g_a2 g_b1 g_b2 g_l11 g_l12 g_l21 g_l22 g_m11 g_m12 g_m21 g_m22 e_x_y e_x_a1 e_x_a2 e_y_b1 e_y_b2 e_a1_l11 e_a1_l12 e_a2_l21 e_a2_l22 e_b1_m11 e_b1_m12 e_b2_m21 e_b2_m22 c11a c11b c12a c12b a b c22a c22b w hwu huw
  · have c22a : A l22 m11 = 1 := by
      rcases h_l22.1 with e | e
      · exact e
      · exact (C4 l21 m12 l22 a2 u_l21 u_m12 u_l22 u_a2 a (s e) (s e_a2_l22) e_a2_l21 (D 8 9 (by decide)) (D 11 3 (by decide))).elim
    have c22b : A l22 m22 = 1 := by
      rcases h_l22.2 with e | e
      · exact (C4 l21 m21 l22 a2 u_l21 u_m21 u_l22 u_a2 b (s e) (s e_a2_l22) e_a2_l21 (D 8 9 (by decide)) (D 12 3 (by decide))).elim
      · exact e
    have := heawood14 h u hmax hk x y a1 a2 b1 b2 l11 l12 l22 l21 m11 m12 m21 m22 (D_permN D ![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13] (Function.LeftInverse.injective (g := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13]) (fun i => by fin_cases i <;> rfl)) (by intro i; fin_cases i <;> simp)) g_x g_y g_a1 g_a2 g_b1 g_b2 g_l11 g_l12 g_l22 g_l21 g_m11 g_m12 g_m21 g_m22 e_x_y e_x_a1 e_x_a2 e_y_b1 e_y_b2 e_a1_l11 e_a1_l12 e_a2_l22 e_a2_l21 e_b1_m11 e_b1_m12 e_b2_m21 e_b2_m22 c11a c11b c12a c12b c22a c22b a b w hwu huw
    linarith
  · exact (C4 l12 m12 l21 m22 u_l12 u_m12 u_l21 u_m22 c12a (s a) b (s c12b) (D 7 8 (by decide)) (D 11 13 (by decide))).elim

/-- **The masks on a double tree covering `C`** from the leaf facts: every exterior mask has at least seven of the
fourteen vertices. -/
theorem pat14 (x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 : Fin 47)
    (u_x : A u x = 1) (u_y : A u y = 1) (u_a1 : A u a1 = 1) (u_a2 : A u a2 = 1) (u_b1 : A u b1 = 1) (u_b2 : A u b2 = 1) (u_l11 : A u l11 = 1) (u_l12 : A u l12 = 1) (u_l21 : A u l21 = 1) (u_l22 : A u l22 = 1) (u_m11 : A u m11 = 1) (u_m12 : A u m12 = 1) (u_m21 : A u m21 = 1) (u_m22 : A u m22 = 1)
    (e_x_y : A x y = 1) (e_x_a1 : A x a1 = 1) (e_x_a2 : A x a2 = 1) (e_y_b1 : A y b1 = 1) (e_y_b2 : A y b2 = 1) (e_a1_l11 : A a1 l11 = 1) (e_a1_l12 : A a1 l12 = 1) (e_a2_l21 : A a2 l21 = 1) (e_a2_l22 : A a2 l22 = 1) (e_b1_m11 : A b1 m11 = 1) (e_b1_m12 : A b1 m12 = 1) (e_b2_m21 : A b2 m21 = 1) (e_b2_m22 : A b2 m22 = 1)
    (D : ∀ i j : Fin 14, i ≠ j → ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] i ≠ ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] j)
    (g_x : Good A u x) (g_y : Good A u y) (g_a1 : Good A u a1) (g_a2 : Good A u a2) (g_b1 : Good A u b1) (g_b2 : Good A u b2) (g_l11 : Good A u l11) (g_l12 : Good A u l12) (g_l21 : Good A u l21) (g_l22 : Good A u l22) (g_m11 : Good A u m11) (g_m12 : Good A u m12) (g_m21 : Good A u m21) (g_m22 : Good A u m22)
    (h_l11 : ((A l11 m11 = 1 ∨ A l11 m12 = 1) ∧ (A l11 m21 = 1 ∨ A l11 m22 = 1))) (h_l12 : ((A l12 m11 = 1 ∨ A l12 m12 = 1) ∧ (A l12 m21 = 1 ∨ A l12 m22 = 1))) (h_l21 : ((A l21 m11 = 1 ∨ A l21 m12 = 1) ∧ (A l21 m21 = 1 ∨ A l21 m22 = 1))) (h_l22 : ((A l22 m11 = 1 ∨ A l22 m12 = 1) ∧ (A l22 m21 = 1 ∨ A l22 m22 = 1))) :
    ∀ w, w ≠ u → A u w = 0 → 7 ≤ A x w + A y w + A a1 w + A a2 w + A b1 w + A b2 w + A l11 w + A l12 w + A l21 w + A l22 w + A m11 w + A m12 w + A m21 w + A m22 w := by
  intro w hwu huw
  rcases h_l11 with ⟨a | a, b | b⟩
  · exact pat14a h u hmax hk x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 u_x u_y u_a1 u_a2 u_b1 u_b2 u_l11 u_l12 u_l21 u_l22 u_m11 u_m12 u_m21 u_m22 e_x_y e_x_a1 e_x_a2 e_y_b1 e_y_b2 e_a1_l11 e_a1_l12 e_a2_l21 e_a2_l22 e_b1_m11 e_b1_m12 e_b2_m21 e_b2_m22 D g_x g_y g_a1 g_a2 g_b1 g_b2 g_l11 g_l12 g_l21 g_l22 g_m11 g_m12 g_m21 g_m22 a b h_l12 h_l21 h_l22 w hwu huw
  · have := pat14a h u hmax hk x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m22 m21 u_x u_y u_a1 u_a2 u_b1 u_b2 u_l11 u_l12 u_l21 u_l22 u_m11 u_m12 u_m22 u_m21 e_x_y e_x_a1 e_x_a2 e_y_b1 e_y_b2 e_a1_l11 e_a1_l12 e_a2_l21 e_a2_l22 e_b1_m11 e_b1_m12 e_b2_m22 e_b2_m21 (D_permN D ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12] (Function.LeftInverse.injective (g := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12]) (fun i => by fin_cases i <;> rfl)) (by intro i; fin_cases i <;> simp)) g_x g_y g_a1 g_a2 g_b1 g_b2 g_l11 g_l12 g_l21 g_l22 g_m11 g_m12 g_m22 g_m21 a b ⟨h_l12.1, h_l12.2.symm⟩ ⟨h_l21.1, h_l21.2.symm⟩ ⟨h_l22.1, h_l22.2.symm⟩ w hwu huw
    linarith
  · have := pat14a h u hmax hk x y a1 a2 b1 b2 l11 l12 l21 l22 m12 m11 m21 m22 u_x u_y u_a1 u_a2 u_b1 u_b2 u_l11 u_l12 u_l21 u_l22 u_m12 u_m11 u_m21 u_m22 e_x_y e_x_a1 e_x_a2 e_y_b1 e_y_b2 e_a1_l11 e_a1_l12 e_a2_l21 e_a2_l22 e_b1_m12 e_b1_m11 e_b2_m21 e_b2_m22 (D_permN D ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13] (Function.LeftInverse.injective (g := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13]) (fun i => by fin_cases i <;> rfl)) (by intro i; fin_cases i <;> simp)) g_x g_y g_a1 g_a2 g_b1 g_b2 g_l11 g_l12 g_l21 g_l22 g_m12 g_m11 g_m21 g_m22 a b ⟨h_l12.1.symm, h_l12.2⟩ ⟨h_l21.1.symm, h_l21.2⟩ ⟨h_l22.1.symm, h_l22.2⟩ w hwu huw
    linarith
  · have := pat14a h u hmax hk x y a1 a2 b1 b2 l11 l12 l21 l22 m12 m11 m22 m21 u_x u_y u_a1 u_a2 u_b1 u_b2 u_l11 u_l12 u_l21 u_l22 u_m12 u_m11 u_m22 u_m21 e_x_y e_x_a1 e_x_a2 e_y_b1 e_y_b2 e_a1_l11 e_a1_l12 e_a2_l21 e_a2_l22 e_b1_m12 e_b1_m11 e_b2_m22 e_b2_m21 (D_permN D ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12] (Function.LeftInverse.injective (g := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12]) (fun i => by fin_cases i <;> rfl)) (by intro i; fin_cases i <;> simp)) g_x g_y g_a1 g_a2 g_b1 g_b2 g_l11 g_l12 g_l21 g_l22 g_m12 g_m11 g_m22 g_m21 a b ⟨h_l12.1.symm, h_l12.2.symm⟩ ⟨h_l21.1.symm, h_l21.2.symm⟩ ⟨h_l22.1.symm, h_l22.2.symm⟩ w hwu huw
    linarith

/-- **The 14 good vertices are impossible**. -/
theorem comp14_false (C : Finset (Fin 47)) (hC : C.card = 14) (hG : GoodComp A u C) : False := by
  obtain ⟨hgood, hcl⟩ := hG
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have q : ∀ {v}, Good A u v → cX A u v = 3 := fun hg => by rw [← common_eq_cX h]; exact hg.2.1
  obtain ⟨x, hxC⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  have g_x := hgood x hxC
  obtain ⟨y, u_y, e_x_y⟩ : ∃ y, A u y = 1 ∧ A x y = 1 := by
    have hpos : common A u x ≠ 0 := by rw [g_x.2.1]; norm_num
    unfold common at hpos
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
    have huy : A u y = 1 := by
      rcases h.binary u y with a | a
      · rw [a] at hy; simp at hy
      · exact a
    have hyx : A y x = 1 := by
      rcases h.binary y x with a | a
      · rw [a] at hy; simp at hy
      · exact a
    exact ⟨y, huy, s hyx⟩
  have c_y := hcl x hxC y u_y e_x_y
  have g_y := hgood y c_y
  have cub : ∀ {v}, Good A u v → ∀ z, A u z = 1 → A v z = 1 → cX A u z = 3 := fun hg z hz hvz => by
    rw [← common_eq_cX h]; exact good_nbr h u hmax hk hg hz hvz
  have tri : ∀ {v}, A u v = 1 → ∀ p q, A u p = 1 → A u q = 1 → A v p = 1 → A v q = 1 → A p q = 0 :=
    fun hv p q hp hq hvp hvq => pages_blue h u (no_local_triangle h u hmax hk) hv hp hq hvp hvq
  obtain ⟨a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22, e_x_a1, e_x_a2, e_y_b1, e_y_b2, e_a1_l11, e_a1_l12,
    e_a2_l21, e_a2_l22, e_b1_m11, e_b1_m12, e_b2_m21, e_b2_m22, hin, hnd⟩ :=
    double_tree h g_x.1 u_y e_x_y (q g_x) (q g_y) (cub g_x) (cub g_y) (tri g_x.1) (tri u_y)
      (by intro D; rw [hk]; unfold cycB; push_cast; ring_nf; norm_num)
      (by intro D; rw [hk]; unfold cycB; push_cast; ring_nf; norm_num)
  have u_a1 := hin a1 (by simp)
  have u_a2 := hin a2 (by simp)
  have u_b1 := hin b1 (by simp)
  have u_b2 := hin b2 (by simp)
  have u_l11 := hin l11 (by simp)
  have u_l12 := hin l12 (by simp)
  have u_l21 := hin l21 (by simp)
  have u_l22 := hin l22 (by simp)
  have u_m11 := hin m11 (by simp)
  have u_m12 := hin m12 (by simp)
  have u_m21 := hin m21 (by simp)
  have u_m22 := hin m22 (by simp)
  have u_x := g_x.1
  have c_a1 := hcl x hxC a1 u_a1 e_x_a1
  have g_a1 := hgood a1 c_a1
  have c_a2 := hcl x hxC a2 u_a2 e_x_a2
  have g_a2 := hgood a2 c_a2
  have c_b1 := hcl y c_y b1 u_b1 e_y_b1
  have g_b1 := hgood b1 c_b1
  have c_b2 := hcl y c_y b2 u_b2 e_y_b2
  have g_b2 := hgood b2 c_b2
  have c_l11 := hcl a1 c_a1 l11 u_l11 e_a1_l11
  have g_l11 := hgood l11 c_l11
  have c_l12 := hcl a1 c_a1 l12 u_l12 e_a1_l12
  have g_l12 := hgood l12 c_l12
  have c_l21 := hcl a2 c_a2 l21 u_l21 e_a2_l21
  have g_l21 := hgood l21 c_l21
  have c_l22 := hcl a2 c_a2 l22 u_l22 e_a2_l22
  have g_l22 := hgood l22 c_l22
  have c_m11 := hcl b1 c_b1 m11 u_m11 e_b1_m11
  have g_m11 := hgood m11 c_m11
  have c_m12 := hcl b1 c_b1 m12 u_m12 e_b1_m12
  have g_m12 := hgood m12 c_m12
  have c_m21 := hcl b2 c_b2 m21 u_m21 e_b2_m21
  have g_m21 := hgood m21 c_m21
  have c_m22 := hcl b2 c_b2 m22 u_m22 e_b2_m22
  have g_m22 := hgood m22 c_m22
  have D : ∀ i j : Fin 14, i ≠ j → ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] i ≠ ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] j := by
    have hinj := List.nodup_iff_injective_get.mp hnd
    have hv : ∀ k : Fin 14, ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] k = [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22].get (Fin.cast (by simp) k) := by
      intro k; fin_cases k <;> simp
    intro i j hij e
    rw [hv i, hv j] at e
    exact hij (Fin.cast_injective _ (hinj e))
  have hinjv : Function.Injective ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] := fun i j e => by
    by_contra hij; exact D i j hij e
  have hsub : Finset.univ.image ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] ⊆ C := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    fin_cases i <;> simpa
  have heq : Finset.univ.image ![x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinjv, hC]; simp)
  have hmem : ∀ z ∈ C, z = x ∨ z = y ∨ z = a1 ∨ z = a2 ∨ z = b1 ∨ z = b2 ∨ z = l11 ∨ z = l12 ∨ z = l21 ∨ z = l22 ∨ z = m11 ∨ z = m12 ∨ z = m21 ∨ z = m22 := by
    intro z hz
    rw [← heq] at hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    fin_cases i <;> simp
  have hcl' : ∀ z, A u z = 1 → ∀ v ∈ [l11, l12, l21, l22], A v z = 1 → z = x ∨ z = y ∨ z = a1 ∨ z = a2 ∨ z = b1 ∨ z = b2 ∨ z = l11 ∨ z = l12 ∨ z = l21 ∨ z = l22 ∨ z = m11 ∨ z = m12 ∨ z = m21 ∨ z = m22 := by
    intro z hz v hv e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hmem z (hcl _ c_l11 z hz e)
    · exact hmem z (hcl _ c_l12 z hz e)
    · exact hmem z (hcl _ c_l21 z hz e)
    · exact hmem z (hcl _ c_l22 z hz e)
  obtain ⟨L11, L12, L21, L22⟩ := leaves14 h u hmax hk x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 u_x u_y u_a1 u_a2 u_b1 u_b2 u_l11 u_l12 u_l21 u_l22 u_m11 u_m12 u_m21 u_m22
    e_x_y e_x_a1 e_x_a2 e_y_b1 e_y_b2 e_a1_l11 e_a1_l12 e_a2_l21 e_a2_l22 e_b1_m11 e_b1_m12 e_b2_m21 e_b2_m22 D g_x g_y g_a1 g_a2 g_b1 g_b2 g_l11 g_l12 g_l21 g_l22 g_m11 g_m12 g_m21 g_m22 hcl'
  have hmask := pat14 h u hmax hk x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 u_x u_y u_a1 u_a2 u_b1 u_b2 u_l11 u_l12 u_l21 u_l22 u_m11 u_m12 u_m21 u_m22
    e_x_y e_x_a1 e_x_a2 e_y_b1 e_y_b2 e_a1_l11 e_a1_l12 e_a2_l21 e_a2_l22 e_b1_m11 e_b1_m12 e_b2_m21 e_b2_m22 D g_x g_y g_a1 g_a2 g_b1 g_b2 g_l11 g_l12 g_l21 g_l22 g_m11 g_m12 g_m21 g_m22 L11 L12 L21 L22
  -- the count over the 29 pages outside `N[u]`
  have hI : ∀ w, Iu A u w * 7 ≤ Iu A u w * (A x w + A y w + A a1 w + A a2 w + A b1 w + A b2 w + A l11 w + A l12 w + A l21 w + A l22 w + A m11 w + A m12 w + A m21 w + A m22 w) := by
    intro w
    by_cases hw : w = u
    · simp [Iu, hw]
    · rcases h.binary u w with e | e
      · have : Iu A u w = 1 := by simp [Iu, hw, e]
        rw [this]; linarith [hmask w hw e]
      · have : Iu A u w = 0 := by simp [Iu, hw, e]
        rw [this]; simp
  have hsum := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hI w)
  rw [← Finset.sum_mul, sumI h u, hk] at hsum
  simp only [mul_add, Finset.sum_add_distrib, sumIA h u] at hsum
  have t : ∀ {v}, Good A u v → deg A v - A v u - cX A u v = 13 := fun hg => by
    rw [hg.2.2, hk, s hg.1, q hg]; norm_num
  rw [t g_x, t g_y, t g_a1, t g_a2, t g_b1, t g_b2, t g_l11, t g_l12, t g_l21, t g_l22, t g_m11, t g_m12, t g_m21, t g_m22] at hsum
  norm_num at hsum

end K17

end LeapsInBounds.Proofs.BookRamseyRow4
