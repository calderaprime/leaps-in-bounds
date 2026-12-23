module

public import LeapsInBounds.Proofs.BookRamseyRow4.Two19

@[expose] public section

/-!
# `(4,19)@45`: no red edge with one page

A one-page edge gives a triangle `u, x, y` of one-page edges. In `H = G[N(u)]` the edge `xy` is isolated,
so by the budget the other fourteen vertices `K` are cubic with neighbours in `K` (girth six: the Heawood graph). The
exterior neighbourhoods of `x` and `y` partition `Y`, so every mask `M_w` contains `x` or `y` and sees at most six
vertices of `K`; the count `14 · 12 = 28 · 6` makes it exactly six (`masks`). Every edge of `K` lies on a 6-cycle
(a double tree with `T = K`, `tight`), so it is tight and lies in two masks: 42 mask–edge incidences. But a six-set of
the double tree of an edge it contains meets every 6-cycle through that edge in at most one further vertex, so it
spans only that edge (`mask_le`): at most 28 incidences.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C19

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 45 → Fin 45 → ℤ}

section

variable (h : Avoiding 3 (19 - 1) A)
include h

theorem psum3 {u v a b c : Fin 45} (P : ∀ m, A u m = 1 ∧ A v m = 1 ↔ m = a ∨ m = b ∨ m = c) (dab : a ≠ b)
    (dac : a ≠ c) (dbc : b ≠ c) (f : Fin 45 → ℤ) : ∑ m, A u m * A v m * f m = f a + f b + f c := by
  rw [psum h (s := {a, b, c}) (fun m => by rw [P]; simp) f]
  rw [sum_insert (by simp [dab, dac]), sum_insert (by simp [dbc]), sum_singleton]; ring

theorem psum5 {u v p q1 q2 q3 q4 : Fin 45}
    (hnb : ∀ m, A u m = 1 → A v m = 1 → m = p ∨ m = q1 ∨ m = q2 ∨ m = q3 ∨ m = q4)
    (hup : A u p = 1) (hvp : A v p = 1) (h1 : A u q1 = 1) (h2 : A u q2 = 1) (h3 : A u q3 = 1) (h4 : A u q4 = 1)
    (d1 : p ≠ q1) (d2 : p ≠ q2) (d3 : p ≠ q3) (d4 : p ≠ q4) (d5 : q1 ≠ q2) (d6 : q1 ≠ q3) (d7 : q1 ≠ q4)
    (d8 : q2 ≠ q3) (d9 : q2 ≠ q4) (d10 : q3 ≠ q4) (f : Fin 45 → ℤ) :
    ∑ m, A u m * A v m * f m = f p + A v q1 * f q1 + A v q2 * f q2 + A v q3 * f q3 + A v q4 * f q4 := by
  rw [← sum_subset (subset_univ {p, q1, q2, q3, q4})]
  · rw [sum_insert (by simp [d1, d2, d3, d4]), sum_insert (by simp [d5, d6, d7]), sum_insert (by simp [d8, d9]),
      sum_insert (by simp [d10]), sum_singleton, hup, hvp, h1, h2, h3, h4]; ring
  · intro m _ hm
    rcases h.binary u m with e | e
    · rw [e]; ring
    · rcases h.binary v m with e' | e'
      · rw [e']; ring
      · exfalso; apply hm
        rcases hnb m e e' with r | r | r | r | r <;> subst r <;> simp

/-- Sums over `K` of the neighbours of a vertex of `K`. -/
theorem inner_K {u a : Fin 45} {K : Finset (Fin 45)} (hKu : ∀ v ∈ K, A u v = 1)
    (hcl : ∀ v ∈ K, ∀ m, A u m = 1 → A v m = 1 → m ∈ K) (ha : a ∈ K) (f : Fin 45 → ℤ) :
    ∑ b ∈ K, A a b * f b = ∑ m, A u m * A a m * f m := by
  rw [← sum_subset (subset_univ K)]
  · apply sum_congr rfl; intro b hb; rw [hKu b hb]; ring
  · intro m _ hm
    rcases h.binary u m with e | e
    · rw [e]; ring
    · rcases h.binary a m with e' | e'
      · rw [e']; ring
      · exact absurd (hcl a ha m e e') hm

set_option maxHeartbeats 4000000 in
/-- A mask with six vertices of the tree spans at most one edge of it. -/
theorem mask_le {u w : Fin 45} {K : Finset (Fin 45)} (D : DT A u) (hT : D.T = K)
    (hKu : ∀ v ∈ K, A u v = 1) (hcub : ∀ v ∈ K, common A u v = 3) (hcl : ∀ v ∈ K, ∀ m, A u m = 1 → A v m = 1 → m ∈ K)
    (hw : Yi A u w = 1) (hz : ∑ v ∈ K, A w v = 6) (hwx : A w D.x = 1) (hwy : A w D.y = 1) :
    ∑ a ∈ K, ∑ b ∈ K, A a b * (A w a * A w b) ≤ 2 := by
  have nd := D.nodup h
  have nb_l1 := fun m (hum : A u m = 1) (hlm : A D.l1 m = 1) => D.nb_l1 h hum hlm
  have nb_l2 := fun m (hum : A u m = 1) (hlm : A D.l2 m = 1) => D.nb_l2 h hum hlm
  have nb_l3 := fun m (hum : A u m = 1) (hlm : A D.l3 m = 1) => D.nb_l3 h hum hlm
  have nb_l4 := fun m (hum : A u m = 1) (hlm : A D.l4 m = 1) => D.nb_l4 h hum hlm
  have nb_l5 := fun m (hum : A u m = 1) (hlm : A D.l5 m = 1) => D.nb_l5 h hum hlm
  have nb_l6 := fun m (hum : A u m = 1) (hlm : A D.l6 m = 1) => D.nb_l6 h hum hlm
  have nb_l7 := fun m (hum : A u m = 1) (hlm : A D.l7 m = 1) => D.nb_l7 h hum hlm
  have nb_l8 := fun m (hum : A u m = 1) (hlm : A D.l8 m = 1) => D.nb_l8 h hum hlm
  have cy_l1_l5 := fun (e : A D.l1 D.l5 = 1) => (D.cyc_l1_l5 h e).2 w hw
  have cy_l1_l6 := fun (e : A D.l1 D.l6 = 1) => (D.cyc_l1_l6 h e).2 w hw
  have cy_l1_l7 := fun (e : A D.l1 D.l7 = 1) => (D.cyc_l1_l7 h e).2 w hw
  have cy_l1_l8 := fun (e : A D.l1 D.l8 = 1) => (D.cyc_l1_l8 h e).2 w hw
  have cy_l2_l5 := fun (e : A D.l2 D.l5 = 1) => (D.cyc_l2_l5 h e).2 w hw
  have cy_l2_l6 := fun (e : A D.l2 D.l6 = 1) => (D.cyc_l2_l6 h e).2 w hw
  have cy_l2_l7 := fun (e : A D.l2 D.l7 = 1) => (D.cyc_l2_l7 h e).2 w hw
  have cy_l2_l8 := fun (e : A D.l2 D.l8 = 1) => (D.cyc_l2_l8 h e).2 w hw
  have cy_l3_l5 := fun (e : A D.l3 D.l5 = 1) => (D.cyc_l3_l5 h e).2 w hw
  have cy_l3_l6 := fun (e : A D.l3 D.l6 = 1) => (D.cyc_l3_l6 h e).2 w hw
  have cy_l3_l7 := fun (e : A D.l3 D.l7 = 1) => (D.cyc_l3_l7 h e).2 w hw
  have cy_l3_l8 := fun (e : A D.l3 D.l8 = 1) => (D.cyc_l3_l8 h e).2 w hw
  have cy_l4_l5 := fun (e : A D.l4 D.l5 = 1) => (D.cyc_l4_l5 h e).2 w hw
  have cy_l4_l6 := fun (e : A D.l4 D.l6 = 1) => (D.cyc_l4_l6 h e).2 w hw
  have cy_l4_l7 := fun (e : A D.l4 D.l7 = 1) => (D.cyc_l4_l7 h e).2 w hw
  have cy_l4_l8 := fun (e : A D.l4 D.l8 = 1) => (D.cyc_l4_l8 h e).2 w hw
  have inner : ∀ a ∈ K, ∑ b ∈ K, A a b * A w b = ∑ m, A u m * A a m * A w m := fun a ha => inner_K h hKu hcl ha (A w)
  obtain ⟨x, y, x1, x2, y1, y2, l1, l2, l3, l4, l5, l6, l7, l8, Px, Py, P1, P2, P3, P4, n_y_x1, n_y_x2, n_x1_x2, n_x_y1, n_x_y2, n_y1_y2, n_x_l1, n_x_l2, n_l1_l2, n_x_l3, n_x_l4, n_l3_l4, n_y_l5, n_y_l6, n_l5_l6, n_y_l7, n_y_l8, n_l7_l8⟩ := D
  dsimp only at *
  simp only [DT.T] at hT nb_l1 nb_l2 nb_l3 nb_l4 nb_l5 nb_l6 nb_l7 nb_l8
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at nd
  obtain ⟨⟨d_x_y, d_x_x1, d_x_x2, d_x_y1, d_x_y2, d_x_l1, d_x_l2, d_x_l3, d_x_l4, d_x_l5, d_x_l6, d_x_l7, d_x_l8⟩, ⟨d_y_x1, d_y_x2, d_y_y1, d_y_y2, d_y_l1, d_y_l2, d_y_l3, d_y_l4, d_y_l5, d_y_l6, d_y_l7, d_y_l8⟩, ⟨d_x1_x2, d_x1_y1, d_x1_y2, d_x1_l1, d_x1_l2, d_x1_l3, d_x1_l4, d_x1_l5, d_x1_l6, d_x1_l7, d_x1_l8⟩, ⟨d_x2_y1, d_x2_y2, d_x2_l1, d_x2_l2, d_x2_l3, d_x2_l4, d_x2_l5, d_x2_l6, d_x2_l7, d_x2_l8⟩, ⟨d_y1_y2, d_y1_l1, d_y1_l2, d_y1_l3, d_y1_l4, d_y1_l5, d_y1_l6, d_y1_l7, d_y1_l8⟩, ⟨d_y2_l1, d_y2_l2, d_y2_l3, d_y2_l4, d_y2_l5, d_y2_l6, d_y2_l7, d_y2_l8⟩, ⟨d_l1_l2, d_l1_l3, d_l1_l4, d_l1_l5, d_l1_l6, d_l1_l7, d_l1_l8⟩, ⟨d_l2_l3, d_l2_l4, d_l2_l5, d_l2_l6, d_l2_l7, d_l2_l8⟩, ⟨d_l3_l4, d_l3_l5, d_l3_l6, d_l3_l7, d_l3_l8⟩, ⟨d_l4_l5, d_l4_l6, d_l4_l7, d_l4_l8⟩, ⟨d_l5_l6, d_l5_l7, d_l5_l8⟩, ⟨d_l6_l7, d_l6_l8⟩, d_l7_l8⟩ := nd
  have m_x_y := (Px y).mpr (Or.inl rfl)
  have a_x_y : A x y = 1 := m_x_y.2
  have a_y_x : A y x = 1 := sy h m_x_y.2
  have hu_y : A u y = 1 := m_x_y.1
  have m_x_x1 := (Px x1).mpr (Or.inr (Or.inl rfl))
  have a_x_x1 : A x x1 = 1 := m_x_x1.2
  have a_x1_x : A x1 x = 1 := sy h m_x_x1.2
  have hu_x1 : A u x1 = 1 := m_x_x1.1
  have m_x_x2 := (Px x2).mpr (Or.inr (Or.inr rfl))
  have a_x_x2 : A x x2 = 1 := m_x_x2.2
  have a_x2_x : A x2 x = 1 := sy h m_x_x2.2
  have hu_x2 : A u x2 = 1 := m_x_x2.1
  have m_y_x := (Py x).mpr (Or.inl rfl)
  have hu_x : A u x = 1 := m_y_x.1
  have m_y_y1 := (Py y1).mpr (Or.inr (Or.inl rfl))
  have a_y_y1 : A y y1 = 1 := m_y_y1.2
  have a_y1_y : A y1 y = 1 := sy h m_y_y1.2
  have hu_y1 : A u y1 = 1 := m_y_y1.1
  have m_y_y2 := (Py y2).mpr (Or.inr (Or.inr rfl))
  have a_y_y2 : A y y2 = 1 := m_y_y2.2
  have a_y2_y : A y2 y = 1 := sy h m_y_y2.2
  have hu_y2 : A u y2 = 1 := m_y_y2.1
  have m_x1_x := (P1 x).mpr (Or.inl rfl)
  have m_x1_l1 := (P1 l1).mpr (Or.inr (Or.inl rfl))
  have a_x1_l1 : A x1 l1 = 1 := m_x1_l1.2
  have a_l1_x1 : A l1 x1 = 1 := sy h m_x1_l1.2
  have hu_l1 : A u l1 = 1 := m_x1_l1.1
  have m_x1_l2 := (P1 l2).mpr (Or.inr (Or.inr rfl))
  have a_x1_l2 : A x1 l2 = 1 := m_x1_l2.2
  have a_l2_x1 : A l2 x1 = 1 := sy h m_x1_l2.2
  have hu_l2 : A u l2 = 1 := m_x1_l2.1
  have m_x2_x := (P2 x).mpr (Or.inl rfl)
  have m_x2_l3 := (P2 l3).mpr (Or.inr (Or.inl rfl))
  have a_x2_l3 : A x2 l3 = 1 := m_x2_l3.2
  have a_l3_x2 : A l3 x2 = 1 := sy h m_x2_l3.2
  have hu_l3 : A u l3 = 1 := m_x2_l3.1
  have m_x2_l4 := (P2 l4).mpr (Or.inr (Or.inr rfl))
  have a_x2_l4 : A x2 l4 = 1 := m_x2_l4.2
  have a_l4_x2 : A l4 x2 = 1 := sy h m_x2_l4.2
  have hu_l4 : A u l4 = 1 := m_x2_l4.1
  have m_y1_y := (P3 y).mpr (Or.inl rfl)
  have m_y1_l5 := (P3 l5).mpr (Or.inr (Or.inl rfl))
  have a_y1_l5 : A y1 l5 = 1 := m_y1_l5.2
  have a_l5_y1 : A l5 y1 = 1 := sy h m_y1_l5.2
  have hu_l5 : A u l5 = 1 := m_y1_l5.1
  have m_y1_l6 := (P3 l6).mpr (Or.inr (Or.inr rfl))
  have a_y1_l6 : A y1 l6 = 1 := m_y1_l6.2
  have a_l6_y1 : A l6 y1 = 1 := sy h m_y1_l6.2
  have hu_l6 : A u l6 = 1 := m_y1_l6.1
  have m_y2_y := (P4 y).mpr (Or.inl rfl)
  have m_y2_l7 := (P4 l7).mpr (Or.inr (Or.inl rfl))
  have a_y2_l7 : A y2 l7 = 1 := m_y2_l7.2
  have a_l7_y2 : A l7 y2 = 1 := sy h m_y2_l7.2
  have hu_l7 : A u l7 = 1 := m_y2_l7.1
  have m_y2_l8 := (P4 l8).mpr (Or.inr (Or.inr rfl))
  have a_y2_l8 : A y2 l8 = 1 := m_y2_l8.2
  have a_l8_y2 : A l8 y2 = 1 := sy h m_y2_l8.2
  have hu_l8 : A u l8 = 1 := m_y2_l8.1
  have memK : ∀ v, v ∈ K ↔ v = x ∨ v = y ∨ v = x1 ∨ v = x2 ∨ v = y1 ∨ v = y2 ∨ v = l1 ∨ v = l2 ∨ v = l3 ∨ v = l4 ∨ v = l5 ∨ v = l6 ∨ v = l7 ∨ v = l8 := by
    intro v; rw [← hT]; simp
  have k_x : x ∈ K := (memK x).mpr (Or.inl rfl)
  have k_y : y ∈ K := (memK y).mpr (Or.inr (Or.inl rfl))
  have k_x1 : x1 ∈ K := (memK x1).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have k_x2 : x2 ∈ K := (memK x2).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have k_y1 : y1 ∈ K := (memK y1).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have k_y2 : y2 ∈ K := (memK y2).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have k_l1 : l1 ∈ K := (memK l1).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have k_l2 : l2 ∈ K := (memK l2).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have k_l3 : l3 ∈ K := (memK l3).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  have k_l4 : l4 ∈ K := (memK l4).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  have k_l5 : l5 ∈ K := (memK l5).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  have k_l6 : l6 ∈ K := (memK l6).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  have k_l7 : l7 ∈ K := (memK l7).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  have k_l8 : l8 ∈ K := (memK l8).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
  have nl_l1 : ∀ m, A u m = 1 → A l1 m = 1 → m = x1 ∨ m = l5 ∨ m = l6 ∨ m = l7 ∨ m = l8 := by
    intro m hum hlm
    rcases nb_l1 m hum hlm with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e))))
    · exact absurd (by rw [hT]; exact hcl l1 k_l1 m hum hlm) e
  have nl_l2 : ∀ m, A u m = 1 → A l2 m = 1 → m = x1 ∨ m = l5 ∨ m = l6 ∨ m = l7 ∨ m = l8 := by
    intro m hum hlm
    rcases nb_l2 m hum hlm with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e))))
    · exact absurd (by rw [hT]; exact hcl l2 k_l2 m hum hlm) e
  have nl_l3 : ∀ m, A u m = 1 → A l3 m = 1 → m = x2 ∨ m = l5 ∨ m = l6 ∨ m = l7 ∨ m = l8 := by
    intro m hum hlm
    rcases nb_l3 m hum hlm with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e))))
    · exact absurd (by rw [hT]; exact hcl l3 k_l3 m hum hlm) e
  have nl_l4 : ∀ m, A u m = 1 → A l4 m = 1 → m = x2 ∨ m = l5 ∨ m = l6 ∨ m = l7 ∨ m = l8 := by
    intro m hum hlm
    rcases nb_l4 m hum hlm with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e))))
    · exact absurd (by rw [hT]; exact hcl l4 k_l4 m hum hlm) e
  have nl_l5 : ∀ m, A u m = 1 → A l5 m = 1 → m = y1 ∨ m = l1 ∨ m = l2 ∨ m = l3 ∨ m = l4 := by
    intro m hum hlm
    rcases nb_l5 m hum hlm with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e))))
    · exact absurd (by rw [hT]; exact hcl l5 k_l5 m hum hlm) e
  have nl_l6 : ∀ m, A u m = 1 → A l6 m = 1 → m = y1 ∨ m = l1 ∨ m = l2 ∨ m = l3 ∨ m = l4 := by
    intro m hum hlm
    rcases nb_l6 m hum hlm with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e))))
    · exact absurd (by rw [hT]; exact hcl l6 k_l6 m hum hlm) e
  have nl_l7 : ∀ m, A u m = 1 → A l7 m = 1 → m = y2 ∨ m = l1 ∨ m = l2 ∨ m = l3 ∨ m = l4 := by
    intro m hum hlm
    rcases nb_l7 m hum hlm with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e))))
    · exact absurd (by rw [hT]; exact hcl l7 k_l7 m hum hlm) e
  have nl_l8 : ∀ m, A u m = 1 → A l8 m = 1 → m = y2 ∨ m = l1 ∨ m = l2 ∨ m = l3 ∨ m = l4 := by
    intro m hum hlm
    rcases nb_l8 m hum hlm with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (e))))
    · exact absurd (by rw [hT]; exact hcl l8 k_l8 m hum hlm) e
  have s_l1 := fun f => psum5 h (nl_l1) hu_x1 a_l1_x1 hu_l5 hu_l6 hu_l7 hu_l8 d_x1_l5 d_x1_l6 d_x1_l7 d_x1_l8 d_l5_l6 d_l5_l7 d_l5_l8 d_l6_l7 d_l6_l8 d_l7_l8 f
  have s_l2 := fun f => psum5 h (nl_l2) hu_x1 a_l2_x1 hu_l5 hu_l6 hu_l7 hu_l8 d_x1_l5 d_x1_l6 d_x1_l7 d_x1_l8 d_l5_l6 d_l5_l7 d_l5_l8 d_l6_l7 d_l6_l8 d_l7_l8 f
  have s_l3 := fun f => psum5 h (nl_l3) hu_x2 a_l3_x2 hu_l5 hu_l6 hu_l7 hu_l8 d_x2_l5 d_x2_l6 d_x2_l7 d_x2_l8 d_l5_l6 d_l5_l7 d_l5_l8 d_l6_l7 d_l6_l8 d_l7_l8 f
  have s_l4 := fun f => psum5 h (nl_l4) hu_x2 a_l4_x2 hu_l5 hu_l6 hu_l7 hu_l8 d_x2_l5 d_x2_l6 d_x2_l7 d_x2_l8 d_l5_l6 d_l5_l7 d_l5_l8 d_l6_l7 d_l6_l8 d_l7_l8 f
  have s_l5 := fun f => psum5 h (nl_l5) hu_y1 a_l5_y1 hu_l1 hu_l2 hu_l3 hu_l4 d_y1_l1 d_y1_l2 d_y1_l3 d_y1_l4 d_l1_l2 d_l1_l3 d_l1_l4 d_l2_l3 d_l2_l4 d_l3_l4 f
  have s_l6 := fun f => psum5 h (nl_l6) hu_y1 a_l6_y1 hu_l1 hu_l2 hu_l3 hu_l4 d_y1_l1 d_y1_l2 d_y1_l3 d_y1_l4 d_l1_l2 d_l1_l3 d_l1_l4 d_l2_l3 d_l2_l4 d_l3_l4 f
  have s_l7 := fun f => psum5 h (nl_l7) hu_y2 a_l7_y2 hu_l1 hu_l2 hu_l3 hu_l4 d_y2_l1 d_y2_l2 d_y2_l3 d_y2_l4 d_l1_l2 d_l1_l3 d_l1_l4 d_l2_l3 d_l2_l4 d_l3_l4 f
  have s_l8 := fun f => psum5 h (nl_l8) hu_y2 a_l8_y2 hu_l1 hu_l2 hu_l3 hu_l4 d_y2_l1 d_y2_l2 d_y2_l3 d_y2_l4 d_l1_l2 d_l1_l3 d_l1_l4 d_l2_l3 d_l2_l4 d_l3_l4 f
  have s_x := fun f => psum3 h Px d_y_x1 d_y_x2 d_x1_x2 f
  have s_y := fun f => psum3 h Py d_x_y1 d_x_y2 d_y1_y2 f
  have s_x1 := fun f => psum3 h P1 d_x_l1 d_x_l2 d_l1_l2 f
  have s_x2 := fun f => psum3 h P2 d_x_l3 d_x_l4 d_l3_l4 f
  have s_y1 := fun f => psum3 h P3 d_y_l5 d_y_l6 d_l5_l6 f
  have s_y2 := fun f => psum3 h P4 d_y_l7 d_y_l8 d_l7_l8 f
  have r_l1 : A l1 l5 + A l1 l6 + A l1 l7 + A l1 l8 = 2 := by
    have c := hcub l1 k_l1; rw [common_eq h, s_l1] at c; linarith
  have r_l2 : A l2 l5 + A l2 l6 + A l2 l7 + A l2 l8 = 2 := by
    have c := hcub l2 k_l2; rw [common_eq h, s_l2] at c; linarith
  have r_l3 : A l3 l5 + A l3 l6 + A l3 l7 + A l3 l8 = 2 := by
    have c := hcub l3 k_l3; rw [common_eq h, s_l3] at c; linarith
  have r_l4 : A l4 l5 + A l4 l6 + A l4 l7 + A l4 l8 = 2 := by
    have c := hcub l4 k_l4; rw [common_eq h, s_l4] at c; linarith
  have r_l5 : A l5 l1 + A l5 l2 + A l5 l3 + A l5 l4 = 2 := by
    have c := hcub l5 k_l5; rw [common_eq h, s_l5] at c; linarith
  have r_l6 : A l6 l1 + A l6 l2 + A l6 l3 + A l6 l4 = 2 := by
    have c := hcub l6 k_l6; rw [common_eq h, s_l6] at c; linarith
  have r_l7 : A l7 l1 + A l7 l2 + A l7 l3 + A l7 l4 = 2 := by
    have c := hcub l7 k_l7; rw [common_eq h, s_l7] at c; linarith
  have r_l8 : A l8 l1 + A l8 l2 + A l8 l3 + A l8 l4 = 2 := by
    have c := hcub l8 k_l8; rw [common_eq h, s_l8] at c; linarith
  have sw_l5_l1 : A l5 l1 = A l1 l5 := h.symm _ _
  have sw_l5_l2 : A l5 l2 = A l2 l5 := h.symm _ _
  have sw_l5_l3 : A l5 l3 = A l3 l5 := h.symm _ _
  have sw_l5_l4 : A l5 l4 = A l4 l5 := h.symm _ _
  have sw_l6_l1 : A l6 l1 = A l1 l6 := h.symm _ _
  have sw_l6_l2 : A l6 l2 = A l2 l6 := h.symm _ _
  have sw_l6_l3 : A l6 l3 = A l3 l6 := h.symm _ _
  have sw_l6_l4 : A l6 l4 = A l4 l6 := h.symm _ _
  have sw_l7_l1 : A l7 l1 = A l1 l7 := h.symm _ _
  have sw_l7_l2 : A l7 l2 = A l2 l7 := h.symm _ _
  have sw_l7_l3 : A l7 l3 = A l3 l7 := h.symm _ _
  have sw_l7_l4 : A l7 l4 = A l4 l7 := h.symm _ _
  have sw_l8_l1 : A l8 l1 = A l1 l8 := h.symm _ _
  have sw_l8_l2 : A l8 l2 = A l2 l8 := h.symm _ _
  have sw_l8_l3 : A l8 l3 = A l3 l8 := h.symm _ _
  have sw_l8_l4 : A l8 l4 = A l4 l8 := h.symm _ _
  have zK : A w x + A w y + A w x1 + A w x2 + A w y1 + A w y2 + A w l1 + A w l2 + A w l3 + A w l4 + A w l5 + A w l6 + A w l7 + A w l8 = 6 := by
    rw [← hz, ← hT, List.sum_toFinset _ nd']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have z0_x := Ann h w x
  have zb_x := h.binary w x
  have z0_y := Ann h w y
  have zb_y := h.binary w y
  have z0_x1 := Ann h w x1
  have zb_x1 := h.binary w x1
  have z0_x2 := Ann h w x2
  have zb_x2 := h.binary w x2
  have z0_y1 := Ann h w y1
  have zb_y1 := h.binary w y1
  have z0_y2 := Ann h w y2
  have zb_y2 := h.binary w y2
  have z0_l1 := Ann h w l1
  have zb_l1 := h.binary w l1
  have z0_l2 := Ann h w l2
  have zb_l2 := h.binary w l2
  have z0_l3 := Ann h w l3
  have zb_l3 := h.binary w l3
  have z0_l4 := Ann h w l4
  have zb_l4 := h.binary w l4
  have z0_l5 := Ann h w l5
  have zb_l5 := h.binary w l5
  have z0_l6 := Ann h w l6
  have zb_l6 := h.binary w l6
  have z0_l7 := Ann h w l7
  have zb_l7 := h.binary w l7
  have z0_l8 := Ann h w l8
  have zb_l8 := h.binary w l8
  have p_l1_l5 : A l1 l5 * (A w y1 + A w l5 + A w l1 + A w x1) ≤ A l1 l5 := by
    rcases h.binary l1 l5 with e | e
    · rw [e]; simp
    · have := cy_l1_l5 e; rw [e]; linarith
  have t_l1_l5 : A l1 l5 * A w l1 * A w l5 = 0 := by
    rcases h.binary l1 l5 with e | e
    · rw [e]; ring
    · have c := cy_l1_l5 e
      rcases zb_l1 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l5 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x1, z0_y1]
  have p_l1_l6 : A l1 l6 * (A w y1 + A w l6 + A w l1 + A w x1) ≤ A l1 l6 := by
    rcases h.binary l1 l6 with e | e
    · rw [e]; simp
    · have := cy_l1_l6 e; rw [e]; linarith
  have t_l1_l6 : A l1 l6 * A w l1 * A w l6 = 0 := by
    rcases h.binary l1 l6 with e | e
    · rw [e]; ring
    · have c := cy_l1_l6 e
      rcases zb_l1 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l6 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x1, z0_y1]
  have p_l1_l7 : A l1 l7 * (A w y2 + A w l7 + A w l1 + A w x1) ≤ A l1 l7 := by
    rcases h.binary l1 l7 with e | e
    · rw [e]; simp
    · have := cy_l1_l7 e; rw [e]; linarith
  have t_l1_l7 : A l1 l7 * A w l1 * A w l7 = 0 := by
    rcases h.binary l1 l7 with e | e
    · rw [e]; ring
    · have c := cy_l1_l7 e
      rcases zb_l1 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l7 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x1, z0_y2]
  have p_l1_l8 : A l1 l8 * (A w y2 + A w l8 + A w l1 + A w x1) ≤ A l1 l8 := by
    rcases h.binary l1 l8 with e | e
    · rw [e]; simp
    · have := cy_l1_l8 e; rw [e]; linarith
  have t_l1_l8 : A l1 l8 * A w l1 * A w l8 = 0 := by
    rcases h.binary l1 l8 with e | e
    · rw [e]; ring
    · have c := cy_l1_l8 e
      rcases zb_l1 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l8 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x1, z0_y2]
  have p_l2_l5 : A l2 l5 * (A w y1 + A w l5 + A w l2 + A w x1) ≤ A l2 l5 := by
    rcases h.binary l2 l5 with e | e
    · rw [e]; simp
    · have := cy_l2_l5 e; rw [e]; linarith
  have t_l2_l5 : A l2 l5 * A w l2 * A w l5 = 0 := by
    rcases h.binary l2 l5 with e | e
    · rw [e]; ring
    · have c := cy_l2_l5 e
      rcases zb_l2 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l5 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x1, z0_y1]
  have p_l2_l6 : A l2 l6 * (A w y1 + A w l6 + A w l2 + A w x1) ≤ A l2 l6 := by
    rcases h.binary l2 l6 with e | e
    · rw [e]; simp
    · have := cy_l2_l6 e; rw [e]; linarith
  have t_l2_l6 : A l2 l6 * A w l2 * A w l6 = 0 := by
    rcases h.binary l2 l6 with e | e
    · rw [e]; ring
    · have c := cy_l2_l6 e
      rcases zb_l2 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l6 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x1, z0_y1]
  have p_l2_l7 : A l2 l7 * (A w y2 + A w l7 + A w l2 + A w x1) ≤ A l2 l7 := by
    rcases h.binary l2 l7 with e | e
    · rw [e]; simp
    · have := cy_l2_l7 e; rw [e]; linarith
  have t_l2_l7 : A l2 l7 * A w l2 * A w l7 = 0 := by
    rcases h.binary l2 l7 with e | e
    · rw [e]; ring
    · have c := cy_l2_l7 e
      rcases zb_l2 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l7 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x1, z0_y2]
  have p_l2_l8 : A l2 l8 * (A w y2 + A w l8 + A w l2 + A w x1) ≤ A l2 l8 := by
    rcases h.binary l2 l8 with e | e
    · rw [e]; simp
    · have := cy_l2_l8 e; rw [e]; linarith
  have t_l2_l8 : A l2 l8 * A w l2 * A w l8 = 0 := by
    rcases h.binary l2 l8 with e | e
    · rw [e]; ring
    · have c := cy_l2_l8 e
      rcases zb_l2 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l8 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x1, z0_y2]
  have p_l3_l5 : A l3 l5 * (A w y1 + A w l5 + A w l3 + A w x2) ≤ A l3 l5 := by
    rcases h.binary l3 l5 with e | e
    · rw [e]; simp
    · have := cy_l3_l5 e; rw [e]; linarith
  have t_l3_l5 : A l3 l5 * A w l3 * A w l5 = 0 := by
    rcases h.binary l3 l5 with e | e
    · rw [e]; ring
    · have c := cy_l3_l5 e
      rcases zb_l3 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l5 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x2, z0_y1]
  have p_l3_l6 : A l3 l6 * (A w y1 + A w l6 + A w l3 + A w x2) ≤ A l3 l6 := by
    rcases h.binary l3 l6 with e | e
    · rw [e]; simp
    · have := cy_l3_l6 e; rw [e]; linarith
  have t_l3_l6 : A l3 l6 * A w l3 * A w l6 = 0 := by
    rcases h.binary l3 l6 with e | e
    · rw [e]; ring
    · have c := cy_l3_l6 e
      rcases zb_l3 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l6 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x2, z0_y1]
  have p_l3_l7 : A l3 l7 * (A w y2 + A w l7 + A w l3 + A w x2) ≤ A l3 l7 := by
    rcases h.binary l3 l7 with e | e
    · rw [e]; simp
    · have := cy_l3_l7 e; rw [e]; linarith
  have t_l3_l7 : A l3 l7 * A w l3 * A w l7 = 0 := by
    rcases h.binary l3 l7 with e | e
    · rw [e]; ring
    · have c := cy_l3_l7 e
      rcases zb_l3 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l7 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x2, z0_y2]
  have p_l3_l8 : A l3 l8 * (A w y2 + A w l8 + A w l3 + A w x2) ≤ A l3 l8 := by
    rcases h.binary l3 l8 with e | e
    · rw [e]; simp
    · have := cy_l3_l8 e; rw [e]; linarith
  have t_l3_l8 : A l3 l8 * A w l3 * A w l8 = 0 := by
    rcases h.binary l3 l8 with e | e
    · rw [e]; ring
    · have c := cy_l3_l8 e
      rcases zb_l3 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l8 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x2, z0_y2]
  have p_l4_l5 : A l4 l5 * (A w y1 + A w l5 + A w l4 + A w x2) ≤ A l4 l5 := by
    rcases h.binary l4 l5 with e | e
    · rw [e]; simp
    · have := cy_l4_l5 e; rw [e]; linarith
  have t_l4_l5 : A l4 l5 * A w l4 * A w l5 = 0 := by
    rcases h.binary l4 l5 with e | e
    · rw [e]; ring
    · have c := cy_l4_l5 e
      rcases zb_l4 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l5 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x2, z0_y1]
  have p_l4_l6 : A l4 l6 * (A w y1 + A w l6 + A w l4 + A w x2) ≤ A l4 l6 := by
    rcases h.binary l4 l6 with e | e
    · rw [e]; simp
    · have := cy_l4_l6 e; rw [e]; linarith
  have t_l4_l6 : A l4 l6 * A w l4 * A w l6 = 0 := by
    rcases h.binary l4 l6 with e | e
    · rw [e]; ring
    · have c := cy_l4_l6 e
      rcases zb_l4 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l6 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x2, z0_y1]
  have p_l4_l7 : A l4 l7 * (A w y2 + A w l7 + A w l4 + A w x2) ≤ A l4 l7 := by
    rcases h.binary l4 l7 with e | e
    · rw [e]; simp
    · have := cy_l4_l7 e; rw [e]; linarith
  have t_l4_l7 : A l4 l7 * A w l4 * A w l7 = 0 := by
    rcases h.binary l4 l7 with e | e
    · rw [e]; ring
    · have c := cy_l4_l7 e
      rcases zb_l4 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l7 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x2, z0_y2]
  have p_l4_l8 : A l4 l8 * (A w y2 + A w l8 + A w l4 + A w x2) ≤ A l4 l8 := by
    rcases h.binary l4 l8 with e | e
    · rw [e]; simp
    · have := cy_l4_l8 e; rw [e]; linarith
  have t_l4_l8 : A l4 l8 * A w l4 * A w l8 = 0 := by
    rcases h.binary l4 l8 with e | e
    · rw [e]; ring
    · have c := cy_l4_l8 e
      rcases zb_l4 with e1 | e1
      · rw [e1]; ring
      · rcases zb_l8 with e2 | e2
        · rw [e2]; ring
        · exfalso; rw [e1, e2, hwx, hwy] at c; linarith [z0_x2, z0_y2]
  have key : A l1 l5 * (A w y1 + A w l5 + A w l1 + A w x1) + A l1 l6 * (A w y1 + A w l6 + A w l1 + A w x1) + A l1 l7 * (A w y2 + A w l7 + A w l1 + A w x1) + A l1 l8 * (A w y2 + A w l8 + A w l1 + A w x1) + A l2 l5 * (A w y1 + A w l5 + A w l2 + A w x1) + A l2 l6 * (A w y1 + A w l6 + A w l2 + A w x1) + A l2 l7 * (A w y2 + A w l7 + A w l2 + A w x1) + A l2 l8 * (A w y2 + A w l8 + A w l2 + A w x1) + A l3 l5 * (A w y1 + A w l5 + A w l3 + A w x2) + A l3 l6 * (A w y1 + A w l6 + A w l3 + A w x2) + A l3 l7 * (A w y2 + A w l7 + A w l3 + A w x2) + A l3 l8 * (A w y2 + A w l8 + A w l3 + A w x2) + A l4 l5 * (A w y1 + A w l5 + A w l4 + A w x2) + A l4 l6 * (A w y1 + A w l6 + A w l4 + A w x2) + A l4 l7 * (A w y2 + A w l7 + A w l4 + A w x2) + A l4 l8 * (A w y2 + A w l8 + A w l4 + A w x2) = 2 * (A w l1 + A w l2 + A w l3 + A w l4 + A w l5 + A w l6 + A w l7 + A w l8) + 4 * (A w x1 + A w x2 + A w y1 + A w y2) := by
    simp only [sw_l5_l1, sw_l5_l2, sw_l5_l3, sw_l5_l4, sw_l6_l1, sw_l6_l2, sw_l6_l3, sw_l6_l4, sw_l7_l1, sw_l7_l2, sw_l7_l3, sw_l7_l4, sw_l8_l1, sw_l8_l2, sw_l8_l3, sw_l8_l4] at r_l5 r_l6 r_l7 r_l8
    linear_combination (A w l1 + A w x1) * r_l1 + (A w l2 + A w x1) * r_l2 + (A w l3 + A w x2) * r_l3 + (A w l4 + A w x2) * r_l4 + (A w l5 + A w y1) * r_l5 + (A w l6 + A w y1) * r_l6 + (A w l7 + A w y2) * r_l7 + (A w l8 + A w y2) * r_l8
  have D1 : A w x1 + A w x2 + A w y1 + A w y2 = 0 := by
    have hsum : A l1 l5 * (A w y1 + A w l5 + A w l1 + A w x1) + A l1 l6 * (A w y1 + A w l6 + A w l1 + A w x1) + A l1 l7 * (A w y2 + A w l7 + A w l1 + A w x1) + A l1 l8 * (A w y2 + A w l8 + A w l1 + A w x1) + A l2 l5 * (A w y1 + A w l5 + A w l2 + A w x1) + A l2 l6 * (A w y1 + A w l6 + A w l2 + A w x1) + A l2 l7 * (A w y2 + A w l7 + A w l2 + A w x1) + A l2 l8 * (A w y2 + A w l8 + A w l2 + A w x1) + A l3 l5 * (A w y1 + A w l5 + A w l3 + A w x2) + A l3 l6 * (A w y1 + A w l6 + A w l3 + A w x2) + A l3 l7 * (A w y2 + A w l7 + A w l3 + A w x2) + A l3 l8 * (A w y2 + A w l8 + A w l3 + A w x2) + A l4 l5 * (A w y1 + A w l5 + A w l4 + A w x2) + A l4 l6 * (A w y1 + A w l6 + A w l4 + A w x2) + A l4 l7 * (A w y2 + A w l7 + A w l4 + A w x2) + A l4 l8 * (A w y2 + A w l8 + A w l4 + A w x2) ≤ A l1 l5 + A l1 l6 + A l1 l7 + A l1 l8 + A l2 l5 + A l2 l6 + A l2 l7 + A l2 l8 + A l3 l5 + A l3 l6 + A l3 l7 + A l3 l8 + A l4 l5 + A l4 l6 + A l4 l7 + A l4 l8 := by linarith [p_l1_l5, p_l1_l6, p_l1_l7, p_l1_l8, p_l2_l5, p_l2_l6, p_l2_l7, p_l2_l8, p_l3_l5, p_l3_l6, p_l3_l7, p_l3_l8, p_l4_l5, p_l4_l6, p_l4_l7, p_l4_l8]
    have hX : A l1 l5 + A l1 l6 + A l1 l7 + A l1 l8 + A l2 l5 + A l2 l6 + A l2 l7 + A l2 l8 + A l3 l5 + A l3 l6 + A l3 l7 + A l3 l8 + A l4 l5 + A l4 l6 + A l4 l7 + A l4 l8 = 8 := by linarith [r_l1, r_l2, r_l3, r_l4]
    linarith
  have e_x1 : A w x1 = 0 := by linarith
  have e_x2 : A w x2 = 0 := by linarith
  have e_y1 : A w y1 = 0 := by linarith
  have e_y2 : A w y2 = 0 := by linarith
  have hE : ∑ a ∈ K, ∑ b ∈ K, A a b * (A w a * A w b) = ∑ a ∈ K, A w a * ∑ m, A u m * A a m * A w m := by
    apply sum_congr rfl; intro a ha; rw [← inner a ha, mul_sum]; apply sum_congr rfl; intro b _; ring
  rw [hE, ← hT, List.sum_toFinset _ nd']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [s_x (A w), s_y (A w), s_x1 (A w), s_x2 (A w), s_y1 (A w), s_y2 (A w), s_l1 (A w), s_l2 (A w), s_l3 (A w), s_l4 (A w), s_l5 (A w), s_l6 (A w), s_l7 (A w), s_l8 (A w)]
  simp only [sw_l5_l1, sw_l5_l2, sw_l5_l3, sw_l5_l4, sw_l6_l1, sw_l6_l2, sw_l6_l3, sw_l6_l4, sw_l7_l1, sw_l7_l2, sw_l7_l3, sw_l7_l4, sw_l8_l1, sw_l8_l2, sw_l8_l3, sw_l8_l4]
  simp only [e_x1, e_x2, e_y1, e_y2, hwx, hwy]
  linarith [t_l1_l5, t_l1_l6, t_l1_l7, t_l1_l8, t_l2_l5, t_l2_l6, t_l2_l7, t_l2_l8, t_l3_l5, t_l3_l6, t_l3_l7, t_l3_l8, t_l4_l5, t_l4_l6, t_l4_l7, t_l4_l8]

/-- A double tree inside a closed cubic `K` of fourteen vertices: `T = K`. -/
theorem mkDTK {u a b : Fin 45} {K : Finset (Fin 45)} (hKu : ∀ v ∈ K, A u v = 1)
    (hcub : ∀ v ∈ K, common A u v = 3) (hcl : ∀ v ∈ K, ∀ m, A u m = 1 → A v m = 1 → m ∈ K) (hK14 : K.card = 14)
    (ha : a ∈ K) (hb : b ∈ K) (hab : A a b = 1) : ∃ D : DT A u, D.x = a ∧ D.y = b ∧ D.T = K := by
  obtain ⟨D, hDx, hDy⟩ := mkDT h hab (hKu a ha) (hKu b hb) (fun v huv hv => by
    apply hcub
    rcases hv with rfl | rfl | hv | hv
    · exact ha
    · exact hb
    · exact hcl a ha v huv hv
    · exact hcl b hb v huv hv)
  refine ⟨D, hDx, hDy, ?_⟩
  have kx : D.x ∈ K := hDx ▸ ha
  have ky : D.y ∈ K := hDy ▸ hb
  have st : ∀ {v m : Fin 45}, v ∈ K → (A u m = 1 ∧ A v m = 1) → m ∈ K := fun hv hm => hcl _ hv _ hm.1 hm.2
  have kx1 := st kx ((D.Px D.x1).mpr (Or.inr (Or.inl rfl)))
  have kx2 := st kx ((D.Px D.x2).mpr (Or.inr (Or.inr rfl)))
  have ky1 := st ky ((D.Py D.y1).mpr (Or.inr (Or.inl rfl)))
  have ky2 := st ky ((D.Py D.y2).mpr (Or.inr (Or.inr rfl)))
  have k1 := st kx1 ((D.P1 D.l1).mpr (Or.inr (Or.inl rfl)))
  have k2 := st kx1 ((D.P1 D.l2).mpr (Or.inr (Or.inr rfl)))
  have k3 := st kx2 ((D.P2 D.l3).mpr (Or.inr (Or.inl rfl)))
  have k4 := st kx2 ((D.P2 D.l4).mpr (Or.inr (Or.inr rfl)))
  have k5 := st ky1 ((D.P3 D.l5).mpr (Or.inr (Or.inl rfl)))
  have k6 := st ky1 ((D.P3 D.l6).mpr (Or.inr (Or.inr rfl)))
  have k7 := st ky2 ((D.P4 D.l7).mpr (Or.inr (Or.inl rfl)))
  have k8 := st ky2 ((D.P4 D.l8).mpr (Or.inr (Or.inr rfl)))
  have sub : D.T ⊆ K := by
    intro m hm
    rw [D.mem_T] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact eq_of_subset_of_card_le sub (by rw [hK14, D.card h])

/-- Every edge of a closed cubic `K` of fourteen vertices is tight: it lies on a 6-cycle. -/
theorem tight {u : Fin 45} {K : Finset (Fin 45)} (hKu : ∀ v ∈ K, A u v = 1)
    (hcub : ∀ v ∈ K, common A u v = 3) (hcl : ∀ v ∈ K, ∀ m, A u m = 1 → A v m = 1 → m ∈ K) (hK14 : K.card = 14)
    {a b : Fin 45} (ha : a ∈ K) (hb : b ∈ K) (hab : A a b = 1) : common A a b = 3 := by
  obtain ⟨D, hDx, hDy, hT⟩ := mkDTK h hKu hcub hcl hK14 ha hb hab
  rw [← hDx, ← hDy]
  by_contra hne
  have k1 : D.l1 ∈ K := by rw [← hT, D.mem_T]; tauto
  have c3 := hcub D.l1 k1
  have one : ∀ m, A u m = 1 ∧ A D.l1 m = 1 ↔ m ∈ ({D.x1} : Finset (Fin 45)) := by
    intro m
    rw [mem_singleton]
    constructor
    · rintro ⟨hum, hlm⟩
      rcases D.nb_l1 h hum hlm with e | e | e | e | e | e
      · exact e
      · subst e; exact absurd (D.cyc_l1_l5 h hlm).1 hne
      · subst e; exact absurd (D.cyc_l1_l6 h hlm).1 hne
      · subst e; exact absurd (D.cyc_l1_l7 h hlm).1 hne
      · subst e; exact absurd (D.cyc_l1_l8 h hlm).1 hne
      · exact absurd (by rw [hT]; exact hcl _ k1 m hum hlm) e
    · rintro rfl
      exact ⟨((D.Px D.x1).mpr (Or.inr (Or.inl rfl))).1, sy h ((D.P1 D.l1).mpr (Or.inr (Or.inl rfl))).2⟩
  rw [common_eq h, psum h one, sum_singleton] at c3
  norm_num at c3

end

end LeapsInBounds.Proofs.BookRamseyRow4.C19
