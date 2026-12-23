module

public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Pages

@[expose] public section

/-!
# The row `m = 4`: Tight

Tight cubic vertices: their pages lie on the same side. Notation: a root `u` of maximum degree `k`, `H` the red graph on `N(u)`, `q_x = c_ux`, `a_x = k - d_x`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {b : ℤ} {n : ℤ}

/-- Same-membership rule: at a tight cubic edge `ux` with pages `y, z` blue to each other, a vertex
`w ∉ N[u]` adjacent to `x` is not adjacent to both `y` and `z`. -/
theorem tight_same_in (h : Avoiding 3 (n - 1) A) {u x y z w : Fin N} (hux : A u x = 1) (huy : A u y = 1)
    (huz : A u z = 1) (hxy : A x y = 1) (hxz : A x z = 1) (hyz : A y z = 0) (hne : y ≠ z)
    (hq : cX A u x = 3) (ht : deg A u + deg A x = n + 14) (hwu : w ≠ u) (huw : A u w = 0) (hxw : A x w = 1) :
    A y w = 0 ∨ A z w = 0 := by
  obtain ⟨-, -, -, -, -, -, -, r0, -⟩ := tight_pair h hux huy huz hxy hxz hyz hne hq ht
  have hwx : w ≠ x := by rintro rfl; rw [hux] at huw; norm_num at huw
  have := rhoS_ge h hux huy huz hxy hxz w hwu hwx
  rw [r0, huw, hxw] at this
  rcases h.binary y w with a | a
  · exact Or.inl a
  rcases h.binary z w with c | c
  · exact Or.inr c
  rw [a, c] at this; norm_num at this

/-- Same-membership rule: at a tight cubic edge `ux` with pages `y, z` blue to each other, a vertex
`w ∉ N[u]` not adjacent to `x` is adjacent to `y` or `z`. -/
theorem tight_same_out (h : Avoiding 3 (n - 1) A) {u x y z w : Fin N} (hux : A u x = 1) (huy : A u y = 1)
    (huz : A u z = 1) (hxy : A x y = 1) (hxz : A x z = 1) (hyz : A y z = 0) (hne : y ≠ z)
    (hq : cX A u x = 3) (ht : deg A u + deg A x = n + 14) (huw : A u w = 0) (hxw : A x w = 0) :
    A y w = 1 ∨ A z w = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, s0⟩ := tight_pair h hux huy huz hxy hxz hyz hne hq ht
  have : (1 - A u w) * (1 - A x w) * (1 - A y w) * (1 - A z w) ≤ sigS A u x y z := by
    unfold sigS
    exact single_le_sum (f := fun v => (1 - A u v) * (1 - A x v) * (1 - A y v) * (1 - A z v))
      (fun v _ => by
        rcases h.binary u v with a | a <;> rcases h.binary x v with c | c <;> rcases h.binary y v with d | d <;>
          rcases h.binary z v with e | e <;> rw [a, c, d, e] <;> norm_num) (mem_univ w)
  rw [s0, huw, hxw] at this
  rcases h.binary y w with a | a
  · rcases h.binary z w with c | c
    · rw [a, c] at this; norm_num at this
    · exact Or.inr c
  · exact Or.inl a

end LeapsInBounds.Proofs.BookRamseyRow4
