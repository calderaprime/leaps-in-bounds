module

public import LeapsInBounds.Proofs.BookRamseyRow4.Tables
public import LeapsInBounds.Proofs.BookRamseyRow4.Bridge20
public import LeapsInBounds.Proofs.BookRamseyRow4.Case14
public import LeapsInBounds.Proofs.BookRamseyRow4.Case16

@[expose] public section

/-!
# `R(B_4, B_20) ≤ 47`

Let `u` have maximum red degree `k` in a colouring of `K_47` with no red `B_4` and no blue `B_20`. The Goodman budget
and the maximum-degree screen leave `k = 17` (`retained20`). That degree is excluded by the local
analysis at `u` (`no_max17`): the five words of exceptional local vertices (`Bridge20.components17`), then masks
at a good edge exclude the Heawood, 15-vertex and 16-vertex components.

-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

section K17

variable {A : Fin 47 → Fin 47 → ℤ} (h : Avoiding 3 (20 - 1) A) (u : Fin 47)
  (hmax : ∀ v, deg A v ≤ deg A u) (hk : deg A u = 17)
include h hmax hk

/-- **14 good vertices**: they form the Heawood graph, every mask has at least 7 vertices on it, and
`14·13 = 182 < 29·7 = 203`. -/
theorem case14 (C : Finset (Fin 47)) (hC : C.card = 14) (hG : GoodComp A u C) : False :=
  comp14_false h u hmax hk C hC hG

/-- **15 vertices, `v0` of two neighbours**: the depth-three tree at `v0`, the 8-cycle on its leaves, and
alternation along the cross path at the good edge 7–11 leave a sibling pair missing the mask. -/
theorem case15 (C : Finset (Fin 47)) (v0 : Fin 47) (hC : C.card = 15) (hG : Comp15 A u C v0) : False :=
  comp15_false h u hmax hk C v0 hC hG

/-- **16 good vertices**: at every page outside `N[u]` twice the edges of `C` inside the mask are at most
`6t − 40`, `t` the mask size on `C`; summed over the 29 pages this allows 88, but the edges give 96. -/
theorem case16 (C : Finset (Fin 47)) (hC : C.card = 16) (hG : GoodComp A u C) : False :=
  comp16_false h u hmax hk C hC hG

/-- **The case `k = 17`**: no valid colouring of `K_47` for `(4, 20)` has maximum red degree 17. -/
theorem no_max17 : False := by
  rcases Bridge20.components17 h u hmax hk with ⟨C, hC, hG⟩ | ⟨C, v0, hC, hG⟩ | ⟨C, hC, hG⟩
  · exact case14 h u hmax hk C hC hG
  · exact case15 h u hmax hk C v0 hC hG
  · exact case16 h u hmax hk C hC hG

end K17

theorem book_ramsey_4_20_upper : LeapsInBounds.BookRamsey.UpperBound 4 20 47 := by
  refine upperBound_of_no_avoiding (r := 3) (b := 19) (by norm_num) (by norm_num) ?_
  intro A h
  obtain ⟨u, hmax, hk⟩ := retained20 (A := A) (by simpa using h)
  exact no_max17 (by simpa using h) u hmax hk

end LeapsInBounds.Proofs.BookRamseyRow4
