module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
import Mathlib.Tactic

/-!
# From an upper bound back to the defects

A graph with `Reg G d k e` has maximum degree `d` and diameter at most `k`
(`Reg.hasDegreeDiameter`), so a bound `N(d, k) ≤ N` excludes the defects `e < M(d, k) - N`
(`Reg.false_of_upper`). This lets a new cell start from the bound of an earlier one.
-/

public section

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Reg.hasDegreeDiameter {d k e : ℕ} (h : Reg G d k e) :
    DegreeDiameter.HasDegreeDiameter G d k := by
  refine ⟨fun v => ?_, fun u v => ?_⟩
  · exact (ncard_neighborSet_eq_degree v).trans_le (h.regular.degree_eq v).le
  · obtain ⟨p, hp⟩ := h.conn.exists_walk_length_eq_dist u v
    exact ⟨p, by rw [hp]; exact h.diam u v⟩

/-- An upper bound `N` excludes the defects below `M(d, k) - N`. -/
lemma Reg.false_of_upper {d k e N m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    (h : Reg G d k e) (hup : DegreeDiameter.UpperBound d k N) (hlt : N + e < moore d k) :
    False := by
  have h1 := hup m G h.hasDegreeDiameter
  have h2 := h.card
  rw [Fintype.card_fin] at h2
  omega

end LeapsInBounds.Proofs.RegularWindow
