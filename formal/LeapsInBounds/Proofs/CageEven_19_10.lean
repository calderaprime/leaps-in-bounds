module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(19, 10) ≥ M + 14 = 222316`

A graph of this kind with at most `M + 13` vertices, `M = 222302`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 12 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(6725, 7027), (46973, 47275)]
private theorem hw1 : winOK 19 5 6 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000, [1, 0], [760566407819, -11735908567, 465850589, 39487886, 463869], [-56805, 0]⟩
private theorem hp1_0 : posOK 19 5 6 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000, [-1, 0], [-7587574524, 118362337, -4602944, -391791, -4476], [595, 23]⟩
private theorem hp1_1 : posOK 19 5 6 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 19 5 6 [0, 1, 2, 3, 4, 5, 6] c1_0 c1_1 = true := by decide +kernel

/-- `n(19, 10) ≥ 222316`. -/
public theorem lower_19_10 : Cage.LowerBound 19 10 222316 :=
  lower_of_no_evenExcess 19 5 12 222316 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 7, e ∈ [0, 1, 2, 3, 4, 5, 6] := by decide +kernel
    have he := key eps (by omega)
    exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h

end LeapsInBounds.Proofs.CageEven
