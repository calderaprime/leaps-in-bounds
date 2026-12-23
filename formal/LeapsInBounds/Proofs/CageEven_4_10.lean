module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(4, 10) ≥ M + 4 = 246`

A graph of this kind with at most `M + 3` vertices, `M = 242`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 2 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(999998, 1298439), (7701561, 8000002)]
private theorem hw1 : winOK 4 5 1 1000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000, [1, 0], [6766, -647, 193, 75, 2], [-3, 1]⟩
private theorem hp1_0 : posOK 4 5 1 1000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000, [-1, 0], [-6745, 647, -193, -75, -2], [5, 1]⟩
private theorem hp1_1 : posOK 4 5 1 1000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 4 5 1 [0, 1] c1_0 c1_1 = true := by decide +kernel

/-- `n(4, 10) ≥ 246`. -/
public theorem lower_4_10 : Cage.LowerBound 4 10 246 :=
  lower_of_no_evenExcess 4 5 2 246 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 2, e ∈ [0, 1] := by decide +kernel
    have he := key eps (by omega)
    exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h

end LeapsInBounds.Proofs.CageEven
