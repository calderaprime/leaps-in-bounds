module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(17, 10) ≥ M + 6 = 139816`

A graph of this kind with at most `M + 5` vertices, `M = 139810`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 4 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(6054, 6169), (41831, 41946)]
private theorem hw1 : winOK 17 5 2 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000, [1, 0], [757320359582, -13246814729, 588685528, 55855439, 716555], [-102359, 0]⟩
private theorem hp1_0 : posOK 17 5 2 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000, [-1, 0], [-75702411644, 1326531177, -58753469, -5578344, -71232], [10707, 476]⟩
private theorem hp1_1 : posOK 17 5 2 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 17 5 2 [0, 1, 2] c1_0 c1_1 = true := by decide +kernel

/-- `n(17, 10) ≥ 139816`. -/
public theorem lower_17_10 : Cage.LowerBound 17 10 139816 :=
  lower_of_no_evenExcess 17 5 4 139816 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 3, e ∈ [0, 1, 2] := by decide +kernel
    have he := key eps (by omega)
    exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h

end LeapsInBounds.Proofs.CageEven
