module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(11, 10) ≥ M + 10 = 22232`

A graph of this kind with at most `M + 9` vertices, `M = 22222`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 8 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(36420, 40002), (259998, 263580)]
private theorem hw1 : winOK 11 5 4 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000, [1, 0], [747367079, -20807590, 1568248, 227954, 4456], [-1073, 0]⟩
private theorem hp1_0 : posOK 11 5 4 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000, [-1, 0], [-7440374628, 211384069, -15355251, -2246746, -41565], [11612, 794]⟩
private theorem hp1_1 : posOK 11 5 4 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 11 5 4 [0, 1, 2, 3, 4] c1_0 c1_1 = true := by decide +kernel

/-- `n(11, 10) ≥ 22232`. -/
public theorem lower_11_10 : Cage.LowerBound 11 10 22232 :=
  lower_of_no_evenExcess 11 5 8 22232 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 5, e ∈ [0, 1, 2, 3, 4] := by decide +kernel
    have he := key eps (by omega)
    exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h

end LeapsInBounds.Proofs.CageEven
