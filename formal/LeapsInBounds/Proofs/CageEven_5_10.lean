module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(5, 10) ≥ M + 8 = 690`

A graph of this kind with at most `M + 7` vertices, `M = 682`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 6 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(12041683, 18768945), (101231055, 107958317)]
private theorem hw1 : winOK 5 5 3 10000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000, [1, 0], [7088614, -477889, 111151, 34536, 1276], [-1049, 0]⟩
private theorem hp1_0 : posOK 5 5 3 10000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000, [-1, 0], [-696130, 50739, -10444, -3275, -90], [123, 18]⟩
private theorem hp1_1 : posOK 5 5 3 10000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 5 5 3 [0, 1, 2, 3] c1_0 c1_1 = true := by decide +kernel

/-- `n(5, 10) ≥ 690`. -/
public theorem lower_5_10 : Cage.LowerBound 5 10 690 :=
  lower_of_no_evenExcess 5 5 6 690 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 4, e ∈ [0, 1, 2, 3] := by decide +kernel
    have he := key eps (by omega)
    exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h

end LeapsInBounds.Proofs.CageEven
