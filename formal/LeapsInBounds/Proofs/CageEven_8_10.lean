module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(8, 10) ≥ M + 6 = 5608`

A graph of this kind with at most `M + 5` vertices, `M = 5602`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 4 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(2546, 2804), (18196, 18454)]
private theorem hw1 : winOK 8 5 2 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000, [1, 0], [73240868, -2959089, 325914, 64967, 1598], [-639, 0]⟩
private theorem hp1_0 : posOK 8 5 2 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000, [-1, 0], [-7310067, 297887, -32317, -6457, -155], [70, 7]⟩
private theorem hp1_1 : posOK 8 5 2 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 8 5 2 [0, 1, 2] c1_0 c1_1 = true := by decide +kernel

/-- `n(8, 10) ≥ 5608`. -/
public theorem lower_8_10 : Cage.LowerBound 8 10 5608 :=
  lower_of_no_evenExcess 8 5 4 5608 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 3, e ∈ [0, 1, 2] := by decide +kernel
    have he := key eps (by omega)
    exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h

end LeapsInBounds.Proofs.CageEven
