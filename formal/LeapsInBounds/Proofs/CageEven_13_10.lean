module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(13, 10) ≥ M + 6 = 45248`

A graph of this kind with at most `M + 5` vertices, `M = 45242`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 4 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(45092623, 46583361), (313416639, 314907377)]
private theorem hw1 : winOK 13 5 2 10000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000, [1, 0], [7507640449, -175701415, 10633340, 1315680, 21569], [-4314, 0]⟩
private theorem hp1_0 : posOK 13 5 2 10000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000000, [-1, 0], [-75024939170497, 1761293160960, -105979817434, -13127264281, -213419404], [45761360, 2672248]⟩
private theorem hp1_1 : posOK 13 5 2 10000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 13 5 2 [0, 1, 2] c1_0 c1_1 = true := by decide +kernel

/-- `n(13, 10) ≥ 45248`. -/
public theorem lower_13_10 : Cage.LowerBound 13 10 45248 :=
  lower_of_no_evenExcess 13 5 4 45248 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 3, e ∈ [0, 1, 2] := by decide +kernel
    have he := key eps (by omega)
    exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h

end LeapsInBounds.Proofs.CageEven
