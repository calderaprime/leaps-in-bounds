module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(9, 10) ≥ M + 12 = 9374`

A graph of this kind with at most `M + 11` vertices, `M = 9362`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 10 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(2779, 3341), (20659, 21221)]
private theorem hw1 : winOK 9 5 5 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000, [1, 0], [742240976, -25490586, 2534356, 446599, 10768], [-3277, 0]⟩
private theorem hp1_0 : posOK 9 5 5 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000, [-1, 0], [-7348976, 263932, -24237, -4327, -92], [36, 3]⟩
private theorem hp1_1 : posOK 9 5 5 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 9 5 5 [0, 1, 2, 4, 5] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(288955, 322505), (2077495, 2111045)]
private theorem hw2 : winOK 9 5 3 100000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000, [1, 0], [7393023, -258590, 24881, 4408, 101], [-33, 0]⟩
private theorem hp2_0 : posOK 9 5 3 100000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000, [-1, 0], [-73614903562, 2624934728, -244019023, -43481525, -946820], [358989, 30218]⟩
private theorem hp2_1 : posOK 9 5 3 100000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 9 5 3 [3] c2_0 c2_1 = true := by decide +kernel

/-- `n(9, 10) ≥ 9374`. -/
public theorem lower_9_10 : Cage.LowerBound 9 10 9374 :=
  lower_of_no_evenExcess 9 5 10 9374 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 6, e ∈ [0, 1, 2, 4, 5] ++ [3] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
