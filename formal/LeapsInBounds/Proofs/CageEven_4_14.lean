module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(4, 14) ≥ M + 16 = 2202`

A graph of this kind with at most `M + 15` vertices, `M = 2186`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 14 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(490596091, 706018774), (4469063445, 4857003621), (9652400286, 9824917783)]
private theorem hw1 : winOK 4 7 4 1000000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000, [0, 1, 0], [38367834187, 2384143645, -2599293725, 361109693, 192590644, -16964481, 1458075], [2146930, -1395971, 321967]⟩
private theorem hp1_0 : posOK 4 7 4 1000000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000, [0, -1, 0], [-34054141, -955529, 3067990, -205042, -142050, 32778, 2501], [-1417, 2373, 669]⟩
private theorem hp1_1 : posOK 4 7 4 1000000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 4 7 4 [0, 1, 2, 3, 4] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(417423, 796498), (4318243, 5000002), (9582574, 9885261)]
private theorem hw2 : winOK 4 7 7 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000000, [0, 0, 1], [1858793736, 673381955, 62475930, -34538112, -15453957, -2254593, 150748], [41213, 41213, -20861]⟩
private theorem hp2_0 : posOK 4 7 7 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000, [0, 0, -1], [-1409574, -524662, -12662, 50909, 20801, 3894, 260], [-136, -50, 0]⟩
private theorem hp2_1 : posOK 4 7 7 1000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 4 7 7 [5, 6, 7] c2_0 c2_1 = true := by decide +kernel

/-- `n(4, 14) ≥ 2202`. -/
public theorem lower_4_14 : Cage.LowerBound 4 14 2202 :=
  lower_of_no_evenExcess 4 7 14 2202 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 8, e ∈ [0, 1, 2, 3, 4] ++ [5, 6, 7] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
