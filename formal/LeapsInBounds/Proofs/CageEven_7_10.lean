module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(7, 10) ≥ M + 10 = 3120`

A graph of this kind with at most `M + 9` vertices, `M = 3110`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 8 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(2070, 2521), (15479, 15930)]
private theorem hw1 : winOK 7 5 3 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000, [1, 0], [72801845, -3377781, 458284, 103544, 2943], [-1381, 0]⟩
private theorem hp1_0 : posOK 7 5 3 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000, [-1, 0], [-722436, 34687, -4436, -1011, -26], [16, 2]⟩
private theorem hp1_1 : posOK 7 5 3 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 7 5 3 [0, 1, 3] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(1998, 2598), (15402, 16002)]
private theorem hw2 : winOK 7 5 4 1000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000, [1, 0], [7308206, -333098, 46612, 10484, 312], [-138, 0]⟩
private theorem hp2_0 : posOK 7 5 4 1000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000, [-1, 0], [-7214140, 348341, -44162, -10069, -252], [156, 16]⟩
private theorem hp2_1 : posOK 7 5 4 1000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 7 5 4 [2, 4] c2_0 c2_1 = true := by decide +kernel

/-- `n(7, 10) ≥ 3120`. -/
public theorem lower_7_10 : Cage.LowerBound 7 10 3120 :=
  lower_of_no_evenExcess 7 5 8 3120 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 5, e ∈ [0, 1, 3] ++ [2, 4] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
