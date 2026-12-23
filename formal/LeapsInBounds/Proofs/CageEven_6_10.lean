module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(6, 10) ≥ M + 8 = 1570`

A graph of this kind with at most `M + 7` vertices, `M = 1562`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 6 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(1646, 2186), (12814, 13354)]
private theorem hw1 : winOK 6 5 3 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000, [1, 0], [719718, -39721, 6794, 1778, 57], [-34, 0]⟩
private theorem hp1_0 : posOK 6 5 3 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000, [-1, 0], [-711677, 41269, -6501, -1718, -47], [39, 5]⟩
private theorem hp1_1 : posOK 6 5 3 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 6 5 3 [0, 2, 3] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(18210915, 20000002), (129999998, 131789085)]
private theorem hw2 : winOK 6 5 1 10000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000, [1, 0], [71437, -4083, 657, 173, 5], [-3, 0]⟩
private theorem hp2_0 : posOK 6 5 1 10000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000, [-1, 0], [-7141795, 408322, -65685, -17333, -502], [385, 50]⟩
private theorem hp2_1 : posOK 6 5 1 10000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 6 5 1 [1] c2_0 c2_1 = true := by decide +kernel

/-- `n(6, 10) ≥ 1570`. -/
public theorem lower_6_10 : Cage.LowerBound 6 10 1570 :=
  lower_of_no_evenExcess 6 5 6 1570 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 4, e ∈ [0, 2, 3] ++ [1] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
