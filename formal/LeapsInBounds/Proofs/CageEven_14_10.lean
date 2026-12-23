module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(14, 10) ≥ M + 10 = 61892`

A graph of this kind with at most `M + 9` vertices, `M = 61882`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 8 is excluded by window certificates
(`CageEvenRange`): 3 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(4930, 5002), (33998, 34070)]
private theorem hw1 : winOK 14 5 1 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000, [1, 0], [7525827104, -162605013, 9005211, 1035975, 15838], [-2714, 165]⟩
private theorem hp1_0 : posOK 14 5 1 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000, [-1, 0], [-75398749832, 1615244065, -90883000, -10423318, -162925], [27364, -1657]⟩
private theorem hp1_1 : posOK 14 5 1 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 14 5 1 [0, 1] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(4895, 5036), (33964, 34105)]
private theorem hw2 : winOK 14 5 2 1000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000, [1, 0], [752775272, -16245610, 901674, 103687, 1590], [-289, 0]⟩
private theorem hp2_0 : posOK 14 5 2 1000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000000000, [-1, 0], [-752333361, 16279542, -899083, -103487, -1576], [305, 17]⟩
private theorem hp2_1 : posOK 14 5 2 1000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 14 5 2 [2] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(4827, 5105), (33895, 34173)]
private theorem hw3 : winOK 14 5 4 1000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000, [1, 0], [753807704, -16166041, 907808, 104158, 1623], [-289, 0]⟩
private theorem hp3_0 : posOK 14 5 4 1000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000000000, [-1, 0], [-751844802, 16316584, -896297, -103272, -1560], [307, 17]⟩
private theorem hp3_1 : posOK 14 5 4 1000 w3 c3_1 = true := by decide +kernel
private theorem hn3 : pairNo 14 5 4 [3, 4] c3_0 c3_1 = true := by decide +kernel

/-- `n(14, 10) ≥ 61892`. -/
public theorem lower_14_10 : Cage.LowerBound 14 10 61892 :=
  lower_of_no_evenExcess 14 5 8 61892 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 5, e ∈ [0, 1] ++ ([2] ++ [3, 4]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_pair (by decide) (by decide) hw3 hp3_0 hp3_1 hn3 he h

end LeapsInBounds.Proofs.CageEven
