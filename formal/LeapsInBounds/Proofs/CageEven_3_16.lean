module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(3, 16) ≥ M + 14 = 524`

A graph of this kind with at most `M + 13` vertices, `M = 510`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 12 is excluded by window certificates
(`CageEvenRange`): 3 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 8989415), (999999998, 1349402227), (3806903583, 4184108489), (6753310096, 6897286193)]
private theorem hw1 : winOK 3 8 3 1000000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000, [0, 1, 0, 0], [411924, -39823, 14755, 30894, -4448, 4826, 1249, 192], [-9, -7, 173]⟩
private theorem hp1_0 : posOK 3 8 3 1000000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000, [0, -1, 0, 0], [-37351, 5774, -527, -2622, 668, -380, -84, -4], [0, -1, -17]⟩
private theorem hp1_1 : posOK 3 8 3 1000000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 3 8 3 [0, 1, 3] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 1627750), (94262523, 141169768), (373921185, 424451964), (672660221, 691906589)]
private theorem hw2 : winOK 3 8 4 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000, [0, 0, 0, 1], [151738, 78353, 12290, -9717, -8630, -3500, -698, 2], [57, 57, 4]⟩
private theorem hp2_0 : posOK 3 8 4 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000, [0, 0, 0, -1], [-13331, -7028, -837, 1158, 956, 395, 90, 7], [-8, -5, -1]⟩
private theorem hp2_1 : posOK 3 8 4 100000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 3 8 4 [2] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 3878411), (82501105, 154358037), (359628634, 436505800), (667019884, 696108130)]
private theorem hw3 : winOK 3 8 6 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000, [0, 0, 0, 1], [160961, 82501, 13969, -8955, -8267, -3283, -584, 42], [57, 57, 18]⟩
private theorem hp3_0 : posOK 3 8 6 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000000, [0, 0, 0, -1], [-129317, -67787, -7226, 12144, 9850, 4094, 960, 87], [-68, -50, -11]⟩
private theorem hp3_1 : posOK 3 8 6 100000000 w3 c3_1 = true := by decide +kernel
private theorem hn3 : pairNo 3 8 6 [4, 5, 6] c3_0 c3_1 = true := by decide +kernel

/-- `n(3, 16) ≥ 524`. -/
public theorem lower_3_16 : Cage.LowerBound 3 16 524 :=
  lower_of_no_evenExcess 3 8 12 524 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 7, e ∈ [0, 1, 3] ++ ([2] ++ [4, 5, 6]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_pair (by decide) (by decide) hw3 hp3_0 hp3_1 hn3 he h

end LeapsInBounds.Proofs.CageEven
