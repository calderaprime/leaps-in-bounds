module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(15, 10) ≥ M + 14 = 82756`

A graph of this kind with at most `M + 13` vertices, `M = 82742`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 12 is excluded by window certificates
(`CageEvenRange`): 3 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(5250, 5445), (36555, 36750)]
private theorem hw1 : winOK 15 5 3 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000, [1, 0], [754943353, -15074717, 776469, 83316, 1208], [-200, 0]⟩
private theorem hp1_0 : posOK 15 5 3 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000, [-1, 0], [-7539087164, 151484845, -7712265, -829419, -11831], [2106, 106]⟩
private theorem hp1_1 : posOK 15 5 3 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 15 5 3 [0, 1, 2, 3] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(51885, 55082), (364918, 368115)]
private theorem hw2 : winOK 15 5 5 10000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000, [1, 0], [75582899714, -1501135165, 78100341, 8364007, 122950], [-19958, 0]⟩
private theorem hp2_0 : posOK 15 5 5 10000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000000000, [-1, 0], [-753482229, 15178478, -769129, -82791, -1173], [212, 11]⟩
private theorem hp2_1 : posOK 15 5 5 10000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 15 5 5 [4, 5] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(5156, 5542), (36458, 36844)]
private theorem hw3 : winOK 15 5 6 1000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000, [1, 0], [75627547, -1497941, 78329, 8380, 124], [-20, 0]⟩
private theorem hp3_0 : posOK 15 5 6 1000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨10000000000, [-1, 0], [-7532671716, 151935209, -7680807, -827157, -11676], [2121, 106]⟩
private theorem hp3_1 : posOK 15 5 6 1000 w3 c3_1 = true := by decide +kernel
private theorem hn3 : pairNo 15 5 6 [6] c3_0 c3_1 = true := by decide +kernel

/-- `n(15, 10) ≥ 82756`. -/
public theorem lower_15_10 : Cage.LowerBound 15 10 82756 :=
  lower_of_no_evenExcess 15 5 12 82756 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 7, e ∈ [0, 1, 2, 3] ++ ([4, 5] ++ [6]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_pair (by decide) (by decide) hw3 hp3_0 hp3_1 hn3 he h

end LeapsInBounds.Proofs.CageEven
