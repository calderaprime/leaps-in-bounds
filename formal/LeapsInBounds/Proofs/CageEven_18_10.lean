module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(18, 10) ≥ M + 12 = 177494`

A graph of this kind with at most `M + 11` vertices, `M = 177482`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 10 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(63623406, 66254141), (443745859, 446376594)]
private theorem hw1 : winOK 18 5 5 10000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000, [1, 0], [75936855106, -1242632682, 52303999, 4679734, 57695], [-7559, 0]⟩
private theorem hp1_0 : posOK 18 5 5 10000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000, [-1, 0], [-7577812320662839, 125195391011603, -5175756439273, -464758424294, -5590641142], [793034672, 33075765]⟩
private theorem hp1_1 : posOK 18 5 5 10000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 18 5 5 [0, 1, 3, 4, 5] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(6414664, 6572508), (44427492, 44585336)]
private theorem hw2 : winOK 18 5 3 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000000000000, [1, 0], [7587760495041273, -124612211717123, 5209846998524, 466765173320, 5702785669], [-755933973, 0]⟩
private theorem hp2_0 : posOK 18 5 3 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000000, [-1, 0], [-7580732589, 125025192, -5185634, -465341, -5624], [790, 33]⟩
private theorem hp2_1 : posOK 18 5 3 1000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 18 5 3 [2] c2_0 c2_1 = true := by decide +kernel

/-- `n(18, 10) ≥ 177494`. -/
public theorem lower_18_10 : Cage.LowerBound 18 10 177494 :=
  lower_of_no_evenExcess 18 5 10 177494 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 6, e ∈ [0, 1, 3, 4, 5] ++ [2] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
