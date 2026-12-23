module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(3, 14) ≥ M + 10 = 264`

A graph of this kind with at most `M + 9` vertices, `M = 254`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 8 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(17991061, 67911552), (264806078, 354063707), (627945230, 667282372)]
private theorem hw1 : winOK 3 7 4 100000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000, [0, 0, 1], [21420, 9604, 518, -1592, -877, -173, 17], [19, 19, 2]⟩
private theorem hp1_0 : posOK 3 7 4 100000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000, [0, 0, -1], [-165194, -73490, 5327, 20836, 11260, 2890, 229], [-261, -126, 0]⟩
private theorem hp1_1 : posOK 3 7 4 100000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 3 7 4 [0, 2, 3, 4] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(2822587, 5258065), (28873190, 33253969), (63923442, 65868747)]
private theorem hw2 : winOK 3 7 2 10000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000, [0, 0, 1], [18115, 8072, -203, -1921, -1040, -251, -11], [30, 15, 2]⟩
private theorem hp2_0 : posOK 3 7 2 10000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000, [0, 0, -1], [-1796, -811, 17, 190, 104, 25, 1], [-3, -1, 0]⟩
private theorem hp2_1 : posOK 3 7 2 10000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 3 7 2 [1] c2_0 c2_1 = true := by decide +kernel

/-- `n(3, 14) ≥ 264`. -/
public theorem lower_3_14 : Cage.LowerBound 3 14 264 :=
  lower_of_no_evenExcess 3 7 8 264 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 5, e ∈ [0, 2, 3, 4] ++ [1] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
