module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(20, 10) ≥ M + 12 = 275134`

A graph of this kind with at most `M + 11` vertices, `M = 275122`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 10 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(7138, 7377), (49623, 49862)]
private theorem hw1 : winOK 20 5 5 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000, [1, 0], [76114742520, -1114397369, 41618281, 3355257, 37357], [-4335, 0]⟩
private theorem hp1_0 : posOK 20 5 5 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000, [-1, 0], [-759877513030, 11210730727, -412678549, -33368127, -364341], [45236, 1698]⟩
private theorem hp1_1 : posOK 20 5 5 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 20 5 5 [0, 1, 3, 4, 5] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(7162, 7353), (49647, 49838)]
private theorem hw2 : winOK 20 5 4 1000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000000, [1, 0], [760911119159, -11156423049, 415526837, 33518064, 371855], [-43347, 0]⟩
private theorem hp2_0 : posOK 20 5 4 1000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000000000000, [-1, 0], [-759997101977, 11204482138, -413003973, -33385282, -365211], [45168, 1699]⟩
private theorem hp2_1 : posOK 20 5 4 1000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 20 5 4 [2] c2_0 c2_1 = true := by decide +kernel

/-- `n(20, 10) ≥ 275134`. -/
public theorem lower_20_10 : Cage.LowerBound 20 10 275134 :=
  lower_of_no_evenExcess 20 5 10 275134 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 6, e ∈ [0, 1, 3, 4, 5] ++ [2] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
