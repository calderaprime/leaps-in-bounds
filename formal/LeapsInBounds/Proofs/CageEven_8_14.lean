module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(8, 14) ≥ M + 20 = 274534`

A graph of this kind with at most `M + 19` vertices, `M = 274514`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 18 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(134720621, 142613944), (1081348615, 1095571675), (2269707703, 2276037442)]
private theorem hw1 : winOK 8 7 8 100000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000, [0, 0, 1], [10935728816770, 2252828624851, 82725346561, -30506495912, -6314640150, -552002972, -17633045], [3143415, 637830, 68169]⟩
private theorem hp1_0 : posOK 8 7 8 100000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000000000, [0, 0, -1], [-108542624543619006, -22412304289406777, -810770553010564, 307413297977630, 63482226140915, 5567406728585, 182269066655], [-30555460708, -5670797343, 0]⟩
private theorem hp1_1 : posOK 8 7 8 100000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 8 7 8 [0, 1, 2, 3, 4, 5, 6, 7, 8] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(13423349, 14311366), (108045675, 109645793), (226930856, 227642960)]
private theorem hw2 : winOK 8 7 9 10000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000, [0, 0, 1], [1094027, 225346, 8281, -3049, -631, -55, -2], [0, 0, 0]⟩
private theorem hp2_0 : posOK 8 7 9 10000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000, [0, 0, -1], [20, -22, -1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 8 7 9 10000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨10000000000, [0, 1, 0], [3557421608, 131785330, -56412489, 1407378, 596589, -37527, -572], [865, -187, 16]⟩
private theorem hp2_2 : posOK 8 7 9 10000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, -1, 0], [-221, -12, 6, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 8 7 9 10000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨100000000000000, [1, 0, 0], [54145633849238, -3477039263073, 494745686694, 18339223208, 620442797, 965492384, 28127508], [-11335582, 1775112, 310855]⟩
private theorem hp2_4 : posOK 8 7 9 10000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨1000000000000, [-1, 0, 0], [-534884616346, 35708955807, -4813715153, -164287904, -3481814, -9271840, -233394], [117896, -12358, 2286]⟩
private theorem hp2_5 : posOK 8 7 9 10000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨100000000000, [-2, -3, 3], [-180475325030, 10006257585, 986305372, -165385399, -37365034, -2360274, -79385], [6730, 5089, 175]⟩
private theorem hp2_6 : posOK 8 7 9 10000000 w2 c2_6 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6]
private theorem ha2 : AllPos 8 7 9 10000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, trivial⟩
private theorem hn2_0 : cutsNo 8 7 9 1 [9] s2 = true := by decide +kernel

/-- `n(8, 14) ≥ 274534`. -/
public theorem lower_8_14 : Cage.LowerBound 8 14 274534 :=
  lower_of_no_evenExcess 8 7 18 274534 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 10, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h

end LeapsInBounds.Proofs.CageEven
