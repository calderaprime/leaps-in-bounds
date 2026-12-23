module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(13, 14) ≥ M + 38 = 6514912`

A graph of this kind with at most `M + 37` vertices, `M = 6514874`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 36 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 2 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(2350, 2403), (18613, 18706), (38942, 38985)]
private theorem hw1 : winOK 13 7 15 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000, [0, 0, 1], [9780199017098, 1282139096447, 31628904245, -5622135561, -713714579, -37591245, -756660], [65891, 8158, 537]⟩
private theorem hp1_0 : posOK 13 7 15 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000000, [0, 0, -1], [-9748719520535, -1279518050299, -31410769783, 5640301740, 715228788, 37716790, 766324], [-65061, -7600, 0]⟩
private theorem hp1_1 : posOK 13 7 15 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 13 7 15 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(235662, 239694), (1862317, 1869579), (3894757, 3897990)]
private theorem hw2 : winOK 13 7 12 100000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000, [0, 0, 1], [9777511, 1281916, 31610, -5624, -714, -38, -1], [0, 0, 0]⟩
private theorem hp2_0 : posOK 13 7 12 100000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000, [0, 0, -1], [-975287, -127986, -3144, 564, 72, 4, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 13 7 12 100000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨10000000000, [0, 1, 0], [3453492513, 85126833, -19876462, 195648, 67893, -2768, -42], [22, -3, 0]⟩
private theorem hp2_2 : posOK 13 7 12 100000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨10000000000000, [0, -1, 0], [-3438087134146, -83842914569, 19983419273, -186735797, -67150194, 2829484, 46441], [-21653, 3021, 271]⟩
private theorem hp2_3 : posOK 13 7 12 100000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨10000000000000, [1, 0, 0], [5585058611430, -211959917175, 16828576519, 376147533, 4277125, 6593251, 122465], [-28223, 2233, 245]⟩
private theorem hp2_4 : posOK 13 7 12 100000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000000000, [-1, 0, 0], [-55688517173166, 2133104938349, -167160805263, -3667741241, -34963139, -65285690, -1174897], [286172, -18072, 1805]⟩
private theorem hp2_5 : posOK 13 7 12 100000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨1000000000000000, [1, 2, -2], [1052237261688982, -29927020181239, -2934477672473, 188398403073, 28214818606, 852109625, 18618859], [238376, -506154, -3474]⟩
private theorem hp2_6 : posOK 13 7 12 100000 w2 c2_6 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6]
private theorem ha2 : AllPos 13 7 12 100000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, trivial⟩
private theorem hn2_0 : cutsNo 13 7 12 1 [2, 11, 12] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(234661312, 240704326), (1860501602, 1871390703), (3893947984, 3898794073)]
private theorem hw3 : winOK 13 7 18 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000, [0, 0, 1], [12417888, 1501945, 49946, -4096, -587, -27, 0], [0, 0, 0]⟩
private theorem hp3_0 : posOK 13 7 18 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000000000000000, [0, 0, -1], [-97445319168986, -12791689738596, -313816745244, 56427268162, 7154308814, 377335148, 7676096], [-650160, -76008, 0]⟩
private theorem hp3_1 : posOK 13 7 18 100000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨100000, [0, 1, 0], [45023, 1725, -126, 8, 1, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 13 7 18 100000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000, [0, -1, 0], [-215, -8, 2, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 13 7 18 100000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨100000000000000000, [1, 0, 0], [55888818870420017, -2116413949063526, 168551227690430, 3783583034427, 44613023285, 66085142124, 1236386899], [-281510458, 22273793, 2448600]⟩
private theorem hp3_4 : posOK 13 7 18 100000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨100000000000000, [-1, 0, 0], [-42083954939381, 3266815170294, -72685028536, 4204888622, 620740742, -10991655, 3001565], [959, -5129, 959]⟩
private theorem hp3_5 : posOK 13 7 18 100000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000, [-1, -2, 2], [-105034851, 3008445, 294760, -18731, -2812, -84, -2], [0, 0, 0]⟩
private theorem hp3_6 : posOK 13 7 18 100000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨1000000000000000, [-2, -3, 3], [-1836861602024875, 57217344565031, 3704347107220, -289401328482, -41536265382, -1525032065, -27682316], [688695, 688695, 12845]⟩
private theorem hp3_7 : posOK 13 7 18 100000000 w3 c3_7 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7]
private theorem ha3 : AllPos 13 7 18 100000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, trivial⟩
private theorem hn3_0 : cutsNo 13 7 18 1 [16, 17, 18] s3 = true := by decide +kernel

/-- `n(13, 14) ≥ 6514912`. -/
public theorem lower_13_14 : Cage.LowerBound 13 14 6514912 :=
  lower_of_no_evenExcess 13 7 36 6514912 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 19, e ∈ [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15] ++ ([2, 11, 12] ++ [16, 17, 18]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
