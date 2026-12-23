module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(8, 16) ≥ M + 40 = 1921640`

A graph of this kind with at most `M + 39` vertices, `M = 1921600`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 38 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 15356), (405772498, 414339371), (1395356023, 1404628622), (2388169852, 2391718279)]
private theorem hw1 : winOK 8 8 17 100000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000, [0, 0, 0, 1], [8529619306030, 1945268283361, 156671094424, -8650165845, -4287496491, -614555473, -44734038, -896102], [74097, 74097, 908]⟩
private theorem hp1_0 : posOK 8 8 17 100000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000, [0, 0, 0, -1], [-763214446744, -181706939082, -13835755667, 1126614868, 466108275, 66779222, 5220635, 183020], [-19759, -5641, -385]⟩
private theorem hp1_1 : posOK 8 8 17 100000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 8 8 17 [0, 2, 4, 6, 8, 10, 12, 14, 16] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 21), (405268, 414846), (1394807, 1405174), (2387958, 2391927)]
private theorem hw2 : winOK 8 8 19 100000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000000, [0, 1, 0, 1], [50233835855016, 86949179638, 65970497053, 62973338227, -10341163457, 10173314, 1426550, 178357], [-74860, -90273, 66530]⟩
private theorem hp2_0 : posOK 8 8 19 100000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000000000, [0, -1, 0, -1], [-4967015167998, -643051710, -5445670440, -6132776132, 1057614025, 2328949, 326583, 40833], [8785, 8785, -6644]⟩
private theorem hp2_1 : posOK 8 8 19 100000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 8 8 19 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 1723), (40552115, 41459203), (139508234, 140490045), (238806481, 239182200)]
private theorem hw3 : winOK 8 8 18 10000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000, [0, 0, 0, 1], [8532208, 1945637, 156724, -8643, -4286, -614, -45, -1], [0, 0, 0]⟩
private theorem hp3_0 : posOK 8 8 18 10000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000000000000000, [0, 0, 0, -1], [-76309788644745, -18169027199832, -1383337441997, 112695529693, 46615694695, 6678615973, 522160736, 18314171], [-1974136, -564054, -38533]⟩
private theorem hp3_1 : posOK 8 8 18 10000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨1000000000, [0, 0, 1, 0], [329512866, 30773203, -2975178, -143393, 78926, 6561, -58, 59], [0, 0, -1]⟩
private theorem hp3_2 : posOK 8 8 18 10000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨10000000, [0, 0, -1, 0], [-2546765, -200825, 45025, 3616, -478, -21, 7, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 8 8 18 10000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨1000000000000, [0, 1, 0, 0], [425739719375, -17340795420, -729526088, 741587171, -56916069, 6763211, 534021, 19797], [-2771, -1471, 626]⟩
private theorem hp3_4 : posOK 8 8 18 10000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000, [0, -1, 0, 0], [-411777502198201, 19335193748084, 1014536606831, -700866660689, 62731087979, -5934764519, -417781122, -5265030], [1614190, 1614190, -654984]⟩
private theorem hp3_5 : posOK 8 8 18 10000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000000000, [1, 0, 0, 0], [24658408199271, -2043770694888, 391628727180, -25766032959, 5714308739, -200933416, 69660800, 2066875], [-1011274, 208624, -41103]⟩
private theorem hp3_6 : posOK 8 8 18 10000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨100000000000, [-1, 0, 0, 0], [-17694555566, 3038608727, -249508446, 46067523, -2815080, 614067, -11676, 5181], [19, -73, 19]⟩
private theorem hp3_7 : posOK 8 8 18 10000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨10000000000000, [-1, 0, -1, 1], [-4180079300027, 195162406995, 21112057488, 5267673740, -1486376035, -63786822, -4800460, -130503], [6919, -2605, 6919]⟩
private theorem hp3_8 : posOK 8 8 18 10000000 w3 c3_8 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8]
private theorem ha3 : AllPos 8 8 18 10000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, trivial⟩
private theorem hn3_0 : cutsNo 8 8 18 2 [18] s3 = true := by decide +kernel

/-- `n(8, 16) ≥ 1921640`. -/
public theorem lower_8_16 : Cage.LowerBound 8 16 1921640 :=
  lower_of_no_evenExcess 8 8 38 1921640 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 20, e ∈ [0, 2, 4, 6, 8, 10, 12, 14, 16] ++ ([1, 3, 5, 7, 9, 11, 13, 15, 17, 19] ++ [18]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
