module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(14, 16) ≥ M + 72 = 135955192`

A graph of this kind with at most `M + 71` vertices, `M = 135955120`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 70 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 2), (76001, 76304), (259836, 260164), (443784, 443911)]
private theorem hw1 : winOK 14 8 28 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000, [0, 0, 0, 1], [752203660379398, 100445129781736, 4648938280076, -104959334262, -33816827537, -2706812276, -109514756, -1282493], [28031, 28031, 188]⟩
private theorem hp1_0 : posOK 14 8 28 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6678682548724699, -939578046607630, -41499136560992, 1433457201457, 367695323150, 29338479807, 1268836343, 25231288], [-1220286, -208057, -7896]⟩
private theorem hp1_1 : posOK 14 8 28 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 14 8 28 [0, 2, 4, 8, 10, 12, 14, 16, 22, 24, 26, 28] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 3), (759645, 763401), (2597967, 2602031), (4437698, 4439256)]
private theorem hw2 : winOK 14 8 35 100000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000000000, [0, 1, 0, 1], [50031153250169343, 12092230673536, 10626018499167, 10513232450367, -874596879555, 55598507, 4252702, 303768], [-430576, -454899, 136076]⟩
private theorem hp2_0 : posOK 14 8 35 100000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000000000, [0, -1, 0, -1], [-49912648032857749, -2976592509549, -9924742935378, -10459284326927, 878746574985, 263448670, 20152922, 1439533], [453202, 453201, -136059]⟩
private theorem hp2_1 : posOK 14 8 35 100000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 14 8 35 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 1498), (759700295, 763345502), (2598026481, 2601972022), (4437722155, 4439232049)]
private theorem hw3 : winOK 14 8 34 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7523751322, 1004583155, 46499525, -1048813, -338108, -27064, -1095, -13], [0, 0, 0]⟩
private theorem hp3_0 : posOK 14 8 34 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6677998818764529, -939525445854735, -41495090085968, 1433768500373, 367719272151, 29340321325, 1268977188, 25241346], [-1219447, -208048, -7896]⟩
private theorem hp3_1 : posOK 14 8 34 100000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3146096, 172111, -8580, -290, 63, 3, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 14 8 34 100000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-243202900, -11718297, 1280520, 61494, -3830, -101, 17, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 14 8 34 100000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨1000000000000000, [0, 1, 0, 0], [433490908848490, -9277457893626, -308931162795, 119451513793, -5070198681, 293849802, 12723930, 254853], [-16569, -6634, 1282]⟩
private theorem hp3_4 : posOK 14 8 34 100000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42396235182531248, 1001042064825294, 36531356197849, -11511438235390, 540381330241, -26819816996, -1076152953, -11468123], [732917, 732916, -134167]⟩
private theorem hp3_5 : posOK 14 8 34 100000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [25722774326788642, -1178212747960320, 117865122282707, -4330086394560, 494224685534, -9994175593, 1718986861, 30295326], [-7748249, 871228, -84822]⟩
private theorem hp3_6 : posOK 14 8 34 100000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨100000000000000000, [-1, 0, 0, 0], [-18843485418201536, 1707388837412886, -77159269078543, 7461296725468, -253370019100, 28513663280, -302194331, 70904078], [36015, -284354, 36015]⟩
private theorem hp3_7 : posOK 14 8 34 100000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨1000000000, [0, 1, -1, 1], [256881121, -11614874, 1385434, 166522, -12584, -101, 17, 0], [0, 0, 0]⟩
private theorem hp3_8 : posOK 14 8 34 100000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨1000000000000000000, [-5, -2, -6, 6], [-3208084660446570784, 63802172921713836, 4918573684467224, 262163458694338, -59487129987322, -2447093416047, -84322650821, -1715949254], [3328724, 7226104, 5223817]⟩
private theorem hp3_9 : posOK 14 8 34 100000000 w3 c3_9 = true := by decide +kernel
private def c3_10 : ECert := ⟨1000000000000000, [-2, 2, -1, -2], [-13111530336251, -24643682138443, -2458718954910, 420737327116, -16110719828, 1302954828, 35818449, 867357], [4549, -29899, 4549]⟩
private theorem hp3_10 : posOK 14 8 34 100000000 w3 c3_10 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9, c3_10]
private theorem ha3 : AllPos 14 8 34 100000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, trivial⟩
private theorem hn3_0 : cutsNo 14 8 34 2 [6, 18, 20, 30, 32, 34] s3 = true := by decide +kernel

/-- `n(14, 16) ≥ 135955192`. -/
public theorem lower_14_16 : Cage.LowerBound 14 16 135955192 :=
  lower_of_no_evenExcess 14 8 70 135955192 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 36, e ∈ [0, 2, 4, 8, 10, 12, 14, 16, 22, 24, 26, 28] ++ ([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] ++ [6, 18, 20, 30, 32, 34]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
