module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(13, 16) ≥ M + 90 = 78178580`

A graph of this kind with at most `M + 89` vertices, `M = 78178490`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 88 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 4 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 37), (7002601, 7056299), (23970921, 24029043), (40959428, 40981672)]
private theorem hw1 : winOK 13 8 41 1000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000, [0, 0, 0, 1], [762029085260875, 109308504743143, 5449157434559, -136747054287, -46851954298, -4048529852, -176853200, -2219047], [57663, 57663, 416]⟩
private theorem hp1_0 : posOK 13 8 41 1000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000000000, [0, 0, 0, -1], [-67658741700718913, -10218840799922366, -485581742546781, 18619175270285, 5097216849512, 439169911343, 20526861360, 440485806], [-23424829, -4288713, -175805]⟩
private theorem hp1_1 : posOK 13 8 41 1000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 13 8 41 [0, 2, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 24, 25, 26, 28, 29, 30, 38, 39, 40, 41] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 2566), (700652776, 705236488), (2397518034, 2402479402), (4096106052, 4098004685)]
private theorem hw2 : winOK 13 8 35 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000000000, [0, 1, 0, 1], [50046563604830007, 16037046294836, 13493216937674, 13281230706267, -1204027674054, 133776853, 11075010, 851939], [-851618, -912638, 303022]⟩
private theorem hp2_0 : posOK 13 8 35 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000000000, [0, -1, 0, -1], [-49888401385817479, -2857118245614, -12394734438573, -13189682093810, 1211656319689, 501538398, 41523788, 3194250], [907985, 907985, -302970]⟩
private theorem hp2_1 : posOK 13 8 35 100000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 13 8 35 [1, 3, 7, 15, 19, 21, 23, 27, 31, 33, 35] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 389), (70012937, 70576082), (239695035, 240304578), (409588859, 409822122)]
private theorem hw3 : winOK 13 8 43 10000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000000, [0, 0, 0, 1], [76210474645, 10931480717, 544968248, -13670331, -4684831, -404823, -17683, -222], [6, 6, 0]⟩
private theorem hp3_0 : posOK 13 8 43 10000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000000000000000000, [0, 0, 0, -1], [-67655732347697612, -10218589964531065, -485560836540626, 18620917506271, 5097362060317, 439182007417, 20527862531, 440562790], [-23417867, -4288622, -175805]⟩
private theorem hp3_1 : posOK 13 8 43 10000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨10000000000000000, [0, 0, 1, 0], [3162978919821387, 185935890454194, -10067652741423, -359630987444, 87680064581, 4392632373, -36237266, 13313395], [38118, 38118, -22774]⟩
private theorem hp3_2 : posOK 13 8 43 10000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2443259528, -125959334, 15065716, 776136, -52973, -1502, 276, 5], [-2, 0, 0]⟩
private theorem hp3_3 : posOK 13 8 43 10000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨10000000000000000, [0, 1, 0, 0], [4329336920047098, -100479041750467, -3497690425322, 1515048581066, -69369472843, 4410170134, 206797798, 4522490], [-319965, -134410, 28544]⟩
private theorem hp3_4 : posOK 13 8 43 10000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000, [0, -1, 0, 0], [-422536811816486, 10914303687583, 421970925982, -145487956736, 7438333192, -399257873, -17222096, -186271], [14825, 14825, -2988]⟩
private theorem hp3_5 : posOK 13 8 43 10000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000000000, [1, 0, 0, 0], [25628371420152, -1266669051131, 137910757659, -5457641681, 679485183, -14720970, 2780648, 52887], [-14578, 1774, -189]⟩
private theorem hp3_6 : posOK 13 8 43 10000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨10000000000000000, [-1, 0, 0, 0], [-1871724050834104, 184259671437588, -8991676981982, 945712155265, -34620956920, 4247917608, -48219447, 12391679], [8076, -58384, 8076]⟩
private theorem hp3_7 : posOK 13 8 43 10000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨100000000000, [-2, -3, -3, 3], [-233711416518, 4870049140, 429710905, -16591559, -2375713, -277962, -9514, -210], [0, 4, 0]⟩
private theorem hp3_8 : posOK 13 8 43 10000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨10000000000, [-1, 0, -1, 1], [-4260766016, 108624636, 6607833, 1175488, -168579, -4145, -185, -3], [0, 0, 0]⟩
private theorem hp3_9 : posOK 13 8 43 10000000 w3 c3_9 = true := by decide +kernel
private def c3_10 : ECert := ⟨100000000000000000, [-5, -2, -6, 6], [-320119178821446008, 6967482995121243, 579926416237316, 32736724004855, -8217334343621, -365766182797, -13616768358, -297649104], [968027, 1572414, 1163362]⟩
private theorem hp3_10 : posOK 13 8 43 10000000 w3 c3_10 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9, c3_10]
private theorem ha3 : AllPos 13 8 43 10000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, trivial⟩
private theorem hn3_0 : cutsNo 13 8 43 2 [8, 42, 43] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(0, 405235), (70006396265, 70582635306), (239687939667, 240311655100), (409586141664, 409824826766)]
private theorem hw4 : winOK 13 8 44 10000000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨1000000000000, [0, 0, 0, 1], [76214413787, 10931808746, 544995589, -13668054, -4684641, -404807, -17681, -222], [6, 6, 0]⟩
private theorem hp4_0 : posOK 13 8 44 10000000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨10000000000000000, [0, 0, 0, -1], [-676541318233856, -102184566013978, -4855497251063, 186218436428, 50974392495, 4391884364, 205283949, 4406037], [-234142, -42886, -1758]⟩
private theorem hp4_1 : posOK 13 8 44 10000000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3163175, 185952, -10066, -360, 88, 4, 0, 0], [0, 0, 0]⟩
private theorem hp4_2 : posOK 13 8 44 10000000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2443158855, -125950946, 15066415, 776194, -52968, -1502, 276, 5], [-2, 0, 0]⟩
private theorem hp4_3 : posOK 13 8 44 10000000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨1000000000000000, [0, 1, 0, 0], [432955045151806, -10046124742098, -349620754249, 151517215092, -6935917790, 441102788, 20686881, 452795], [-31981, -13443, 2854]⟩
private theorem hp4_4 : posOK 13 8 44 10000000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42250678540059498, 1091680573846425, 42217949965981, -14547057356044, 743978192859, -39913725602, -1721211114, -18550265], [1482455, 1482455, -298818]⟩
private theorem hp4_5 : posOK 13 8 44 10000000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨1000000000000000, [1, 0, 0, 0], [256303202299306, -12665066436089, 1379242927037, -54565138544, 6795791784, -147131429, 27812963, 529369], [-145785, 17738, -1886]⟩
private theorem hp4_6 : posOK 13 8 44 10000000000 w4 c4_6 = true := by decide +kernel
private def c4_7 : ECert := ⟨100000000000000, [-1, 0, 0, 0], [-18716292118996, 1842675752753, -89910184018, 9457670375, -346163842, 42482986, -481879, 123941], [81, -584, 81]⟩
private theorem hp4_7 : posOK 13 8 44 10000000000 w4 c4_7 = true := by decide +kernel
private def c4_8 : ECert := ⟨100000000000000000, [-1, 0, -1, 1], [-42604829413226485, 1086482253197377, 66097985606791, 11756516982443, -1685650379694, -41442771502, -1847809255, -28288892], [311639, -383667, 311639]⟩
private theorem hp4_8 : posOK 13 8 44 10000000000 w4 c4_8 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8]
private theorem ha4 : AllPos 13 8 44 10000000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, trivial⟩
private theorem hn4_0 : cutsNo 13 8 44 2 [20, 32, 44] s4 = true := by decide +kernel
private def w5 : List (ℤ × ℤ) := [(0, 271272), (70058734766, 70530202080), (239744708425, 240255020305), (409607887752, 409803175402)]
private theorem hw5 : winOK 13 8 36 10000000000 w5 = true := by decide +kernel
private def c5_0 : ECert := ⟨10000000000000000, [0, 0, 0, 1], [761839015235017, 109292672926406, 5447838371066, -136856947281, -46861111543, -4049292623, -176916386, -2223910], [57657, 57657, 417]⟩
private theorem hp5_0 : posOK 13 8 36 10000000000 w5 c5_0 = true := by decide +kernel
private def c5_1 : ECert := ⟨100000000, [0, 0, 0, -1], [-6766643, -1021948, -48564, 1861, 510, 44, 2, 0], [0, 0, 0]⟩
private theorem hp5_1 : posOK 13 8 36 10000000000 w5 c5_1 = true := by decide +kernel
private def c5_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3161615, 185822, -10077, -360, 88, 4, 0, 0], [0, 0, 0]⟩
private theorem hp5_2 : posOK 13 8 36 10000000000 w5 c5_2 = true := by decide +kernel
private def c5_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2443965543, -126018158, 15060814, 775727, -53007, -1505, 275, 5], [-2, 0, 0]⟩
private theorem hp5_3 : posOK 13 8 36 10000000000 w5 c5_3 = true := by decide +kernel
private def c5_4 : ECert := ⟨10000000000000000, [0, 1, 0, 0], [4327836178843596, -100604101381787, -3508112183546, 1514180098638, -69441828371, 4404141854, 206298696, 4484097], [-321074, -134297, 28540]⟩
private theorem hp5_4 : posOK 13 8 36 10000000000 w5 c5_4 = true := by decide +kernel
private def c5_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42274549718022737, 1089691408142138, 42052139180349, -14560877090072, 742826440481, -40009613481, -1729149455, -19160952], [1482770, 1482770, -298766]⟩
private theorem hp5_5 : posOK 13 8 36 10000000000 w5 c5_5 = true := by decide +kernel
private def c5_6 : ECert := ⟨1000000000000000000, [1, 0, 0, 0], [256146737925796040, -12678105676427354, 1378156181716037, -54655693077172, 6788244785684, -147759879794, 27760920645, 525366689], [-145774728, 17748021, -1886916]⟩
private theorem hp5_6 : posOK 13 8 36 10000000000 w5 c5_6 = true := by decide +kernel
private def c5_7 : ECert := ⟨1000000000000000, [-1, 0, 0, 0], [-187237236089477, 18420564833005, -899617872217, 94533705705, -3465220993, 424531364, -4843505, 1237509], [807, -5833, 807]⟩
private theorem hp5_7 : posOK 13 8 36 10000000000 w5 c5_7 = true := by decide +kernel
private def c5_8 : ECert := ⟨1000000000000000, [-20, -7, -24, 24], [-12373665919251862, 268498739273678, 22834566576888, 1459913819984, -335718624393, -14196987911, -524600284, -11500595], [4401, 49500, 49384]⟩
private theorem hp5_8 : posOK 13 8 36 10000000000 w5 c5_8 = true := by decide +kernel
private def c5_9 : ECert := ⟨1000000000000000000, [2, 3, 3, -3], [2340883503059395000, -48386361568137384, -4270931527143251, 168097000561290, 23938904136169, 2794760222488, 96392278028, 2193852256], [814257, -43278405, 814258]⟩
private theorem hp5_9 : posOK 13 8 36 10000000000 w5 c5_9 = true := by decide +kernel
private def s5 : List ECert := [c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9]
private theorem ha5 : AllPos 13 8 36 10000000000 w5 s5 := by
  simp only [s5, AllPos]
  exact ⟨hp5_0, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, trivial⟩
private theorem hn5_0 : cutsNo 13 8 36 2 [22, 34, 36] s5 = true := by decide +kernel
private def w6 : List (ℤ × ℤ) := [(0, 288), (70052190, 70536757), (239737612, 240262102), (409605169, 409805884)]
private theorem hw6 : winOK 13 8 37 10000000 w6 = true := by decide +kernel
private def c6_0 : ECert := ⟨1000000000000000000, [0, 0, 0, 1], [76187671883868624, 10929581358491962, 544810002169207, -13683514789313, -4685929503364, -404914131896, -17690385102, -222294504], [5765817, 5765817, 41649]⟩
private theorem hp6_0 : posOK 13 8 37 10000000 w6 c6_0 = true := by decide +kernel
private def c6_1 : ECert := ⟨100000000, [0, 0, 0, -1], [-6766486, -1021935, -48562, 1862, 510, 44, 2, 0], [0, 0, 0]⟩
private theorem hp6_1 : posOK 13 8 37 10000000 w6 c6_1 = true := by decide +kernel
private def c6_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3161813, 185839, -10076, -360, 88, 4, 0, 0], [0, 0, 0]⟩
private theorem hp6_2 : posOK 13 8 37 10000000 w6 c6_2 = true := by decide +kernel
private def c6_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2443864799, -126009764, 15061513, 775785, -53002, -1504, 275, 5], [-2, 0, 0]⟩
private theorem hp6_3 : posOK 13 8 37 10000000 w6 c6_3 = true := by decide +kernel
private def c6_4 : ECert := ⟨10000000000000000000, [0, 1, 0, 0], [4328053880494445670, -100585959692043822, -3506600399799102, 1514306092167565, -69431331565011, 4405016312177, 206371098159, 4489666699], [-320913059, -134313400, 28540823]⟩
private theorem hp6_4 : posOK 13 8 37 10000000 w6 c6_4 = true := by decide +kernel
private def c6_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-422715276694633688, 10899432338567212, 420731300046414, -145591276693350, 7429722395622, -399974744546, -17281444694, -190836400], [14827335, 14827333, -2987724]⟩
private theorem hp6_5 : posOK 13 8 37 10000000 w6 c6_5 = true := by decide +kernel
private def c6_6 : ECert := ⟨100000000000000, [1, 0, 0, 0], [25616659058537, -1267645124905, 137829407323, -5464420387, 678920232, -14768014, 2776752, 52587], [-14578, 1775, -189]⟩
private theorem hp6_6 : posOK 13 8 37 10000000 w6 c6_6 = true := by decide +kernel
private def c6_7 : ECert := ⟨100000000000000000000, [-1, 0, 0, 0], [-18722777017973577399, 1842135367143901376, -89955213899480114, 9453918331363479, -346476460310124, 42456938574206, -484035644185, 123775155768], [80693875, -583370459, 80693926]⟩
private theorem hp6_7 : posOK 13 8 37 10000000 w6 c6_7 = true := by decide +kernel
private def c6_8 : ECert := ⟨10000000000000000, [1, 0, 1, -1], [4332173218447868, -102673993989636, -6111959351795, -1134166432104, 172021985192, 4432213352, 208623346, 4662903], [-138336, 47605, -32017]⟩
private theorem hp6_8 : posOK 13 8 37 10000000 w6 c6_8 = true := by decide +kernel
private def s6 : List ECert := [c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8]
private theorem ha6 : AllPos 13 8 37 10000000 w6 s6 := by
  simp only [s6, AllPos]
  exact ⟨hp6_0, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, trivial⟩
private theorem hn6_0 : cutsNo 13 8 37 2 [37] s6 = true := by decide +kernel

/-- `n(13, 16) ≥ 78178580`. -/
public theorem lower_13_16 : Cage.LowerBound 13 16 78178580 :=
  lower_of_no_evenExcess 13 8 88 78178580 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 45, e ∈ [0, 2, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 24, 25, 26, 28, 29, 30, 38, 39, 40, 41] ++ ([1, 3, 7, 15, 19, 21, 23, 27, 31, 33, 35] ++ ([8, 42, 43] ++ ([20, 32, 44] ++ ([22, 34, 36] ++ [37])))) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw5 rfl ha5 hn5_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw6 rfl ha6 hn6_0 he h

end LeapsInBounds.Proofs.CageEven
