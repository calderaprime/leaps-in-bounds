module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(20, 14) ≥ M + 66 = 99319148`

A graph of this kind with at most `M + 65` vertices, `M = 99319082`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 64 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 5 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(375046, 377593), (2952126, 2956714), (6168239, 6170282)]
private theorem hw1 : winOK 20 7 19 100000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000000, [0, 0, 1], [9211344615873681, 798570617751761, 13262046856242, -1361029207368, -112020936907, -3785905356, -49837736], [2514242, 201196, 8612]⟩
private theorem hp1_0 : posOK 20 7 19 100000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000000000, [0, 0, -1], [-92013669680710050, -7980455756555617, -132344209682338, 13624829684893, 1120974536345, 37899231318, 500386589], [-25011789, -1923926, 0]⟩
private theorem hp1_1 : posOK 20 7 19 100000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 20 7 19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(3749131, 3777257), (29518861, 29569538), (61681329, 61703884)]
private theorem hw2 : winOK 20 7 21 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000, [0, 0, 1], [9211798234, 798594467, 13263300, -1360963, -112017, -3786, -50], [3, 0, 0]⟩
private theorem hp2_0 : posOK 20 7 21 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000, [0, 0, -1], [-9200706, -798011, -13233, 1363, 112, 4, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 20 7 21 1000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨1000000000000, [0, 1, 0], [339888312648, 5688918250, -804055473, 3909349, 1075293, -28783, -321], [92, -7, 0]⟩
private theorem hp2_2 : posOK 20 7 21 1000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, -1, 0], [-211, -6, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 20 7 21 1000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨1000000000000000, [1, 0, 0], [568702437733524, -13637560880816, 673385463893, 9803597234, 50318162, 66925904, 833357], [-116922, 5438, 393]⟩
private theorem hp2_4 : posOK 20 7 21 1000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨1000000000000000000, [-1, 0, 0], [-567998593568711770, 13674605619230328, -671436013282380, -9700997058260, -44918761152, -66642431701, -819184032], [117566609, -4755561, 289194]⟩
private theorem hp2_5 : posOK 20 7 21 1000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨100000000000000000, [-1, -2, 2], [-106299290116625108, 1829741888134181, 120345474113410, -4465928122851, -443166218104, -8457034587, -116315501], [-1646996, 1330697, 55593]⟩
private theorem hp2_6 : posOK 20 7 21 1000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨100000000000000000, [7, 12, -12], [695039377807615531, -12322555408049155, -653699997326781, 27830359388443, 2666893825280, 57585177334, 788747816], [-1337626, -7138948, 0]⟩
private theorem hp2_7 : posOK 20 7 21 1000000 w2 c2_7 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7]
private theorem ha2 : AllPos 20 7 21 1000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, trivial⟩
private theorem hn2_0 : cutsNo 20 7 21 1 [12, 20, 21] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(374178221, 378463529), (2950558380, 2958280231), (6167541546, 6170978092)]
private theorem hw3 : winOK 20 7 32 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨10000000000, [0, 0, 1], [1182550824, 93615809, 2050348, -97990, -9196, -273, 0], [0, 0, 0]⟩
private theorem hp3_0 : posOK 20 7 32 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000, [0, 0, -1], [-9197015, -797817, -13222, 1363, 112, 4, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 20 7 32 100000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨1000, [0, 1, 0], [447, 11, -1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 20 7 32 100000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000, [0, -1, 0], [-211, -6, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 20 7 32 100000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨10000000000000000, [1, 0, 0], [5688693508864123, -136287764362126, 6738478192451, 98279274493, 515986051, 669931337, 8367185], [-1167828, 54313, 3926]⟩
private theorem hp3_4 : posOK 20 7 32 100000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨100000000000000000000, [-1, 0, 0], [-43169291980927755660, 2084859212554313102, -29385835517484067, 1017140364337679, 100085048601453, -1174631467872, 192561916998], [15235359, -136384838, 15235359]⟩
private theorem hp3_5 : posOK 20 7 32 100000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨1000000000000000000, [-5, -8, 8], [-4817969502128574303, 86969540795462014, 4147921805839124, -188046678251610, -17756227649885, -404118332039, -5431514941], [46573105, 46573132, 503356]⟩
private theorem hp3_6 : posOK 20 7 32 100000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨10000000000000000, [5, 8, -8], [48237995343471104, -866627368114094, -41317756991846, 1888963646604, 178009477114, 4064660560, 55489158], [-480932, -458916, 0]⟩
private theorem hp3_7 : posOK 20 7 32 100000000 w3 c3_7 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7]
private theorem ha3 : AllPos 20 7 32 100000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, trivial⟩
private theorem hn3_0 : cutsNo 20 7 32 1 [13, 24, 25, 26, 27, 30, 31, 32] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(374845, 377794), (2951764, 2957076), (6168078, 6170443)]
private theorem hw4 : winOK 20 7 22 100000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨10000000000000000, [0, 0, 1], [921202477725146, 79860637639464, 1326392591341, -136093037232, -11201573353, -378563174, -4982404], [251458, 20123, 861]⟩
private theorem hp4_0 : posOK 20 7 22 100000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨100000000, [0, 0, -1], [-9200374, -797993, -13232, 1363, 112, 4, 0], [0, 0, 0]⟩
private theorem hp4_1 : posOK 20 7 22 100000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨1000000000000000, [0, 1, 0], [339906097203198, 5689854464495, -804006214964, 3911942051, 1075429856, -28776071, -320442], [92418, -6767, 203]⟩
private theorem hp4_2 : posOK 20 7 22 100000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨10000000000000000, [0, -1, 0], [-3392059230739523, -56530015986855, 8059456440837, -38098669870, -10700582299, 290580736, 3345409], [-917944, 74046, 4336]⟩
private theorem hp4_3 : posOK 20 7 22 100000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨100000000000000000, [1, 0, 0], [56871774557590814, -1363675526390205, 67342786663125, 980582859958, 5043559217, 6693206949, 83366567], [-11690909, 543720, 39284]⟩
private theorem hp4_4 : posOK 20 7 22 100000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨10000000000000000, [-1, 0, 0], [-5679787819827169, 136756483820704, -6713811580007, -96981091406, -447668147, -666344531, -8187851], [1175523, -47550, 2892]⟩
private theorem hp4_5 : posOK 20 7 22 100000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨100000000000000000, [7, 12, -12], [695050199246816166, -12321985843273824, -653670020152676, 27831937193818, 2666976871965, 57589535652, 788965728], [-1338772, -7138635, 0]⟩
private theorem hp4_6 : posOK 20 7 22 100000 w4 c4_6 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6]
private theorem ha4 : AllPos 20 7 22 100000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, trivial⟩
private theorem hn4_0 : cutsNo 20 7 22 1 [22] s4 = true := by decide +kernel
private def w5 : List (ℤ × ℤ) := [(374778, 377861), (2951643, 2957196), (6168024, 6170497)]
private theorem hw5 : winOK 20 7 23 100000 w5 = true := by decide +kernel
private def c5_0 : ECert := ⟨1000000000000000, [0, 0, 1], [92122558693931, 7986185254025, 132645642542, -13608967955, -1120139659, -37855388, -498194], [25147, 2012, 86]⟩
private theorem hp5_0 : posOK 20 7 23 100000 w5 c5_0 = true := by decide +kernel
private def c5_1 : ECert := ⟨100000000, [0, 0, -1], [-9200035, -797975, -13231, 1363, 112, 4, 0], [0, 0, 0]⟩
private theorem hp5_1 : posOK 20 7 23 100000 w5 c5_1 = true := by decide +kernel
private def c5_2 : ECert := ⟨10000000000000, [0, 1, 0], [3399244131545, 56908186865, -8039554877, 39146132, 10755704, -287687, -3201], [924, -68, 2]⟩
private theorem hp5_2 : posOK 20 7 23 100000 w5 c5_2 = true := by decide +kernel
private def c5_3 : ECert := ⟨1000, [0, -1, 0], [-211, -6, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp5_3 : posOK 20 7 23 100000 w5 c5_3 = true := by decide +kernel
private def c5_4 : ECert := ⟨1000000000000000, [1, 0, 0], [568732914475795, -13635956928130, 673469885799, 9808039730, 50551960, 66938179, 833971], [-116896, 5437, 393]⟩
private theorem hp5_4 : posOK 20 7 23 100000 w5 c5_4 = true := by decide +kernel
private def c5_5 : ECert := ⟨100000000000000, [-1, 0, 0], [-56795843062056, 1367671959474, -67132481030, -969514238, -4461073, -6662626, -81838], [11754, -475, 29]⟩
private theorem hp5_5 : posOK 20 7 23 100000 w5 c5_5 = true := by decide +kernel
private def c5_6 : ECert := ⟨100000000000000000, [7, 12, -12], [695061061696520550, -12321414110776993, -653639928783121, 27833521046830, 2667060234810, 57593910553, 789184466], [-1340027, -7138323, 0]⟩
private theorem hp5_6 : posOK 20 7 23 100000 w5 c5_6 = true := by decide +kernel
private def s5 : List ECert := [c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6]
private theorem ha5 : AllPos 20 7 23 100000 w5 s5 := by
  simp only [s5, AllPos]
  exact ⟨hp5_0, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, trivial⟩
private theorem hn5_0 : cutsNo 20 7 23 1 [23] s5 = true := by decide +kernel
private def w6 : List (ℤ × ℤ) := [(3743117, 3783294), (29507997, 29580392), (61676490, 61708710)]
private theorem hw6 : winOK 20 7 30 1000000 w6 = true := by decide +kernel
private def c6_0 : ECert := ⟨10000000000, [0, 0, 1], [1182471241, 93611622, 2050127, -98002, -9197, -273, 0], [0, 0, 0]⟩
private theorem hp6_0 : posOK 20 7 30 1000000 w6 c6_0 = true := by decide +kernel
private def c6_1 : ECert := ⟨100000000, [0, 0, -1], [-9197693, -797852, -13224, 1363, 112, 4, 0], [0, 0, 0]⟩
private theorem hp6_1 : posOK 20 7 30 1000000 w6 c6_1 = true := by decide +kernel
private def c6_2 : ECert := ⟨1000, [0, 1, 0], [447, 11, -1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp6_2 : posOK 20 7 30 1000000 w6 c6_2 = true := by decide +kernel
private def c6_3 : ECert := ⟨1000, [0, -1, 0], [-211, -6, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp6_3 : posOK 20 7 30 1000000 w6 c6_3 = true := by decide +kernel
private def c6_4 : ECert := ⟨1000000000000000, [1, 0, 0], [568838789668015, -13630384755151, 673763166450, 9823472661, 51364169, 66980825, 836103], [-116808, 5432, 393]⟩
private theorem hp6_4 : posOK 20 7 30 1000000 w6 c6_4 = true := by decide +kernel
private def c6_5 : ECert := ⟨1000000000000000, [-1, 0, 0], [-431697690023499, 20848340429100, -293871519633, 10170705651, 1000814018, -11748241, 1925523], [152, -1364, 152]⟩
private theorem hp6_5 : posOK 20 7 30 1000000 w6 c6_5 = true := by decide +kernel
private def c6_6 : ECert := ⟨10000000000, [-1, -2, 2], [-10628499545, 183049415, 12038506, -446385, -44306, -845, -12], [0, 0, 0]⟩
private theorem hp6_6 : posOK 20 7 30 1000000 w6 c6_6 = true := by decide +kernel
private def c6_7 : ECert := ⟨10000000000000000, [-5, -8, 8], [-48180840793915685, 869635135481426, 41476046999020, -1880633597479, -177571057181, -4041644553, -54338223], [465685, 465685, 5038]⟩
private theorem hp6_7 : posOK 20 7 30 1000000 w6 c6_7 = true := by decide +kernel
private def c6_8 : ECert := ⟨10000000000000000, [1, 2, -2], [10839030811716953, -171968734995792, -11455312494720, 477078835740, 45920919438, 929918319, 15842255], [0, -122162, 0]⟩
private theorem hp6_8 : posOK 20 7 30 1000000 w6 c6_8 = true := by decide +kernel
private def s6 : List ECert := [c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8]
private theorem ha6 : AllPos 20 7 30 1000000 w6 s6 := by
  simp only [s6, AllPos]
  exact ⟨hp6_0, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, trivial⟩
private theorem hn6_0 : cutsNo 20 7 30 1 [28, 29] s6 = true := by decide +kernel

/-- `n(20, 14) ≥ 99319148`. -/
public theorem lower_20_14 : Cage.LowerBound 20 14 99319148 :=
  lower_of_no_evenExcess 20 7 64 99319148 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 33, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19] ++ ([12, 20, 21] ++ ([13, 24, 25, 26, 27, 30, 31, 32] ++ ([22] ++ ([23] ++ [28, 29])))) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw5 rfl ha5 hn5_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw6 rfl ha6 hn6_0 he h

end LeapsInBounds.Proofs.CageEven
