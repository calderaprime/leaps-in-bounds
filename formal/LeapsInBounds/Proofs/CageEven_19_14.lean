module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(19, 14) ≥ M + 58 = 72025944`

A graph of this kind with at most `M + 57` vertices, `M = 72025886`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 56 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 4 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(35508, 35795), (279635, 280149), (584341, 584571)]
private theorem hw1 : winOK 19 7 19 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000, [0, 0, 1], [926463091273347, 84407899894899, 1471011869932, -160687540273, -13925316635, -496035253, -6870713], [368834, 31086, 1401]⟩
private theorem hp1_0 : posOK 19 7 19 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000, [0, 0, -1], [-925287925255143, -84342627749154, -1467386911890, 160888887741, 13936503214, 496655135, 6903345], [-366677, -29651, 0]⟩
private theorem hp1_1 : posOK 19 7 19 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 19 7 19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(3547979194, 3582297156), (27958319224, 28020158026), (58431862778, 58459383621)]
private theorem hw2 : winOK 19 7 23 1000000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000, [0, 0, 1], [92656916, 8441378, 147134, -16067, -1392, -50, -1], [0, 0, 0]⟩
private theorem hp2_0 : posOK 19 7 23 1000000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000, [0, 0, -1], [-9251290, -843338, -14669, 1609, 139, 5, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 19 7 23 1000000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨10000000000000, [0, 1, 0], [3404988493825, 59770922416, -8945129795, 47245559, 13361505, -375610, -4343], [1343, -104, 3]⟩
private theorem hp2_2 : posOK 19 7 23 1000000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, -1, 0], [-212, -6, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 19 7 23 1000000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨10000000000000000, [1, 0, 0], [5677656403532385, -143672809884131, 7502225083462, 115003492850, 650548027, 876450276, 11466158], [-1701321, 84089, 6388]⟩
private theorem hp2_4 : posOK 19 7 23 1000000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨1000000000000000, [-1, 0, 0], [-566850513773243, 14418121828864, -747398546603, -11343463596, -56340267, -87162208, -1121205], [171167, -7299, 470]⟩
private theorem hp2_5 : posOK 19 7 23 1000000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨10000000000000000, [-1, -2, 2], [-10618225850617517, 193862476154381, 13380926447093, -528043595801, -55067218671, -1108605511, -16064861], [-227554, 205558, 9043]⟩
private theorem hp2_6 : posOK 19 7 23 1000000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨10000000000000000000000, [1, 2, -2], [10626730373854547290177, -193389910898923798209, -13354670885831749006, 529502359063394165, 55148239662534416, 1113093198505019, 16301010059787], [240891431857, -197169783628, -901876884]⟩
private theorem hp2_7 : posOK 19 7 23 1000000000 w2 c2_7 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7]
private theorem ha2 : AllPos 19 7 23 1000000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, trivial⟩
private theorem hn2_0 : cutsNo 19 7 23 1 [12, 20, 21, 22, 23] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(3555427778, 3574824864), (27971767734, 28006720068), (58437852153, 58453407404)]
private theorem hw3 : winOK 19 7 13 1000000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000, [0, 0, 1], [92618098, 8439224, 147014, -16074, -1393, -50, -1], [0, 0, 0]⟩
private theorem hp3_0 : posOK 19 7 13 1000000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000, [0, 0, -1], [-9255248, -843558, -14681, 1608, 139, 5, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 19 7 13 1000000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨10000000000000, [0, 1, 0], [3402859783406, 59652635938, -8951698785, 46880462, 13341231, -376733, -4402], [1346, -104, 3]⟩
private theorem hp3_2 : posOK 19 7 13 1000000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000000000000000, [0, -1, 0], [-339812992576213, -5938985839460, 896629645897, -4606953102, -1329618393, 37922827, 453298], [-133535, 11454, 706]⟩
private theorem hp3_3 : posOK 19 7 13 1000000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨100000000000000, [1, 0, 0], [56758625767217, -1437724634389, 74966885628, 1146959756, 6334650, 8755037, 114163], [-17035, 842, 64]⟩
private theorem hp3_4 : posOK 19 7 13 1000000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨100000000000000000, [-1, 0, 0], [-56713634020709473, 1440224193245632, -74828029161940, -1139245842090, -5906151494, -8731300044, -112914162], [17119692, -761953, 16900]⟩
private theorem hp3_5 : posOK 19 7 13 1000000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000000000000000, [5, 8, -8], [481728247624899488301, -9178858312736903529, -459527672373031367, 22309945249399667, 2211314458564669, 53226185309384, 763438528387], [-7382024004, -7077527061, 0]⟩
private theorem hp3_6 : posOK 19 7 13 1000000000 w3 c3_6 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6]
private theorem ha3 : AllPos 19 7 13 1000000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, trivial⟩
private theorem hn3_0 : cutsNo 19 7 13 1 [13] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(3547233, 3583046), (27956973, 28021503), (58431262, 58459983)]
private theorem hw4 : winOK 19 7 24 1000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨10000000000000000, [0, 0, 1], [1187817665436899, 98927592249015, 2277660144152, -115874119608, -11436088146, -358147674, 386527], [41082, 41082, 974]⟩
private theorem hp4_0 : posOK 19 7 24 1000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨100000000, [0, 0, -1], [-9250884, -843315, -14668, 1609, 139, 5, 0], [0, 0, 0]⟩
private theorem hp4_1 : posOK 19 7 24 1000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨1000, [0, 1, 0], [479, 12, -1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp4_2 : posOK 19 7 24 1000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨1000, [0, -1, 0], [-212, -6, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp4_3 : posOK 19 7 24 1000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨1000000000000000, [1, 0, 0], [567783370467360, -14366295965521, 750277233232, 11503388794, 65223658, 87654384, 1147108], [-170111, 8408, 639]⟩
private theorem hp4_4 : posOK 19 7 24 1000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨1000000000000000, [-1, 0, 0], [-430664254891085, 21984027029759, -327070783866, 12007894577, 1240745479, -15311901, 2660387], [248, -2093, 248]⟩
private theorem hp4_5 : posOK 19 7 24 1000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨10000000000000000, [2, 3, -3], [18777262653383954, -362013704069569, -16286032509160, 851469385992, 83031778775, 2106987256, 30138473], [-490733, -255562, 0]⟩
private theorem hp4_6 : posOK 19 7 24 1000000 w4 c4_6 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6]
private theorem ha4 : AllPos 19 7 24 1000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, trivial⟩
private theorem hn4_0 : cutsNo 19 7 24 1 [24] s4 = true := by decide +kernel
private def w5 : List (ℤ × ℤ) := [(354424, 358605), (2795158, 2802689), (5842885, 5846239)]
private theorem hw5 : winOK 19 7 28 100000 w5 = true := by decide +kernel
private def c5_0 : ECert := ⟨1000000000, [0, 0, 1], [118800634, 9893807, 227824, -11584, -1143, -36, 0], [0, 0, 0]⟩
private theorem hp5_0 : posOK 19 7 28 100000 w5 c5_0 = true := by decide +kernel
private def c5_1 : ECert := ⟨100000000000000000, [0, 0, -1], [-9249308347351629, -843227876745737, -14662846150088, 1609501303250, 139399056082, 4968435756, 69132605], [-3664369, -296527, 0]⟩
private theorem hp5_1 : posOK 19 7 28 100000 w5 c5_1 = true := by decide +kernel
private def c5_2 : ECert := ⟨1000, [0, 1, 0], [479, 12, -1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp5_2 : posOK 19 7 28 100000 w5 c5_2 = true := by decide +kernel
private def c5_3 : ECert := ⟨1000, [0, -1, 0], [-212, -6, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp5_3 : posOK 19 7 28 100000 w5 c5_3 = true := by decide +kernel
private def c5_4 : ECert := ⟨10000000000000000, [1, 0, 0], [5678549160540553, -143623214484699, 7504980459242, 115156535075, 659049798, 876921348, 11490948], [-1700244, 84036, 6386]⟩
private theorem hp5_4 : posOK 19 7 28 100000 w5 c5_4 = true := by decide +kernel
private def c5_5 : ECert := ⟨100000000000000000, [-1, 0, 0], [-43065305799544064, 2198465051379171, -32703636017389, 1200982080900, 124085173034, -1530597880, 266069792], [24799, -209268, 24799]⟩
private theorem hp5_5 : posOK 19 7 28 100000 w5 c5_5 = true := by decide +kernel
private def c5_6 : ECert := ⟨1000000000, [-1, -2, 2], [-1061728838, 19391455, 1338382, -52788, -5506, -111, -2], [0, 0, 0]⟩
private theorem hp5_6 : posOK 19 7 28 100000 w5 c5_6 = true := by decide +kernel
private def c5_7 : ECert := ⟨10000000000000000, [-5, -8, 8], [-48126584898887899, 920454175294219, 46095433050432, -2223070319690, -220691218714, -5298227555, -75059858], [718187, 718187, 8188]⟩
private theorem hp5_7 : posOK 19 7 28 100000 w5 c5_7 = true := by decide +kernel
private def s5 : List ECert := [c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7]
private theorem ha5 : AllPos 19 7 28 100000 w5 s5 := by
  simp only [s5, AllPos]
  exact ⟨hp5_0, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, trivial⟩
private theorem hn5_0 : cutsNo 19 7 28 1 [25, 26, 27, 28] s5 = true := by decide +kernel

/-- `n(19, 14) ≥ 72025944`. -/
public theorem lower_19_14 : Cage.LowerBound 19 14 72025944 :=
  lower_of_no_evenExcess 19 7 56 72025944 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 29, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19] ++ ([12, 20, 21, 22, 23] ++ ([13] ++ ([24] ++ [25, 26, 27, 28]))) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw5 rfl ha5 hn5_0 he h

end LeapsInBounds.Proofs.CageEven
