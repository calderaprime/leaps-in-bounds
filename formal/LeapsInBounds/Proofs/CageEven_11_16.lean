module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(11, 16) ≥ M + 48 = 22222270`

A graph of this kind with at most `M + 47` vertices, `M = 22222222`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 46 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 2 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 332), (58341184, 58816337), (199742684, 200256985), (341322831, 341519647)]
private theorem hw1 : winOK 11 8 23 10000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000, [0, 1, 0, 0], [4305036417544108, -121377951834565, -4660174572054, 2592184997016, -142288016992, 11041783402, 616454102, 15864738], [-1462732, -663970, 176731]⟩
private theorem hp1_0 : posOK 11 8 23 10000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000, [0, -1, 0, 0], [-4201460924839228, 131735332122953, 5695958216260, -2488604678045, 152645099113, -10007043921, -513916146, -6542929], [733824, 733824, -184967]⟩
private theorem hp1_1 : posOK 11 8 23 10000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 11 8 23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 21, 23] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 627), (584753727, 586819590), (1998881651, 2001117724), (3413785487, 3414641196)]
private theorem hw2 : winOK 11 8 10 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000, [0, 0, 0, 1], [70121629, 12402820, 695020, -33818, -10731, -1100, -61, -2], [0, 0, 0]⟩
private theorem hp2_0 : posOK 11 8 10 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000, [0, 0, 0, -1], [58, -12, -1, 0, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 11 8 10 100000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨10000000000000000000, [0, 0, 1, 0], [2481622524393464643, 149029829145255714, -21729451824315932, -1305379930460594, 112026236940596, 3766783397890, -809148618326, -16740723942], [6573448635, -461452419, -70280429]⟩
private theorem hp2_2 : posOK 11 8 10 100000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨100000000, [0, 0, -1, 0], [-24786428, -1487319, 217593, 13084, -1117, -37, 8, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 11 8 10 100000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨100000000000000000000, [0, 1, 0, 0], [42996532615016622033, -1219162662759470290, -47140066404927265, 25868019404438218, -1428260762598968, 109879940304459, 6111246941609, 153802559657], [-14791664195, -6619384590, 1766578625]⟩
private theorem hp2_4 : posOK 11 8 10 100000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨1000000000000, [0, -1, 0, 0], [-429331400204, 12255012942, 477740562, -258046111, 14346009, -1092466, -60485, -1481], [149, 66, -18]⟩
private theorem hp2_5 : posOK 11 8 10 100000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨100000000000000, [1, 0, 0, 0], [25254218218989, -1503503765139, 195724018972, -9353242910, 1389034128, -36739338, 8183501, 175772], [-61338, 8975, -1170]⟩
private theorem hp2_6 : posOK 11 8 10 100000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨100000000000000, [-1, 0, 0, 0], [-25193657257630, 1509560398894, -195118455132, 9413796168, -1382979315, 37344310, -8123540, -170322], [61286, -8995, 1174]⟩
private theorem hp2_7 : posOK 11 8 10 100000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨10000000000000000000, [-1, 0, -1, 1], [-4298718298857239445, 126059771404440922, 9178340281530323, 1909630223691255, -357530990895338, -11023609176687, -614653837644, -15701111190], [619746109, -215254448, 198471222]⟩
private theorem hp2_8 : posOK 11 8 10 100000000 w2 c2_8 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8]
private theorem ha2 : AllPos 11 8 10 100000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, trivial⟩
private theorem hn2_0 : cutsNo 11 8 10 2 [10] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 3027), (583515049, 588059965), (1997538801, 2002458174), (3413271212, 3415153773)]
private theorem hw3 : winOK 11 8 22 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000, [0, 0, 0, 1], [78604025, 13251052, 779843, -25336, -9883, -1015, -53, -1], [0, 0, 0]⟩
private theorem hp3_0 : posOK 11 8 22 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-7004307258593594, -1239496521718648, -69423445998649, 3389682584067, 1073907137139, 110096305934, 6132692533, 155751950], [-10460949, -2231053, -108854]⟩
private theorem hp3_1 : posOK 11 8 22 100000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨1000000, [0, 0, 1, 0], [319708, 22058, -1457, -59, 18, 1, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 11 8 22 100000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨100000000, [0, 0, -1, 0], [-24762809, -1484957, 217829, 13107, -1115, -37, 8, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 11 8 22 100000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨10000000000000000000, [0, 1, 0, 0], [4304621424937650163, -121419451119222381, -4664324554146430, 2591770008773347, -142329496833570, 11037636714094, 616043252070, 15827389008], [-1463991784, -663814286, 176725416]⟩
private theorem hp3_4 : posOK 11 8 22 100000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-420203618239576246, 13167781392994982, 569020359158907, -248918027864223, 15258752994236, -1001279143589, -51448555543, -659470292], [73386778, 73386777, -18496029]⟩
private theorem hp3_5 : posOK 11 8 22 100000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨10000000000000, [1, 0, 0, 0], [2529943262416, -149898205913, 19617625456, -930802294, 139355691, -3628767, 822827, 17984], [-6135, 896, -117]⟩
private theorem hp3_6 : posOK 11 8 22 100000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨100000000000000, [-1, 0, 0, 0], [-18439168031063, 2185008609266, -127573608639, 16168214310, -707598205, 104821658, -1436596, 437582], [506, -2986, 506]⟩
private theorem hp3_7 : posOK 11 8 22 100000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨1000000000000000000, [-1, 0, -1, 1], [-424503203639865793, 13142838134076997, 971517542699059, 196331101813999, -35216357310571, -1048730140226, -56150432353, -1086934624], [19368861, -17238869, 19368884]⟩
private theorem hp3_8 : posOK 11 8 22 100000000 w3 c3_8 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8]
private theorem ha3 : AllPos 11 8 22 100000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, trivial⟩
private theorem hn3_0 : cutsNo 11 8 22 2 [15, 17, 19, 20, 22] s3 = true := by decide +kernel

/-- `n(11, 16) ≥ 22222270`. -/
public theorem lower_11_16 : Cage.LowerBound 11 16 22222270 :=
  lower_of_no_evenExcess 11 8 46 22222270 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 24, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 21, 23] ++ ([10] ++ [15, 17, 19, 20, 22]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
