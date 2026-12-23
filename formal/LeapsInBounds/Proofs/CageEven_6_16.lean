module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(6, 16) ≥ M + 38 = 195350`

A graph of this kind with at most `M + 37` vertices, `M = 195312`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 36 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 3 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 115735), (282996447, 302871762), (989187122, 1010697144), (1702950677, 1711181114)]
private theorem hw1 : winOK 6 8 17 100000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000000, [0, 0, 0, 1], [95380206763534, 28293991308789, 3006922494991, -282611739196, -172696069235, -33554747186, -3300403302, -78551880], [15378138, 15378138, 256006]⟩
private theorem hp1_0 : posOK 6 8 17 100000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000000, [0, 0, 0, -1], [-84936220206486, -26207133823699, -2589720715155, 365988227238, 189354025561, 36866107912, 3941763595, 185518972], [-31932555, -11948461, -1114524]⟩
private theorem hp1_1 : posOK 6 8 17 100000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 6 8 17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 40018), (287063352, 298751374), (993654771, 1006305213), (1704672190, 1709513084)]
private theorem hw2 : winOK 6 8 10 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000000, [0, 0, 0, 1], [9475974398545, 2817104634937, 298244980404, -28747336768, -17366762637, -3374865132, -333828086, -8492123], [1535591, 1535591, 26584]⟩
private theorem hp2_0 : posOK 6 8 10 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000, [0, 0, 0, -1], [43, -26, -3, 0, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 6 8 10 100000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨10000000000, [0, 0, 1, 0], [3408567953, 415435898, -58177431, -2907793, 3145358, 355698, -2132, 6312], [16, 16, -145]⟩
private theorem hp2_2 : posOK 6 8 10 100000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, 0, -1, 0], [-135, -26, 9, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 6 8 10 100000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨10000000000, [0, 1, 0, 0], [4191170539, -241171012, -8917020, 19855654, -2067665, 376462, 40923, 2106], [-434, -255, 181]⟩
private theorem hp2_4 : posOK 6 8 10 100000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000000000, [0, -1, 0, 0], [-40132868920125, 2767311938718, 160388092826, -184308979612, 23522169641, -3199655690, -300004237, -2847933], [2763317, 2763317, -1890878]⟩
private theorem hp2_5 : posOK 6 8 10 100000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨100000000000, [1, 0, 0, 0], [23869547555, -2691333154, 746478961, -65991623, 21519437, -980711, 519935, 19977], [-14063, 3951, -1182]⟩
private theorem hp2_6 : posOK 6 8 10 100000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨1000000000, [-1, 0, 0, 0], [-168167670, 41018893, -4643661, 1223945, -102523, 32195, -866, 522], [6, -15, 6]⟩
private theorem hp2_7 : posOK 6 8 10 100000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨1000000000000, [-3, -1, -3, 3], [-1616079248931, 116221446729, 15195749146, 2063107797, -1492124026, -134461863, -13249125, -322480], [39656, 35209, 39656]⟩
private theorem hp2_8 : posOK 6 8 10 100000000 w2 c2_8 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8]
private theorem ha2 : AllPos 6 8 10 100000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, trivial⟩
private theorem hn2_0 : cutsNo 6 8 10 2 [10] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 5763322), (28590030923, 29992686507), (99238056890, 100756179789), (170418180281, 170999102288)]
private theorem hw3 : winOK 6 8 12 10000000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [9493647466, 2820609383, 298943100, -28608520, -17339027, -3369336, -332749, -8311], [1536, 1536, 26]⟩
private theorem hp3_0 : posOK 6 8 12 10000000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000, [0, 0, 0, -1], [43, -26, -3, 0, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 6 8 12 10000000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3417965, 417317, -57798, -2832, 3161, 359, -2, 6], [0, 0, 0]⟩
private theorem hp3_2 : posOK 6 8 12 10000000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000, [0, 0, -1, 0], [-134, -26, 9, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 6 8 12 10000000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨10000000000000, [0, 1, 0, 0], [4202240225918, -238959141250, -8474412947, 19944110702, -2050049304, 379981876, 41602477, 2219860], [-427623, -256816, 181535]⟩
private theorem hp3_4 : posOK 6 8 12 10000000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨100000000000000, [0, -1, 0, 0], [-39989763986346, 2795926710885, 166142628890, -183156061214, 23752888223, -3154137132, -291223789, -1382425], [2755075, 2755075, -1892792]⟩
private theorem hp3_5 : posOK 6 8 12 10000000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨10000000000000, [1, 0, 0, 0], [2396524003285, -267217164799, 75032079921, -6522467745, 2167298958, -95029928, 52582820, 2095665], [-1407914, 393904, -117820]⟩
private theorem hp3_6 : posOK 6 8 12 10000000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨1000000000, [-1, 0, 0, 0], [-167684744, 41115343, -4624382, 1227792, -101756, 32349, -836, 527], [6, -15, 6]⟩
private theorem hp3_7 : posOK 6 8 12 10000000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨1000000000000, [1, 1, 0, -1], [566526476555, -78507718029, 3729156691, 1640842102, 187631953, 62687220, 12843383, 530920], [-217712, 2546, 4946]⟩
private theorem hp3_8 : posOK 6 8 12 10000000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨100000000000, [0, 1, 1, -1], [62983425215, -1781853346, -1110780407, 169906490, 22486932, 9573204, 504423, 56447], [685, -5226, 685]⟩
private theorem hp3_9 : posOK 6 8 12 10000000000 w3 c3_9 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9]
private theorem ha3 : AllPos 6 8 12 10000000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, trivial⟩
private theorem hn3_0 : cutsNo 6 8 12 2 [11, 12] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(0, 1297685), (2824162768, 3034618389), (9885470389, 10113231928), (17027035636, 17114183206)]
private theorem hw4 : winOK 6 8 18 1000000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨10000000, [0, 0, 0, 1], [954695, 283117, 30104, -2819, -1726, -335, -33, -1], [0, 0, 0]⟩
private theorem hp4_0 : posOK 6 8 18 1000000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨10000000000000000, [0, 0, 0, -1], [-848931288205655, -261984976546241, -25879924598862, 3663346309980, 1894234439048, 368799061656, 39444206668, 1859596057], [-318496747, -119465176, -11145510]⟩
private theorem hp4_1 : posOK 6 8 18 1000000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨100000, [0, 0, 1, 0], [34466, 4231, -566, -26, 32, 4, 0, 0], [0, 0, 0]⟩
private theorem hp4_2 : posOK 6 8 18 1000000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨1000000, [0, 0, -1, 0], [-260610, -25499, 9027, 933, -186, -10, 5, 0], [0, 0, 0]⟩
private theorem hp4_3 : posOK 6 8 18 1000000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨1000000000, [0, 1, 0, 0], [423583409, -23224875, -713132, 2021250, -199660, 39066, 4366, 256], [-41, -26, 18]⟩
private theorem hp4_4 : posOK 6 8 18 1000000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨100000000000, [0, -1, 0, 0], [-39558709829, 2882165678, 183507348, -179677212, 24449031, -3016823, -264772, 3031], [2731, 2731, -1899]⟩
private theorem hp4_5 : posOK 6 8 18 1000000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨100000000000, [1, 0, 0, 0], [24249919833, -2615143693, 761763569, -62941879, 22130074, -859725, 543363, 23869], [-14132, 3906, -1166]⟩
private theorem hp4_6 : posOK 6 8 18 1000000000 w4 c4_6 = true := by decide +kernel
private def c4_7 : ECert := ⟨1000000000000, [-1, 0, 0, 0], [-166201563990, 41411423366, -4565165516, 1239609084, -99399755, 32819787, -745062, 542554], [5914, -15246, 5914]⟩
private theorem hp4_7 : posOK 6 8 18 1000000000 w4 c4_7 = true := by decide +kernel
private def c4_8 : ECert := ⟨10000000000, [-2, -1, -3, 3], [-14132611875, 821235418, 212237268, 11160665, -13343341, -1556739, -102564, -4900], [-188, 620, 309]⟩
private theorem hp4_8 : posOK 6 8 18 1000000000 w4 c4_8 = true := by decide +kernel
private def c4_9 : ECert := ⟨100000000000, [-3, -1, -4, 4], [-181864941872, 11153922882, 2573435737, 241426809, -191092061, -18998679, -1370341, -59271], [749, 6020, 5134]⟩
private theorem hp4_9 : posOK 6 8 18 1000000000 w4 c4_9 = true := by decide +kernel
private def c4_10 : ECert := ⟨10000000000000, [-1, 0, 0, 1], [-650826865885, 708535323890, -13284385038, 10029634587, -2629135364, 10877361, -36927326, 5227587], [53708, 36978, 53708]⟩
private theorem hp4_10 : posOK 6 8 18 1000000000 w4 c4_10 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10]
private theorem ha4 : AllPos 6 8 18 1000000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, trivial⟩
private theorem hn4_0 : cutsNo 6 8 18 2 [18] s4 = true := by decide +kernel

/-- `n(6, 16) ≥ 195350`. -/
public theorem lower_6_16 : Cage.LowerBound 6 16 195350 :=
  lower_of_no_evenExcess 6 8 36 195350 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 19, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17] ++ ([10] ++ ([11, 12] ++ [18])) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h

end LeapsInBounds.Proofs.CageEven
