module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(5, 16) ≥ M + 28 = 43718`

A graph of this kind with at most `M + 27` vertices, `M = 43690`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 26 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 2 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 220334), (222130560, 246654093), (786621999, 813157669), (1360531899, 1370683447)]
private theorem hw1 : winOK 5 8 12 100000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [10451439112, 3641856777, 456233107, -63918132, -43965973, -10374305, -1236178, -31289], [11462, 11462, 242]⟩
private theorem hp1_0 : posOK 5 8 12 100000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000000, [0, 0, 0, -1], [-9296042387322, -3353758670867, -384290223804, 81864155835, 48442817851, 11481514617, 1500316300, 84215978], [-20670162, -9097710, -1038011]⟩
private theorem hp1_1 : posOK 5 8 12 100000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 5 8 12 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 549696), (2282078981, 2404601029), (7933421935, 8066028371), (13631288855, 13682031136)]
private theorem hw2 : winOK 5 8 6 1000000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000000, [0, 0, 0, 1], [1033102787, 361228372, 44890529, -6572526, -4441705, -1048674, -126344, -3684], [1145, 1145, 26]⟩
private theorem hp2_0 : posOK 5 8 6 1000000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000, [0, 0, 0, -1], [-9359771, -3369739, -388286, 80862, 48191, 11419, 1486, 81], [-21, -9, -1]⟩
private theorem hp2_1 : posOK 5 8 6 1000000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000000000000, [0, 0, 1, 0], [34696528935568, 4954105993741, -918455327487, -43109033863, 78044471808, 10656525415, -79170887, 289451656], [0, -2055493, -13365338]⟩
private theorem hp2_2 : posOK 5 8 6 1000000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, 0, -1, 0], [-141, -30, 14, 2, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 5 8 6 1000000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨1000000000, [0, 1, 0, 0], [412700469, -29927490, -743095, 3790716, -481778, 117449, 15626, 967], [-261, -157, 169]⟩
private theorem hp2_4 : posOK 5 8 6 1000000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000, [0, -1, 0, 0], [-39415119, 3455886, 190440, -350031, 55414, -9960, -1139, -12], [17, 17, -18]⟩
private theorem hp2_5 : posOK 5 8 6 1000000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨100000000000000, [1, 0, 0, 0], [23179269883819, -3205138663354, 1136303197406, -122229651495, 51448904243, -2804140450, 1948921978, 84466761], [-80264993, 27178564, -11000577]⟩
private theorem hp2_6 : posOK 5 8 6 1000000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨100000000000, [-1, 0, 0, 0], [-16187423059, 4953029088, -699357251, 231361976, -24239467, 9524993, -348140, 235569], [5712, -10944, 5712]⟩
private theorem hp2_7 : posOK 5 8 6 1000000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨100000000000, [-2, -1, -2, 2], [-118690332906, 11135759872, 1640822696, 96036742, -230862676, -31438309, -3784575, -109435], [28232, 28232, 18713]⟩
private theorem hp2_8 : posOK 5 8 6 1000000000 w2 c2_8 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8]
private theorem ha2 : AllPos 5 8 6 1000000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, trivial⟩
private theorem hn2_0 : cutsNo 5 8 6 2 [6] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 2587093), (2211198558, 2476918216), (7854953521, 8142459396), (13600950192, 13710933026)]
private theorem hw3 : winOK 5 8 13 1000000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000, [0, 0, 0, 1], [104715059, 36467705, 4574458, -636204, -438915, -103557, -12316, -304], [115, 115, 2]⟩
private theorem hp3_0 : posOK 5 8 13 1000000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000000000000, [0, 0, 0, -1], [-92854045947, -33510927383, -3836242636, 820310184, 484846960, 114918867, 15027646, 847013], [-205600, -90943, -10381]⟩
private theorem hp3_1 : posOK 5 8 13 1000000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨100000000000000, [0, 0, 1, 0], [35531624606098, 5162463263494, -865857355795, -29884330612, 81352453262, 11460637303, 111152672, 327700629], [0, -1643178, -13747057]⟩
private theorem hp3_2 : posOK 5 8 13 1000000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨100000, [0, 0, -1, 0], [-26422, -2888, 1435, 172, -46, -3, 2, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 5 8 13 1000000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨100000000000000, [0, 1, 0, 0], [42199283264565, -2761169897188, -16313255740, 393539896525, -44591345104, 12640977019, 1774702950, 139306028], [-23500814, -16719998, 17017614]⟩
private theorem hp3_4 : posOK 5 8 13 1000000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨10000000000, [0, -1, 0, 0], [-3826172871, 374433896, 26344992, -33173285, 5999004, -884627, -87561, 4099], [1630, 1630, -1768]⟩
private theorem hp3_5 : posOK 5 8 13 1000000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨10000000000, [1, 0, 0, 0], [2395814817, -300989164, 118540574, -11001585, 5450741, -205273, 212796, 12005], [-8128, 2660, -1072]⟩
private theorem hp3_6 : posOK 5 8 13 1000000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨10000000000, [-1, 0, 0, 0], [-1576747554, 505755617, -67321017, 23786693, -2262352, 992955, -25247, 25482], [596, -1144, 596]⟩
private theorem hp3_7 : posOK 5 8 13 1000000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨100000000, [2, -2, 1, 2], [15494436, 10840192, 2172911, -1234358, 174287, -42929, -2673, 22], [36, 75, -60]⟩
private theorem hp3_8 : posOK 5 8 13 1000000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨10000000000, [-1, 0, -1, 1], [-3906814521, 398137401, 76022701, 23171015, -14099626, -1019502, -119313, -2269], [1919, 227, 1919]⟩
private theorem hp3_9 : posOK 5 8 13 1000000000 w3 c3_9 = true := by decide +kernel
private def c3_10 : ECert := ⟨1000000000, [-2, -4, -3, 4], [-2492061900, 242186420, 41392403, -10150267, -2246371, -912521, -92418, -4274], [1019, 1019, -205]⟩
private theorem hp3_10 : posOK 5 8 13 1000000000 w3 c3_10 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9, c3_10]
private theorem ha3 : AllPos 5 8 13 1000000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, trivial⟩
private theorem hn3_0 : cutsNo 5 8 13 2 [7, 13] s3 = true := by decide +kernel

/-- `n(5, 16) ≥ 43718`. -/
public theorem lower_5_16 : Cage.LowerBound 5 16 43718 :=
  lower_of_no_evenExcess 5 8 26 43718 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 14, e ∈ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12] ++ ([6] ++ [7, 13]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
