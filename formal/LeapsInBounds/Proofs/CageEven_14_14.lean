module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(14, 14) ≥ M + 40 = 10458126`

A graph of this kind with at most `M + 39` vertices, `M = 10458086`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 38 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 3 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(2547693, 2602047), (20165459, 20263399), (42188907, 42232496)]
private theorem hw1 : winOK 14 7 19 1000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000000, [0, 0, 1], [12291315008495190, 1382571090221298, 42817080538605, -3187976218677, -424638649298, -18161651320, 31347786], [5606448, 5606448, 181428]⟩
private theorem hp1_0 : posOK 14 7 19 1000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000000, [0, 0, -1], [-96300193173260, -11778583901340, -270700901394, 43992322923, 5177739330, 252868332, 4775976], [-368154, -40063, 0]⟩
private theorem hp1_1 : posOK 14 7 19 1000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 14 7 19 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(255339281, 259630148), (2017577962, 2025309825), (4219350893, 4222791892)]
private theorem hw2 : winOK 14 7 15 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000000000, [0, 0, 1], [965898529266, 118008541665, 2724126435, -438607035, -51676133, -2520931, -47206], [3724, 428, 26]⟩
private theorem hp2_0 : posOK 14 7 15 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000, [0, 0, -1], [-9634372, -1178193, -27096, 4397, 518, 25, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 14 7 15 100000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨1000000000, [0, 1, 0], [344350127, 7960104, -1698155, 14773, 4928, -187, -3], [1, 0, 0]⟩
private theorem hp2_2 : posOK 14 7 15 100000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, -1, 0], [-215, -8, 2, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 14 7 15 100000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨10000000000000000, [1, 0, 0], [5606736661892579, -196368313341632, 14352869099439, 298218452918, 2961538678, 4429982611, 77020886], [-16222896, 1167089, 119339]⟩
private theorem hp2_4 : posOK 14 7 15 100000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨10000000000000, [-1, 0, 0], [-5590698423207, 197602029422, -14258008085, -290921872, -2400464, -4387041, -73954], [16413, -960, 88]⟩
private theorem hp2_5 : posOK 14 7 15 100000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨1000000000000000000, [1, 2, -2], [1054804441884027949, -27425237427537089, -2514068636895077, 146456984998022, 20438584970160, 570293894195, 11531637760], [158682529, -266640602, -1688602]⟩
private theorem hp2_6 : posOK 14 7 15 100000000 w2 c2_6 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6]
private theorem ha2 : AllPos 14 7 15 100000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, trivial⟩
private theorem hn2_0 : cutsNo 14 7 15 1 [4, 15] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(25675, 25821), (202014, 202275), (422048, 422166)]
private theorem hw3 : winOK 14 7 5 10000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000, [0, 0, 1], [96504377, 11794292, 271909, -43899, -5171, -252, -5], [0, 0, 0]⟩
private theorem hp3_0 : posOK 14 7 5 10000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000, [0, 0, -1], [-9645223, -1179028, -27160, 4392, 517, 25, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 14 7 5 10000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨1000000000, [0, 1, 0], [343764765, 7915059, -1701618, 14506, 4907, -188, -3], [1, 0, 0]⟩
private theorem hp3_2 : posOK 14 7 5 10000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨100000000000000, [0, -1, 0], [-34333001164999, -788161584341, 170419013029, -1430863020, -489220946, 18931612, 286800], [-125696, 15843, 1320]⟩
private theorem hp3_3 : posOK 14 7 5 10000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨1000000000000000, [1, 0, 0], [560176823145822, -19675046320465, 1432347040440, 29595827174, 278771062, 441667560, 7607075], [-1627763, 117107, 11960]⟩
private theorem hp3_4 : posOK 14 7 5 10000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨10000000000000, [-1, 0, 0], [-5597778533404, 197057364671, -14299864666, -294142877, -2648092, -4405994, -75308], [16430, -1021, 32]⟩
private theorem hp3_5 : posOK 14 7 5 10000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000000000, [7, 12, -12], [688558397345673, -18448986847232, -1367233669618, 90677614168, 12279030958, 385426545, 7614303], [-65836, -148696, 0]⟩
private theorem hp3_6 : posOK 14 7 5 10000 w3 c3_6 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6]
private theorem ha3 : AllPos 14 7 5 10000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, trivial⟩
private theorem hn3_0 : cutsNo 14 7 5 1 [5] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(255481825, 259486632), (2017835909, 2025052311), (4219465863, 4222677461)]
private theorem hw4 : winOK 14 7 14 100000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨1000000000, [0, 0, 1], [96582792, 11800313, 272371, -43864, -5168, -252, -5], [0, 0, 0]⟩
private theorem hp4_0 : posOK 14 7 14 100000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨100000000, [0, 0, -1], [-9635446, -1178276, -27102, 4397, 518, 25, 0], [0, 0, 0]⟩
private theorem hp4_1 : posOK 14 7 14 100000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨1000000000, [0, 1, 0], [344291742, 7955611, -1698501, 14746, 4926, -187, -3], [1, 0, 0]⟩
private theorem hp4_2 : posOK 14 7 14 100000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨1000, [0, -1, 0], [-215, -8, 2, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp4_3 : posOK 14 7 14 100000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨1000000000000000, [1, 0, 0], [560623992362062, -19640651641329, 1434993014409, 29799249492, 294416131, 442865232, 7692589], [-1622835, 116749, 11937]⟩
private theorem hp4_4 : posOK 14 7 14 100000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨10000000000000000, [-1, 0, 0], [-5591344725354539, 197552306539463, -14261827334461, -291215912136, -2423059950, -4388771192, -74077342], [16420041, -960184, 87864]⟩
private theorem hp4_5 : posOK 14 7 14 100000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨1000000000000000, [-1, -2, 2], [-1053378984919144, 27534936197568, 2522508238343, -145807674408, -20388669134, -566475956, -11259044], [-136649, 282383, 16907]⟩
private theorem hp4_6 : posOK 14 7 14 100000000 w4 c4_6 = true := by decide +kernel
private def c4_7 : ECert := ⟨10000000000000000000, [1, 2, -2], [10547493135826670351, -274294860362750726, -25143956854359249, 1464317793506259, 204366495254650, 5701460634368, 115210966759], [1589472664, -2666816778, -16893806]⟩
private theorem hp4_7 : posOK 14 7 14 100000000 w4 c4_7 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7]
private theorem ha4 : AllPos 14 7 14 100000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, trivial⟩
private theorem hn4_0 : cutsNo 14 7 14 1 [12, 13, 14] s4 = true := by decide +kernel

/-- `n(14, 14) ≥ 10458126`. -/
public theorem lower_14_14 : Cage.LowerBound 14 14 10458126 :=
  lower_of_no_evenExcess 14 7 38 10458126 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 20, e ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19] ++ ([4, 15] ++ ([5] ++ [12, 13, 14])) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h

end LeapsInBounds.Proofs.CageEven
