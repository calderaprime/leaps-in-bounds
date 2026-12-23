module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(15, 16) ≥ M + 60 = 227044530`

A graph of this kind with at most `M + 59` vertices, `M = 227044470`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 58 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 2), (819031, 821172), (2798841, 2801158), (4779455, 4780343)]
private theorem hw1 : winOK 15 8 24 100000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000000, [0, 0, 0, 1], [744225132129485701, 92934679443033369, 4014499726820127, -82136771816766, -25005582907283, -1864156540484, -70212301371, -767857921], [14378574, 14378575, 89653]⟩
private theorem hp1_0 : posOK 15 8 24 100000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000000000, [0, 0, 0, -1], [-66030921181649763, -8694069145027949, -358635789008686, 11271826801889, 2718992317977, 202012804087, 8130033086, 150706047], [-6666974, -1065056, -37634]⟩
private theorem hp1_1 : posOK 15 8 24 100000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 15 8 24 [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 700), (818809597, 821392922), (2798601566, 2801397736), (4779363716, 4780433765)]
private theorem hw2 : winOK 15 8 29 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000000000, [0, 1, 0, 1], [50013695020462109, 8833937577223, 8486725119719, 8461924331582, -650634375306, 9733092, 691701, 46114], [-229688, -238179, 64842]⟩
private theorem hp2_0 : posOK 15 8 29 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000000000000000000, [0, -1, 0, -1], [-499399177900153858, -35642144148930, -81102883226694, -84350344909949, 6525550231754, 1274010270, 90564953, 6037787], [2376125, 2376124, -648351]⟩
private theorem hp2_1 : posOK 15 8 29 100000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 15 8 29 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 8), (8188540, 8213485), (27986497, 28013497), (47793820, 47804155)]
private theorem hw3 : winOK 15 8 28 1000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨10000000000, [0, 0, 0, 1], [744313052, 92940958, 4014948, -82105, -25003, -1864, -70, -1], [0, 0, 0]⟩
private theorem hp3_0 : posOK 15 8 28 1000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨10000000000000000, [0, 0, 0, -1], [-660274407014242, -86938205194011, -3586180291015, 112730954784, 27190829464, 2020192755, 81304930, 1507367], [-66646, -10650, -376]⟩
private theorem hp3_1 : posOK 15 8 28 1000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3132584, 160272, -7393, -237, 47, 2, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 15 8 28 1000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨100000000, [0, 0, -1, 0], [-24216971, -1094944, 110201, 4956, -284, -7, 1, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 15 8 28 1000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨1000000000000000000, [0, 1, 0, 0], [434081961878917998, -8607448814132483, -273891323816838, 95882299741717, -3787977821863, 202065404573, 8133770144, 150955186], [-8985673, -3448091, 610736]⟩
private theorem hp3_4 : posOK 15 8 28 1000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-425015785291665980, 9255031305132038, 320147468132247, -92578281780893, 4023973375597, -185214365718, -6935834554, -71092611], [3812106, 3812105, -639341]⟩
private theorem hp3_5 : posOK 15 8 28 1000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [25815793632032604, -1100459165070953, 101951333450173, -3488738730768, 368311794753, -6955189481, 1102741268, 18178436], [-4313788, 450565, -40459]⟩
private theorem hp3_6 : posOK 15 8 28 1000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨10000000000000000, [-1, 0, 0, 0], [-1894775264279654, 159103352511335, -6691030944838, 599166418620, -18953568320, 1972058685, -19524819, 4232108], [1707, -14618, 1707]⟩
private theorem hp3_7 : posOK 15 8 28 1000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨1000000000000000000, [-5, -2, -6, 6], [-3213582900373968022, 58863030808955498, 4225333614448622, 213219611811073, -44108149453290, -1686261386285, -54056011448, -1026741022], [1153679, 3520262, 2489347]⟩
private theorem hp3_8 : posOK 15 8 28 1000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨10000000000000000, [-2, 2, -1, -2], [-98515883742811, -226481477003960, -21381326599503, 3382125227491, -120133228592, 9002346904, 231016101, 5282983], [21605, -154088, 21605]⟩
private theorem hp3_9 : posOK 15 8 28 1000000 w3 c3_9 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9]
private theorem ha3 : AllPos 15 8 28 1000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, trivial⟩
private theorem hn3_0 : cutsNo 15 8 28 2 [14, 26, 28] s3 = true := by decide +kernel

/-- `n(15, 16) ≥ 227044530`. -/
public theorem lower_15_16 : Cage.LowerBound 15 16 227044530 :=
  lower_of_no_evenExcess 15 8 58 227044530 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 30, e ∈ [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24] ++ ([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29] ++ [14, 26, 28]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
