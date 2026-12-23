module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(16, 16) ≥ M + 84 = 366127316`

A graph of this kind with at most `M + 83` vertices, `M = 366127232`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 82 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 2 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 2), (877329, 880031), (2998538, 3001462), (5120760, 5121881)]
private theorem hw1 : winOK 16 8 36 100000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000000, [0, 0, 0, 1], [737688618604437659, 86488979537624857, 3502865905073165, -65356048527648, -18879367882438, -1317059740797, -46387048619, -474269602], [7725162, 7725163, 44921]⟩
private theorem hp1_0 : posOK 16 8 36 100000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000000, [0, 0, 0, -1], [-653678296646269522, -80888297253446566, -3129487222358069, 90247920925641, 20538795794997, 1427657675774, 53729655425, 933182895], [-37951906, -5710408, -188775]⟩
private theorem hp1_1 : posOK 16 8 36 100000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 16 8 36 [0, 2, 4, 6, 8, 10, 14, 16, 18, 20, 22, 24, 30, 32, 34, 36] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 94), (87714313, 88021683), (299833607, 300166301), (512068343, 512195661)]
private theorem hw2 : winOK 16 8 41 10000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000000000000, [0, 1, 0, 1], [500194092819341847, 77466200983551, 69691162955722, 69172825920184, -4935804232958, 164522451, 10921318, 682588], [-1248184, -1303665, 325268]⟩
private theorem hp2_0 : posOK 16 8 41 10000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000000000000, [0, -1, 0, -1], [-49935173097336608955, -2130933583482955, -6594714107144456, -6892321318215092, 495244471935158, 94448057052, 6270118014, 391888598], [130042453, 130042404, -32524613]⟩
private theorem hp2_1 : posOK 16 8 41 10000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 16 8 41 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 6), (8776301, 8797295), (29988636, 30011360), (51208853, 51217551)]
private theorem hw3 : winOK 16 8 28 1000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7375510486, 864798099, 35022546, -653968, -188821, -13172, -464, -5], [0, 0, 0]⟩
private theorem hp3_0 : posOK 16 8 28 1000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6537324040477152, -808919046616234, -31297277232231, 902318866130, 205377267579, 14275864244, 537249257, 9328873], [-379735, -57106, -1888]⟩
private theorem hp3_1 : posOK 16 8 28 1000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨100000000, [0, 0, 1, 0], [31216843, 1500126, -64322, -1952, 354, 14, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 16 8 28 1000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-241217324, -10271186, 958557, 40540, -2143, -50, 7, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 16 8 28 1000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43468779445419882, -802059475514941, -24387297683233, 7815659036336, -288465953242, 14274799049, 537178451, 9324448], [-507258, -187433, 30634]⟩
private theorem hp3_4 : posOK 16 8 28 1000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-425788414187117780, 8613885870660994, 283425848986202, -75519728687016, 3060447060848, -131032098726, -4593968165, -44630883], [2071964, 2071964, -320689]⟩
private theorem hp3_5 : posOK 16 8 28 1000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨10000000000000000, [1, 0, 0, 0], [2590631019487187, -103170170474512, 8909749239450, -284923067353, 28024718258, -494815874, 73018065, 1134273], [-249980, 24366, -2030]⟩
private theorem hp3_6 : posOK 16 8 28 1000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨100000000000000000, [-1, 0, 0, 0], [-19034801893810577, 1489802260446603, -58557456591923, 4885230307171, -144516355677, 13994376551, -129601717, 26193446], [8531, -78718, 8531]⟩
private theorem hp3_7 : posOK 16 8 28 1000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨1000000000000000000, [-5, -2, -6, 6], [-3218019801013487886, 54650024149972323, 3669765187161167, 175763051293436, -33387620931170, -1192005388145, -35708321085, -634769165], [396654, 1803314, 1248628]⟩
private theorem hp3_8 : posOK 16 8 28 1000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨100000000000000000, [-2, 2, -1, -2], [-660436121053615, -2091604770635133, -187437301497998, 27606481368129, -913071280663, 63861028266, 1538943800, 33480694], [108051, -831223, 108051]⟩
private theorem hp3_9 : posOK 16 8 28 1000000 w3 c3_9 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9]
private theorem ha3 : AllPos 16 8 28 1000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, trivial⟩
private theorem hn3_0 : cutsNo 16 8 28 2 [12, 26, 28] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(0, 879), (877180617, 880179317), (2998376677, 3001622445), (5120698981, 5121941085)]
private theorem hw4 : winOK 16 8 40 100000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7377569063, 864935312, 35031693, -653358, -188780, -13170, -464, -5], [0, 0, 0]⟩
private theorem hp4_0 : posOK 16 8 40 100000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6536512879537715, -808864965228010, -31293671703585, 902559248018, 205393294285, 14276932427, 537320164, 9333304], [-379412, -57103, -1888]⟩
private theorem hp4_1 : posOK 16 8 40 100000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨100000000, [0, 0, 1, 0], [31227372, 1500828, -64275, -1949, 355, 14, 0, 0], [0, 0, 0]⟩
private theorem hp4_2 : posOK 16 8 40 100000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-241163169, -10267575, 958798, 40556, -2142, -50, 7, 0], [0, 0, 0]⟩
private theorem hp4_3 : posOK 16 8 40 100000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43480207805269815, -801297581837787, -24336504642793, 7819045213735, -288240234403, 14289845165, 538177313, 9386876], [-505770, -187551, 30636]⟩
private theorem hp4_4 : posOK 16 8 40 100000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42562688169876471, 862465436133981, 28414382428999, -7547186032700, 306363844209, -13081943939, -457985053, -4374850], [207169, 207169, -32073]⟩
private theorem hp4_5 : posOK 16 8 40 100000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨1000000000000000000000, [1, 0, 0, 0], [259168617441157933320, -10309982588167468299, 891443906579682204, -28461041934822853, 2804556253586200, -49342679848836, 7311029228675, 114003688868], [-24998887522, 2435638886, -202904878]⟩
private theorem hp4_6 : posOK 16 8 40 100000000 w4 c4_6 = true := by decide +kernel
private def c4_7 : ECert := ⟨1000000000000000, [-1, 0, 0, 0], [-190298297720137, 14901337297377, -585353592252, 48867033862, -1444181580, 140009223, -1291672, 262206], [85, -788, 85]⟩
private theorem hp4_7 : posOK 16 8 40 100000000 w4 c4_7 = true := by decide +kernel
private def c4_8 : ECert := ⟨10000000000, [-3, -1, -4, 4], [-19140312268, 303251450, 26624996, 1337494, -222845, -7635, -196, -4], [0, 0, 0]⟩
private theorem hp4_8 : posOK 16 8 40 100000000 w4 c4_8 = true := by decide +kernel
private def c4_9 : ECert := ⟨10000000000000000, [-5, -2, -6, 6], [-32176983473068842, 546714530179372, 36711937077239, 1758582837926, -333812731427, -11915822479, -356802272, -6330132], [4706, 18024, 12487]⟩
private theorem hp4_9 : posOK 16 8 40 100000000 w4 c4_9 = true := by decide +kernel
private def c4_10 : ECert := ⟨10000000000000000, [-2, 2, -1, -2], [-60454179213745, -208787833943454, -18718888982091, 2762304116133, -91196738810, 6393461388, 154382922, 3378602], [10805, -83140, 10805]⟩
private theorem hp4_10 : posOK 16 8 40 100000000 w4 c4_10 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10]
private theorem ha4 : AllPos 16 8 40 100000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, trivial⟩
private theorem hn4_0 : cutsNo 16 8 40 2 [38, 40] s4 = true := by decide +kernel

/-- `n(16, 16) ≥ 366127316`. -/
public theorem lower_16_16 : Cage.LowerBound 16 16 366127316 :=
  lower_of_no_evenExcess 16 8 82 366127316 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 42, e ∈ [0, 2, 4, 6, 8, 10, 14, 16, 18, 20, 22, 24, 30, 32, 34, 36] ++ ([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] ++ ([12, 26, 28] ++ [38, 40])) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h

end LeapsInBounds.Proofs.CageEven
