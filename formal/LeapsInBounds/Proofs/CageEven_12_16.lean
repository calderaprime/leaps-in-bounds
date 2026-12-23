module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(12, 16) ≥ M + 64 = 42871840`

A graph of this kind with at most `M + 63` vertices, `M = 42871776`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 62 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 2), (64223, 64650), (219769, 220230), (375474, 375653)]
private theorem hw1 : winOK 12 8 26 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000, [0, 0, 0, 1], [772644295552470, 119779591304762, 6465386954264, -183491922542, -66891890107, -6279382444, -298339153, -4072851], [126236, 126235, 996]⟩
private theorem hp1_0 : posOK 12 8 26 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000, [0, 0, 0, -1], [-687447281971884, -112034457263308, -5761285486771, 247500634024, 72710510284, 6807986757, 346032994, 8047356], [-478504, -94204, -4197]⟩
private theorem hp1_1 : posOK 12 8 26 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 12 8 26 [0, 2, 6, 8, 10, 12, 14, 20, 22, 24, 26] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 35), (6418429, 6468896), (21972671, 22027295), (37545884, 37566790)]
private theorem hw2 : winOK 12 8 31 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000000000, [0, 1, 0, 1], [500586851193355, 208579493243, 174192102747, 171065961982, -17046938152, 2582266, 232930, 19411], [-17928, -19385, 7235]⟩
private theorem hp2_0 : posOK 12 8 31 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000000000, [0, -1, 0, -1], [-49869258808981704, -3637813833628, -15853443466424, -16964236675473, 1717634618175, 917238834, 82745209, 6895770], [1926078, 1926077, -723282]⟩
private theorem hp2_1 : posOK 12 8 31 1000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 12 8 31 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 3177), (641924390, 646808018), (2197355417, 2202641408), (3754622366, 3756645226)]
private theorem hw3 : winOK 12 8 30 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7728513912, 1197984074, 64670971, -1833365, -668778, -62781, -2982, -41], [1, 1, 0]⟩
private theorem hp3_0 : posOK 12 8 30 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000, [0, 0, 0, -1], [59, -11, -1, 0, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 12 8 30 100000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3178295, 201762, -12014, -456, 125, 7, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 12 8 30 100000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2458587827, -136333877, 17961977, 997135, -75551, -2315, 462, 9], [-3, 0, 0]⟩
private theorem hp3_3 : posOK 12 8 30 100000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨100000000000000, [0, 1, 0, 0], [43178072470757, -1100044772885, -40244384571, 19576990115, -978007924, 68300002, 3480186, 82128], [-6616, -2883, 681]⟩
private theorem hp3_4 : posOK 12 8 30 100000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000, [0, -1, 0, 0], [-421527070989854, 11932587790851, 487186523506, -188065909929, 10480397871, -619379767, -29061841, -342942], [31844, 31844, -7132]⟩
private theorem hp3_5 : posOK 12 8 30 100000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨1000000000000000, [1, 0, 0, 0], [254743611466442, -13733848700867, 1631834984257, -70458895604, 9573031189, -226687766, 46657923, 948185], [-289561, 38451, -4503]⟩
private theorem hp3_6 : posOK 12 8 30 100000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨1000000000000000, [-1, 0, 0, 0], [-185910696053349, 19991387446579, -1062967772799, 122173740843, -4871967158, 653764694, -8124584, 2262920], [1938, -12722, 1938]⟩
private theorem hp3_7 : posOK 12 8 30 100000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨1000000000000000000, [-5, -2, -6, 6], [-3194295764077348542, 76605773228333353, 6926514530753480, 414793799258604, -116874999657662, -5671094515118, -229989607700, -5474780014], [24103139, 36727766, 27770239]⟩
private theorem hp3_8 : posOK 12 8 30 100000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨100000000000000000, [1, 3, 2, -3], [183464612765339690, -5316267516404270, -490390730385076, 39098039332010, 1709316531249, 432195025824, 16190647973, 395894460], [-1771407, -11475152, 924281]⟩
private theorem hp3_9 : posOK 12 8 30 100000000 w3 c3_9 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9]
private theorem ha3 : AllPos 12 8 30 100000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, trivial⟩
private theorem hn3_0 : cutsNo 12 8 30 2 [4, 16, 18, 28, 30] s3 = true := by decide +kernel

/-- `n(12, 16) ≥ 42871840`. -/
public theorem lower_12_16 : Cage.LowerBound 12 16 42871840 :=
  lower_of_no_evenExcess 12 8 62 42871840 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 32, e ∈ [0, 2, 6, 8, 10, 12, 14, 20, 22, 24, 26] ++ ([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] ++ [4, 16, 18, 28, 30]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
