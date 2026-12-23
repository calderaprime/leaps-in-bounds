module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(9, 16) ≥ M + 44 = 4793534`

A graph of this kind with at most `M + 43` vertices, `M = 4793490`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 42 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 2), (46501, 47226), (159607, 160392), (272986, 273288)]
private theorem hw1 : winOK 9 8 20 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000, [0, 0, 0, 1], [8246396524465, 1683194602567, 120809590188, -5434963531, -2471177990, -313025859, -20116732, -361981], [22247, 22247, 239]⟩
private theorem hp1_0 : posOK 9 8 20 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000000, [0, 0, 0, -1], [-7366134681759, -1573166699907, -107056325378, 7154044819, 2686019315, 339835255, 23422106, 729256], [-65547, -16819, -1014]⟩
private theorem hp1_1 : posOK 9 8 20 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 9 8 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 1053), (46484341, 47242233), (159589309, 160409639), (272979750, 273293676)]
private theorem hw2 : winOK 9 8 21 10000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000000000, [0, 1, 0, 1], [501474400073405, 558126659420, 443606327472, 429290775427, -60780012120, 31911103, 3931768, 436910], [-257648, -294781, 174900]⟩
private theorem hp2_0 : posOK 9 8 21 10000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000000000000, [0, -1, 0, -1], [-4975951915193881, -732571641145, -3829618391434, -4217078564594, 617276256924, 862897698, 106330593, 11816357], [2898983, 2898983, -1747529]⟩
private theorem hp2_1 : posOK 9 8 21 10000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 9 8 21 [1, 11, 21] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 36), (4664649, 4707959), (15976544, 16023422), (27304726, 27322667)]
private theorem hw3 : winOK 9 8 12 1000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨10000000000000000, [0, 0, 0, 1], [823343219073683, 168157673654216, 12060749410912, -546020193419, -247433199816, -31341955587, -2016534791, -36739100], [2223342, 2223342, 24146]⟩
private theorem hp3_0 : posOK 9 8 12 1000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000, [0, 0, 0, -1], [54, -16, -1, 0, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 9 8 12 1000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨1000000, [0, 0, 1, 0], [324781, 27106, -2290, -106, 45, 3, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 9 8 12 1000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨10000000, [0, 0, -1, 0], [-2522521, -180404, 34236, 2472, -278, -11, 3, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 9 8 12 1000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨1000000000000, [0, 1, 0, 0], [426878227146, -15290387829, -641563323, 499005612, -34147817, 3401780, 234642, 7339], [-937, -462, 165]⟩
private theorem hp3_4 : posOK 9 8 12 1000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨10000000000000, [0, -1, 0, 0], [-4164261288745, 165968485080, 8048858295, -4785896759, 366992514, -30834201, -1953956, -29785], [5118, 5118, -1722]⟩
private theorem hp3_5 : posOK 9 8 12 1000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨10000000000000, [1, 0, 0, 0], [2484207741281, -183301136536, 30135223184, -1779023920, 335214815, -10858536, 3103072, 79874], [-35454, 6456, -1087]⟩
private theorem hp3_6 : posOK 9 8 12 1000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨10000000000000, [-1, 0, 0, 0], [-1803314623752, 268412761885, -19496287996, 3108850117, -169021256, 31597107, -546241, 204216], [482, -2199, 482]⟩
private theorem hp3_7 : posOK 9 8 12 1000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨1000000000000000, [1, 1, 0, -1], [600163871712139, -49536398762248, 1278365122362, 389765020419, 25874091611, 5669382754, 773636352, 22004517], [-5150977, 18008, 45165]⟩
private theorem hp3_8 : posOK 9 8 12 1000000 w3 c3_8 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8]
private theorem ha3 : AllPos 9 8 12 1000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, trivial⟩
private theorem hn3_0 : cutsNo 9 8 12 2 [10, 12] s3 = true := by decide +kernel

/-- `n(9, 16) ≥ 4793534`. -/
public theorem lower_9_16 : Cage.LowerBound 9 16 4793534 :=
  lower_of_no_evenExcess 9 8 42 4793534 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 22, e ∈ [0, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20] ++ ([1, 11, 21] ++ [10, 12]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
