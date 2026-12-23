module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(16, 14) ≥ M + 44 = 24408526`

A graph of this kind with at most `M + 43` vertices, `M = 24408482`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 42 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 2 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(29525, 29894), (232913, 233574), (486899, 487195)]
private theorem hw1 : winOK 16 7 17 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000, [0, 0, 1], [946849946234586, 101804753117407, 2081189061074, -281741164401, -29021442781, -1233514746, -20253341], [1345416, 134939, 7223]⟩
private theorem hp1_0 : posOK 16 7 17 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000, [0, 0, -1], [-945028827271311, -101683395323304, -2073103690826, 282280010171, 29057369564, 1235901448, 20402565], [-1334265, -127501, 0]⟩
private theorem hp1_1 : posOK 16 7 17 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 16 7 17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(295804, 298385), (2330112, 2334761), (4869433, 4871504)]
private theorem hw2 : winOK 16 7 12 100000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000, [0, 0, 1], [9464201575, 1017761309, 20792846, -2818680, -290299, -12341, -203], [13, 1, 0]⟩
private theorem hp2_0 : posOK 16 7 12 100000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000, [0, 0, -1], [-945376, -101707, -2075, 282, 29, 1, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 16 7 12 100000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000000000, [0, 1, 0], [34230116040, 701428517, -128264867, 885289, 277104, -9261, -123], [47, -4, 0]⟩
private theorem hp2_2 : posOK 16 7 12 100000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨10000000000000000, [0, -1, 0], [-3415360359343549, -69632743012047, 12860489129556, -86262314696, -27559292620, 936082619, 12921967], [-4691166, 498327, 36394]⟩
private theorem hp2_3 : posOK 16 7 12 100000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨1000000000000000, [1, 0, 0], [563848494202719, -17139119925104, 1078238136876, 19568412466, 147584014, 217050786, 3323228], [-603326, 36723, 3297]⟩
private theorem hp2_4 : posOK 16 7 12 100000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨1000000000000000, [-1, 0, 0], [-563122935145899, 17187490981757, -1075013751546, -19353465863, -133257490, -216099548, -3263777], [607681, -32608, 872]⟩
private theorem hp2_5 : posOK 16 7 12 100000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨1000000000000000, [1, 2, -2], [1058429675090351, -23514916510516, -1906191296293, 93429491965, 11481086654, 277689698, 4861535], [72145, -84878, -466]⟩
private theorem hp2_6 : posOK 16 7 12 100000 w2 c2_6 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6]
private theorem ha2 : AllPos 16 7 12 100000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, trivial⟩
private theorem hn2_0 : cutsNo 16 7 12 1 [2, 11, 12] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(2948409707, 2993530490), (23283703524, 23365008275), (48686582016, 48722765988)]
private theorem hw3 : winOK 16 7 21 1000000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000, [0, 0, 1], [12091307, 1192901, 32469, -2040, -238, -9, 0], [0, 0, 0]⟩
private theorem hp3_0 : posOK 16 7 21 1000000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨10000000, [0, 0, -1], [-944751, -101665, -2072, 282, 29, 1, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 16 7 21 1000000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨1000000, [0, 1, 0], [448605, 14101, -810, 40, 5, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 16 7 21 1000000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨10000000, [0, -1, 0], [-3412477, -69441, 12873, -85, -28, 1, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 16 7 21 1000000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨10000000000000000000000, [1, 0, 0], [5641331097552738580232, -171201471493352282164, 10795030627645291647, 196527103209042532, 1532031376258360, 2174240044589662, 33465487588687], [-6021367246808, 366499962450, 32928583556]⟩
private theorem hp3_4 : posOK 16 7 21 1000000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨10000000000000000, [-1, 0, 0], [-4267121836019030, 262815466606395, -4687459169695, 210637777388, 25604706607, -372620717, 79135457], [12826, -88437, 12826]⟩
private theorem hp3_5 : posOK 16 7 21 1000000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨10000000000000000, [-5, -8, 8], [-47918276751255827, 1115813254311444, 65720248287725, -3915869766794, -459586493987, -13202866033, -222990713], [3095655, 3095655, 42129]⟩
private theorem hp3_6 : posOK 16 7 21 1000000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨100000000000000, [1, 2, -2], [107483410957826, -2242126299875, -183328051936, 9829024371, 1180504130, 29919668, 620569], [0, -8219, -60]⟩
private theorem hp3_7 : posOK 16 7 21 1000000000 w3 c3_7 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7]
private theorem ha3 : AllPos 16 7 21 1000000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, trivial⟩
private theorem hn3_0 : cutsNo 16 7 21 1 [18, 19, 20, 21] s3 = true := by decide +kernel

/-- `n(16, 14) ≥ 24408526`. -/
public theorem lower_16_14 : Cage.LowerBound 16 14 24408526 :=
  lower_of_no_evenExcess 16 7 42 24408526 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 22, e ∈ [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] ++ ([2, 11, 12] ++ [18, 19, 20, 21]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
