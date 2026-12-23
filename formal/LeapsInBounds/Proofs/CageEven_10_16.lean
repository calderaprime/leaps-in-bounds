module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(10, 16) ≥ M + 44 = 10761724`

A graph of this kind with at most `M + 43` vertices, `M = 10761680`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 42 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 520), (52438676, 53003249), (179694197, 180305284), (307162110, 307395964)]
private theorem hw1 : winOK 10 8 21 10000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000, [0, 1, 0, 0], [4291556751551254, -135076487559303, -5414378471253, 3536449291595, -214843122045, 18822865618, 1163741823, 33214978], [-3499957, -1665754, 506965]⟩
private theorem hp1_0 : posOK 10 8 21 10000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000, [0, -1, 0, 0], [-4181419014086565, 147313664615525, 6774174185088, -3385355887614, 231628942592, -16960164857, -959063214, -12746412], [1839632, 1839632, -530507]⟩
private theorem hp1_1 : posOK 10 8 21 10000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 10 8 21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 16, 19, 21] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 4706), (524521028, 529897886), (1797087722, 1802907574), (3071676965, 3073904121)]
private theorem hw2 : winOK 10 8 20 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000, [0, 0, 0, 1], [80284379, 14827483, 959047, -36283, -15228, -1728, -99, -2], [0, 0, 0]⟩
private theorem hp2_0 : posOK 10 8 20 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000000, [0, 0, 0, -1], [-7164438496331, -1386750173617, -85238296452, 4813414651, 1654428626, 187390700, 11545389, 322946], [-24868, -5789, -312]⟩
private theorem hp2_1 : posOK 10 8 20 100000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3221909, 243475, -18018, -776, 282, 19, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 10 8 20 100000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨100000000, [0, 0, -1, 0], [-24961623, -1628363, 269778, 17720, -1714, -62, 15, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 10 8 20 100000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨10000000000000, [0, 1, 0, 0], [4290950903053, -135143798215, -5421857902, 3535618322, -214935392, 18812617, 1162616, 33102], [-3504, -1665, 507]⟩
private theorem hp2_4 : posOK 10 8 20 100000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨10000000000000, [0, -1, 0, 0], [-4182250461537, 147221295956, 6763903663, -3386497518, 231502069, -16974229, -960608, -12901], [1840, 1840, -530]⟩
private theorem hp2_5 : posOK 10 8 20 100000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨10000000000000000, [1, 0, 0, 0], [2511315798138813, -164714844568699, 24059481900121, -1261916328832, 211291219058, -6059272509, 1544090371, 36803575], [-14056834, 2277417, -334623]⟩
private theorem hp2_6 : posOK 10 8 20 100000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-182464992755056741, 24101107178286357, -1558212384975766, 220382775501210, -10664819912529, 1767205220443, -26795357571, 9080949559], [14674268, -76776920, 14674276]⟩
private theorem hp2_7 : posOK 10 8 20 100000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨10000000000000000000, [-1, 0, -1, 1], [-4230428802435618421, 147287666847809811, 12190307144115250, 2635649485498753, -538853695475575, -17892203894013, -1061467797815, -22987711225], [556781807, -400011157, 556782246]⟩
private theorem hp2_8 : posOK 10 8 20 100000000 w2 c2_8 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8]
private theorem ha2 : AllPos 10 8 20 100000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, trivial⟩
private theorem hn2_0 : cutsNo 10 8 20 2 [8, 13, 15, 17, 18, 20] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 2), (52585, 52857), (179853, 180147), (307222, 307336)]
private theorem hw3 : winOK 10 8 10 10000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000000000, [0, 1, 0, 0], [428486582178114, -13581991259974, -549698315278, 352727148948, -21586221572, 1870967514, 115130697, 3197151], [-354595, -165936, 50671]⟩
private theorem hp3_0 : posOK 10 8 10 10000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨10000000000000, [0, -1, 0, 0], [-4275585808044, 136850869053, 5611569943, -3514536753, 217276951, -18552717, -1134064, -30247], [3594, 1650, -506]⟩
private theorem hp3_1 : posOK 10 8 10 10000 w3 c3_1 = true := by decide +kernel
private theorem hn3 : pairNo 10 8 10 [10] c3_0 c3_1 = true := by decide +kernel

/-- `n(10, 16) ≥ 10761724`. -/
public theorem lower_10_16 : Cage.LowerBound 10 16 10761724 :=
  lower_of_no_evenExcess 10 8 42 10761724 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 22, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 16, 19, 21] ++ ([8, 13, 15, 17, 18, 20] ++ [10]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_pair (by decide) (by decide) hw3 hp3_0 hp3_1 hn3 he h

end LeapsInBounds.Proofs.CageEven
