module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(15, 14) ≥ M + 40 = 16217502`

A graph of this kind with at most `M + 39` vertices, `M = 16217462`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 38 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 2 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(2758088, 2787689), (21742738, 21796075), (45445836, 45469575)]
private theorem hw1 : winOK 15 7 12 1000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000000, [0, 1, 0], [343171465808038, 7451427244285, -1469087973380, 11293287874, 3654999665, -130013905, -1802455], [763256, -77010, 3169]⟩
private theorem hp1_0 : posOK 15 7 12 1000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000000000, [0, -1, 0], [-342221926004950914, -7383598509411461, 1473931984537659, -10947318965782, -3630293826392, 131770549207, 1919555046], [-753585279, 86967093, 6769658]⟩
private theorem hp1_1 : posOK 15 7 12 1000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 15 7 12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(275684, 278894), (2174050, 2179831), (4544483, 4547058)]
private theorem hw2 : winOK 15 7 13 100000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000000, [0, 0, 1], [9554942434440, 1092985319865, 23696726289, -3487455518, -383306656, -17413989, -304863], [21968, 2352, 134]⟩
private theorem hp2_0 : posOK 15 7 13 100000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000, [0, 0, -1], [-9538168, -1091788, -23611, 3494, 384, 17, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 15 7 13 100000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨1000000000, [0, 1, 0], [343217607, 7454724, -1468853, 11310, 3656, -130, -2], [1, 0, 0]⟩
private theorem hp2_2 : posOK 15 7 13 100000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨10000000, [0, -1, 0], [-3421821, -73808, 14741, -109, -36, 1, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 15 7 13 100000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨100000000000000, [1, 0, 0], [56233063139250, -1830617234179, 123748417845, 2396431877, 20542199, 30609900, 498076], [-97249, 6413, 613]⟩
private theorem hp2_4 : posOK 15 7 13 100000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000000000, [-1, 0, 0], [-56123972478309, 1838409482716, -123191983757, -2356690705, -17704203, -30408093, -484623], [98249, -5348, 451]⟩
private theorem hp2_5 : posOK 15 7 13 100000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨100000000000000, [1, 2, -2], [105672265017475, -2532388423306, -217897221051, 11598964620, 1515938943, 39277474, 736803], [10663, -14741, -87]⟩
private theorem hp2_6 : posOK 15 7 13 100000 w2 c2_6 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6]
private theorem ha2 : AllPos 15 7 13 100000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, trivial⟩
private theorem hn2_0 : cutsNo 15 7 13 1 [8, 11, 13] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(274948153, 279634540), (2172717245, 2181161808), (4543890038, 4547648217)]
private theorem hw3 : winOK 15 7 19 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000, [0, 0, 1], [121827601, 12806860, 371038, -25298, -3149, -126, 0], [0, 0, 0]⟩
private theorem hp3_0 : posOK 15 7 19 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000000000000, [0, 0, -1], [-9533011306846617, -1091419222625632, -23584912289931, 3495440134000, 383877029296, 17454552844, 307567655], [-21758371, -2214335, 0]⟩
private theorem hp3_1 : posOK 15 7 19 100000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨1000000, [0, 1, 0], [449081, 15016, -929, 50, 6, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 15 7 19 100000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨10000000, [0, -1, 0], [-3419432, -73637, 14754, -108, -36, 1, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 15 7 19 100000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨10000000000000, [1, 0, 0], [5625663610967, -182893367454, 12386868064, 240501841, 2115542, 3065352, 50098], [-9709, 640, 61]⟩
private theorem hp3_4 : posOK 15 7 19 100000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨100000000000000, [-1, 0, 0], [-42503376864550, 2811309749969, -53699379971, 2606967314, 336721120, -5211872, 1195121], [239, -1524, 239]⟩
private theorem hp3_5 : posOK 15 7 19 100000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000, [-1, -2, 2], [-105547188, 2541324, 218535, -11553, -1513, -39, -1], [0, 0, 0]⟩
private theorem hp3_6 : posOK 15 7 19 100000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨10000000000000000, [-2, -3, 3], [-18463574742697638, 485597165778096, 27511992061442, -1787182022673, -223242168451, -7054154191, -110892894], [1999892, 1999892, 32314]⟩
private theorem hp3_7 : posOK 15 7 19 100000000 w3 c3_7 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7]
private theorem ha3 : AllPos 15 7 19 100000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, trivial⟩
private theorem hn3_0 : cutsNo 15 7 19 1 [14, 15, 16, 17, 18, 19] s3 = true := by decide +kernel

/-- `n(15, 14) ≥ 16217502`. -/
public theorem lower_15_14 : Cage.LowerBound 15 14 16217502 :=
  lower_of_no_evenExcess 15 7 38 16217502 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 20, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12] ++ ([8, 11, 13] ++ [14, 15, 16, 17, 18, 19]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
