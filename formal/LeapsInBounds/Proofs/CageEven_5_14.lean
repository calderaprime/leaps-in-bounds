module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(5, 14) ≥ M + 22 = 10944`

A graph of this kind with at most `M + 21` vertices, `M = 10922`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 20 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(7037028, 8851804), (60553897, 63823209), (129139762, 130594301)]
private theorem hw1 : winOK 5 7 6 10000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000, [0, -1, 1], [-217166109, 27094254, 19219178, -2664819, -1108232, -16527, -623], [-989, 2827, 567]⟩
private theorem hp1_0 : posOK 5 7 6 10000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000, [0, 1, -1], [28008069403, -1137005724, -1529687838, 364387222, 134972919, 7418299, 1214166], [9575, -191411, 9575]⟩
private theorem hp1_1 : posOK 5 7 6 10000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 5 7 6 [0, 1, 2, 5, 6] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(675069, 917239), (5999998, 6436181), (12888748, 13082764)]
private theorem hw2 : winOK 5 7 8 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000000, [0, 0, 1], [1604547040, 480086020, 36537539, -14037186, -5030654, -616052, 11903], [7470, 7470, 646]⟩
private theorem hp2_0 : posOK 5 7 8 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000000, [0, 0, -1], [-1276766786, -398467905, -16205632, 19095152, 6284024, 915853, 48169], [-17057, -5002, 0]⟩
private theorem hp2_1 : posOK 5 7 8 1000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 5 7 8 [3, 4, 7, 8] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(64685064, 94987854), (594426706, 648993151), (1286321783, 1310585442)]
private theorem hw3 : winOK 5 7 10 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000, [0, 0, 1], [16407, 4893, 390, -134, -49, -6, 0], [0, 0, 0]⟩
private theorem hp3_0 : posOK 5 7 10 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000, [0, 0, -1], [-12665445, -3959086, -155669, 192550, 63240, 9253, 500], [-169, -50, 0]⟩
private theorem hp3_1 : posOK 5 7 10 100000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨1000, [0, 1, 0], [462, 41, -11, 3, 1, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 5 7 10 100000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨100000000000, [0, -1, 0], [-33901519493, -1136293936, 1794690827, -66863497, -45874053, 8026625, 527609], [-260711, 219722, 50476]⟩
private theorem hp3_3 : posOK 5 7 10 100000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨100000000000000, [1, 0, 0], [52969267669727, -5210552837032, 1610753185772, 118726122592, 15613048716, 16855775234, 942802896], [-451873969, 160981981, 45030847]⟩
private theorem hp3_4 : posOK 5 7 10 100000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨100000000, [-1, 0, 0], [-36430843, 9332931, -581760, 138002, 47741, -1721, 2087], [19, -24, 19]⟩
private theorem hp3_5 : posOK 5 7 10 100000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨10000000000000, [-1, -2, 2], [-9451388095187, 1108648276862, 234650374895, -62363235691, -23033535739, -1846082573, -71797120], [31277781, 39594193, 6681211]⟩
private theorem hp3_6 : posOK 5 7 10 100000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨1000000000, [-2, -3, 3], [-1668971379, 195733994, 28011413, -9734566, -3479866, -348815, -13002], [4006, 4006, -380]⟩
private theorem hp3_7 : posOK 5 7 10 100000000 w3 c3_7 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7]
private theorem ha3 : AllPos 5 7 10 100000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, trivial⟩
private theorem hn3_0 : cutsNo 5 7 10 1 [9, 10] s3 = true := by decide +kernel

/-- `n(5, 14) ≥ 10944`. -/
public theorem lower_5_14 : Cage.LowerBound 5 14 10944 :=
  lower_of_no_evenExcess 5 7 20 10944 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 11, e ∈ [0, 1, 2, 5, 6] ++ ([3, 4, 7, 8] ++ [9, 10]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
