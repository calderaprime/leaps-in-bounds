module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(10, 14) ≥ M + 26 = 1195768`

A graph of this kind with at most `M + 25` vertices, `M = 1195742`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 24 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(1754, 1811), (13945, 14044), (29200, 29246)]
private theorem hw1 : winOK 10 7 9 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000, [0, 0, 1], [103071450912, 17295730435, 533957982, -138086720, -22827629, -1579770, -41018], [5154, 833, 71]⟩
private theorem hp1_0 : posOK 10 7 9 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000, [0, 0, -1], [-102641560831, -17248036686, -528670837, 138673403, 22892841, 1586952, 41737], [-5060, -759, 0]⟩
private theorem hp1_1 : posOK 10 7 9 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 10 7 9 [0, 1, 2, 3, 4, 6, 7, 8, 9] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(17469009, 18185234), (139300266, 140590847), (291940143, 292514502)]
private theorem hw2 : winOK 10 7 12 10000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000, [0, 0, 1], [12969099, 2025336, 86258, -10158, -1878, -113, 0], [0, 0, 0]⟩
private theorem hp2_0 : posOK 10 7 12 10000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000, [0, 0, -1], [25, -17, -1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 10 7 12 10000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000, [0, 1, 0], [45251, 2217, -222, 20, 4, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 10 7 12 10000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, -1, 0], [-219, -10, 4, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 10 7 12 10000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨1000000000000, [1, 0, 0], [550364182675, -27695418331, 2992273894, 87673377, 1782143, 2764711, 65718], [-20386, 2298, 325]⟩
private theorem hp2_4 : posOK 10 7 12 10000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000000, [-1, 0, 0], [-41126749908, 4315042875, -127510060, 10309745, 1938869, -43815, 16693], [13, -49, 13]⟩
private theorem hp2_5 : posOK 10 7 12 10000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨1000000000000, [-1, -2, 2], [-1037925166760, 41423827997, 5121067967, -465454679, -89615331, -3563970, -99316], [198, 5492, 462]⟩
private theorem hp2_6 : posOK 10 7 12 10000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨1000000000000, [65, 128, -128], [67248302594890, -2648708931158, -321409445920, 30248763687, 5778418944, 235390906, 6874671], [0, -321442, -3234]⟩
private theorem hp2_7 : posOK 10 7 12 10000000 w2 c2_7 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7]
private theorem ha2 : AllPos 10 7 12 10000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, trivial⟩
private theorem hn2_0 : cutsNo 10 7 12 1 [5, 10, 11, 12] s2 = true := by decide +kernel

/-- `n(10, 14) ≥ 1195768`. -/
public theorem lower_10_14 : Cage.LowerBound 10 14 1195768 :=
  lower_of_no_evenExcess 10 7 24 1195768 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 13, e ∈ [0, 1, 2, 3, 4, 6, 7, 8, 9] ++ [5, 10, 11, 12] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h

end LeapsInBounds.Proofs.CageEven
