module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(7, 14) ≥ M + 26 = 112000`

A graph of this kind with at most `M + 25` vertices, `M = 111974`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 24 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 2 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(112857, 124948), (922054, 943838), (1943304, 1953000)]
private theorem hw1 : winOK 7 7 9 100000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000, [0, 0, 1], [14135834166, 3105000018, 182036350, -37268186, -9713115, -847273, 5860], [2829, 2829, 186]⟩
private theorem hp1_0 : posOK 7 7 9 100000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000, [0, 0, -1], [-112808098313, -26293649981, -1027971338, 504630583, 119044045, 12041800, 451368], [-92170, -19473, 0]⟩
private theorem hp1_1 : posOK 7 7 9 100000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 7 7 9 [0, 1, 2, 3, 5, 6, 7, 8, 9] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(111546167, 126322327), (919619839, 946243642), (1942210189, 1954057836)]
private theorem hw2 : winOK 7 7 11 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000, [0, 0, 1], [14162226, 3109327, 182747, -37151, -9694, -844, 6], [3, 3, 0]⟩
private theorem hp2_0 : posOK 7 7 11 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000, [0, 0, -1], [15, -26, -1, 1, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 7 7 11 100000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨10000, [0, 1, 0], [4559, 308, -49, 7, 2, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 7 7 11 100000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, -1, 0], [-221, -13, 8, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 7 7 11 100000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨10000000000, [1, 0, 0], [5373624573, -394442078, 67992986, 2990402, 150938, 210565, 7216], [-3182, 616, 123]⟩
private theorem hp2_4 : posOK 7 7 11 100000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨10000000000000, [-1, 0, 0], [-3924035099287, 635993701595, -27743893086, 3713601814, 962016531, -29316337, 18675217], [49868, -112861, 49868]⟩
private theorem hp2_5 : posOK 7 7 11 100000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨1000000000000, [-1, -2, 2], [-1007176875041, 66433942611, 11027985213, -1700110588, -457853128, -26582983, -1008263], [67319, 146481, 17653]⟩
private theorem hp2_6 : posOK 7 7 11 100000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨1000000000000, [1, 2, -2], [1020054632717, -64291909415, -10671499406, 1759349507, 467717043, 28190691, 1238369], [-34520, -127184, 0]⟩
private theorem hp2_7 : posOK 7 7 11 100000000 w2 c2_7 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7]
private theorem ha2 : AllPos 7 7 11 100000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, trivial⟩
private theorem hn2_0 : cutsNo 7 7 11 1 [4, 10, 11] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(110892484, 127012873), (918400805, 947446254), (1941661260, 1954586323)]
private theorem hw3 : winOK 7 7 12 100000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000000000, [0, 0, 1], [14175375845318, 3111484069274, 183100188490, -37092600903, -9683781169, -842383339, 6568976], [2840275, 2840275, 181918]⟩
private theorem hp3_0 : posOK 7 7 12 100000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000, [0, 0, -1], [16, -26, -1, 1, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 7 7 12 100000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨10000, [0, 1, 0], [4560, 308, -49, 7, 2, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 7 7 12 100000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000, [0, -1, 0], [-220, -13, 8, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 7 7 12 100000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨100000000, [1, 0, 0], [53794976, -3934697, 681552, 30174, 1554, 2113, 73], [-32, 6, 1]⟩
private theorem hp3_4 : posOK 7 7 12 100000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000, [-1, 0, 0], [-392299057, 63616823, -2771607, 371846, 96279, -2918, 1869], [5, -11, 5]⟩
private theorem hp3_5 : posOK 7 7 12 100000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨1000000000000, [1, 0, -1], [424073625448, -65818256360, 5758078865, 801484268, 133771126, 33038337, 1164421], [-413785, 40149, 10935]⟩
private theorem hp3_6 : posOK 7 7 12 100000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨100000000000, [1, 2, -2], [102072794771, -6417959468, -1065278810, 176247266, 46823769, 2827487, 125039], [-3472, -12700, 0]⟩
private theorem hp3_7 : posOK 7 7 12 100000000 w3 c3_7 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7]
private theorem ha3 : AllPos 7 7 12 100000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, trivial⟩
private theorem hn3_0 : cutsNo 7 7 12 1 [12] s3 = true := by decide +kernel

/-- `n(7, 14) ≥ 112000`. -/
public theorem lower_7_14 : Cage.LowerBound 7 14 112000 :=
  lower_of_no_evenExcess 7 7 24 112000 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 13, e ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9] ++ ([4, 10, 11] ++ [12]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
