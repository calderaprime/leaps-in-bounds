module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(9, 14) ≥ M + 24 = 599210`

A graph of this kind with at most `M + 23` vertices, `M = 599186`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 22 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(15580, 16112), (123918, 124874), (259544, 259971)]
private theorem hw1 : winOK 9 7 7 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000, [1, 0, 0], [545555479376, -30944573421, 3774010340, 122236887, 2988757, 4943377, 127280], [-45869, 6017, 940]⟩
private theorem hp1_0 : posOK 9 7 7 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000, [-1, 0, 0], [-54270606866, 3130072908, -372952314, -11667783, -229490, -485778, -11777], [4705, -485, 25]⟩
private theorem hp1_1 : posOK 9 7 7 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 9 7 7 [0, 1, 2, 3, 4, 5, 7] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(1543179, 1626277), (12364696, 12514429), (25942390, 26009028)]
private theorem hw2 : winOK 9 7 11 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000000, [0, 0, 1], [1325419692, 229137342, 10754214, -1477810, -302499, -20372, 78], [28, 28, 1]⟩
private theorem hp2_0 : posOK 9 7 11 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000000000000000, [0, 0, -1], [-105089117986998, -19482459805458, -646557441606, 201374483309, 36938015807, 2861845018, 83799566], [-11720315, -1948546, 0]⟩
private theorem hp2_1 : posOK 9 7 11 1000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000, [0, 1, 0], [45349, 2448, -279, 28, 6, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 9 7 11 1000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000000, [0, -1, 0], [-347909, -11281, 4443, -76, -34, 2, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 9 7 11 1000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨100000000000, [1, 0, 0], [54648793554, -3082815751, 378856614, 12405301, 321553, 497141, 13039], [-4561, 598, 94]⟩
private theorem hp2_4 : posOK 9 7 11 1000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨1000000000000, [-1, 0, 0], [-406538263889, 48321484166, -1602021893, 149207233, 30883210, -767134, 336739], [372, -1226, 372]⟩
private theorem hp2_5 : posOK 9 7 11 1000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨100000000, [-1, -2, 2], [-103109870, 4735872, 640690, -67744, -14404, -641, -20], [0, 1, 0]⟩
private theorem hp2_6 : posOK 9 7 11 1000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨1000000000000, [-5, -8, 8], [-4672135518408, 220103222980, 21818829412, -2836350045, -579672748, -30666428, -926322], [47932, 47932, 1183]⟩
private theorem hp2_7 : posOK 9 7 11 1000000 w2 c2_7 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7]
private theorem ha2 : AllPos 9 7 11 1000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, trivial⟩
private theorem hn2_0 : cutsNo 9 7 11 1 [6, 8, 9, 10, 11] s2 = true := by decide +kernel

/-- `n(9, 14) ≥ 599210`. -/
public theorem lower_9_14 : Cage.LowerBound 9 14 599210 :=
  lower_of_no_evenExcess 9 7 22 599210 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 12, e ∈ [0, 1, 2, 3, 4, 5, 7] ++ [6, 8, 9, 10, 11] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h

end LeapsInBounds.Proofs.CageEven
