module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(12, 14) ≥ M + 24 = 3897458`

A graph of this kind with at most `M + 23` vertices, `M = 3897434`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 22 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(21586, 21989), (170684, 171407), (357006, 357329)]
private theorem hw1 : winOK 12 7 10 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000, [0, 0, 1], [9919180369368, 1402953841908, 37108862735, -7373217921, -1014413113, -58063584, -1265103], [122553, 16451, 1175]⟩
private theorem hp1_0 : posOK 12 7 10 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000, [0, 0, -1], [-989302798344, -140057821064, -3689315580, 739281311, 101619481, 5822453, 127852], [-12097, -1524, 0]⟩
private theorem hp1_1 : posOK 12 7 10 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 12 7 10 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(2156756, 2200708), (17064921, 17144117), (35699126, 35734373)]
private theorem hw2 : winOK 12 7 11 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000, [0, 0, 1], [99203634, 14030609, 371185, -73723, -10143, -581, -13], [1, 0, 0]⟩
private theorem hp2_0 : posOK 12 7 11 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000000000, [0, 0, -1], [-989118066294, -140041020777, -3687787931, 739420229, 101632110, 5823592, 127947], [-12094, -1525, 0]⟩
private theorem hp2_1 : posOK 12 7 11 1000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000000, [0, 1, 0], [34664570, 915750, -235666, 2670, 963, -42, -1], [0, 0, 0]⟩
private theorem hp2_2 : posOK 12 7 11 1000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨10000000, [0, -1, 0], [-3448017, -89898, 23719, -253, -95, 4, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 12 7 11 1000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨10000000000000, [1, 0, 0], [5560999978222, -230108994573, 20015740411, 484827220, 6480031, 10164092, 203080], [-51440, 4521, 536]⟩
private theorem hp2_4 : posOK 12 7 11 1000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000000000, [-1, 0, 0], [-55416160332334, 2318711545684, -198556380660, -4702749628, -51577680, -100447220, -1931331], [522964, -35892, 3948]⟩
private theorem hp2_5 : posOK 12 7 11 1000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨10000000000000, [-2, -3, 3], [-18494539566524, 611022325427, 42222842892, -3944395261, -602648723, -24717483, -559598], [20802, 13485, 310]⟩
private theorem hp2_6 : posOK 12 7 11 1000000 w2 c2_6 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6]
private theorem ha2 : AllPos 12 7 11 1000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, trivial⟩
private theorem hn2_0 : cutsNo 12 7 11 1 [4, 11] s2 = true := by decide +kernel

/-- `n(12, 14) ≥ 3897458`. -/
public theorem lower_12_14 : Cage.LowerBound 12 14 3897458 :=
  lower_of_no_evenExcess 12 7 22 3897458 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 12, e ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] ++ [4, 11] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h

end LeapsInBounds.Proofs.CageEven
