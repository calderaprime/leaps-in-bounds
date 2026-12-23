module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(4, 16) ≥ M + 20 = 6580`

A graph of this kind with at most `M + 19` vertices, `M = 6560`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 18 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 553792), (159108796, 192752153), (581534840, 617911385), (1017116559, 1031022478)]
private theorem hw1 : winOK 4 8 8 100000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000, [0, 0, 0, 1], [12076188509258, 5067556247452, 756734187865, -188985065106, -148370759409, -44419438561, -6652991049, -143009012], [151958613, 151958613, 4604780]⟩
private theorem hp1_0 : posOK 4 8 8 100000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000, [0, 0, 0, -1], [-106754976849, -46051290499, -6032979244, 2396929993, 1651945219, 499132957, 83558353, 5715766], [-2336795, -1253656, -184300]⟩
private theorem hp1_1 : posOK 4 8 8 100000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 4 8 8 [0, 1, 2, 3, 4, 5, 6, 7, 8] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 7026373), (1570402386, 1949244257), (5791736398, 6201237542), (10161927489, 10318425556)]
private theorem hw2 : winOK 4 8 9 1000000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000000, [0, 0, 0, 1], [12134939792662, 5086223419334, 762753561945, -187076316802, -147732659138, -44203037357, -6582767629, -124638205], [151907791, 151907791, 4473187]⟩
private theorem hp2_0 : posOK 4 8 9 1000000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000, [0, 0, 0, -1], [-10639020508, -4592955440, -599271248, 241037681, 165646444, 50061441, 8400708, 582592], [-230617, -125253, -18437]⟩
private theorem hp2_1 : posOK 4 8 9 1000000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨1000, [0, 0, 1, 0], [495, 65, -15, 0, 3, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 4 8 9 1000000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, 0, -1, 0], [-136, -31, 26, 4, -1, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 4 8 9 1000000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨1000000000000, [0, 1, 0, 0], [426228770640, -31044472645, 3101504117, 9549782203, -1116533442, 606149368, 115911217, 13929979], [-1847614, -1657909, 3048234]⟩
private theorem hp2_4 : posOK 4 8 9 1000000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨1000000000000, [0, -1, 0, 0], [-342125013368, 58976695451, 6300177725, -6421531316, 2148340489, -271494522, -14018016, 11736092], [804025, 804025, -2545113]⟩
private theorem hp2_5 : posOK 4 8 9 1000000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨10000000000000, [1, 0, 0, 0], [2405994569049, -330556586957, 215702766500, -19406443733, 18110435733, -303366114, 1293201369, 107816615], [-79504066, 29849570, -18568980]⟩
private theorem hp2_6 : posOK 4 8 9 1000000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨1000000000000, [-1, 0, 0, 0], [-142504095748, 65717124913, -10647182705, 5556583620, -613552273, 419928756, -9681261, 19104766], [1237527, -1579023, 1237527]⟩
private theorem hp2_7 : posOK 4 8 9 1000000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨1000000000000, [-1, 0, -1, 1], [-356675454459, 62247211840, 15548027235, 4879520799, -4379357783, -378352395, -46807067, 3598812], [3447444, 1063353, 3447444]⟩
private theorem hp2_8 : posOK 4 8 9 1000000000 w2 c2_8 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8]
private theorem ha2 : AllPos 4 8 9 1000000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, trivial⟩
private theorem hn2_0 : cutsNo 4 8 9 2 [9] s2 = true := by decide +kernel

/-- `n(4, 16) ≥ 6580`. -/
public theorem lower_4_16 : Cage.LowerBound 4 16 6580 :=
  lower_of_no_evenExcess 4 8 18 6580 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 10, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h

end LeapsInBounds.Proofs.CageEven
