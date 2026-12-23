module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(18, 14) ≥ M + 26 = 51292360`

A graph of this kind with at most `M + 25` vertices, `M = 51292334`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 24 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(33577, 33764), (264176, 264510), (551911, 552062)]
private theorem hw1 : winOK 18 7 11 10000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000000, [0, 0, 1], [93206906857877, 8948608147605, 163949765260, -19164021504, -1753296605, -66027566, -965965], [55201, 4795, 111]⟩
private theorem hp1_0 : posOK 18 7 11 10000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000000000, [0, 0, -1], [-9314258925281657, -894482547485537, -16372729740573, 1917710584053, 175406624935, 6607270049, 96847275], [-5499300, -468400, 0]⟩
private theorem hp1_1 : posOK 18 7 11 10000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 18 7 11 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(3357027, 3377103), (26416198, 26452372), (55190599, 55206700)]
private theorem hw2 : winOK 18 7 12 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000000000000, [0, 1, 0], [340865738598327548, 6277525432182884, -1002198527476527, 5713155152962, 1677417182623, -49971169085, -609153302], [199835069, -16423529, 552592]⟩
private theorem hp2_0 : posOK 18 7 12 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000000000000, [0, -1, 0], [-3403473919402442, -62470333812974, 10039920203432, -56076634577, -16712125279, 503349894, 6293647], [-1981302, 181584, 11802]⟩
private theorem hp2_1 : posOK 18 7 12 1000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 18 7 12 [3, 12] c2_0 c2_1 = true := by decide +kernel

/-- `n(18, 14) ≥ 51292360`. -/
public theorem lower_18_14 : Cage.LowerBound 18 14 51292360 :=
  lower_of_no_evenExcess 18 7 24 51292360 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 13, e ∈ [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11] ++ [3, 12] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
