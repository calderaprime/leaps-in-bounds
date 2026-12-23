module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(10, 10) ≥ M + 14 = 14776`

A graph of this kind with at most `M + 13` vertices, `M = 14762`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 12 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(3288, 3589), (23411, 23712)]
private theorem hw1 : winOK 10 5 3 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000, [1, 0], [7432488800, -231199783, 19430297, 3106259, 65167], [-18179, 0]⟩
private theorem hp1_0 : posOK 10 5 3 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000, [-1, 0], [-74075437, 2339526, -191285, -30726, -618], [197, 15]⟩
private theorem hp1_1 : posOK 10 5 3 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 10 5 3 [0] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(314383, 374040), (2325960, 2385617)]
private theorem hw2 : winOK 10 5 6 100000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000, [1, 0], [746657720, -22740226, 1985359, 315320, 6977], [-1819, 0]⟩
private theorem hp2_0 : posOK 10 5 6 100000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000, [-1, 0], [-73629440539, 2389515657, -185734484, -30123330, -557440], [160506, -14555]⟩
private theorem hp2_1 : posOK 10 5 6 100000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 10 5 6 [1, 2, 3, 4, 5, 6] c2_0 c2_1 = true := by decide +kernel

/-- `n(10, 10) ≥ 14776`. -/
public theorem lower_10_10 : Cage.LowerBound 10 10 14776 :=
  lower_of_no_evenExcess 10 5 12 14776 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 7, e ∈ [0] ++ [1, 2, 3, 4, 5, 6] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
