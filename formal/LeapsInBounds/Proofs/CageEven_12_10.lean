module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(12, 10) ≥ M + 12 = 32222`

A graph of this kind with at most `M + 11` vertices, `M = 32210`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 10 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(3998, 4408), (28592, 29002)]
private theorem hw1 : winOK 12 5 5 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000, [1, 0], [750603206, -18927357, 1290938, 172069, 3136], [-667, 0]⟩
private theorem hp1_0 : posOK 12 5 5 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000, [-1, 0], [-746778036, 19272999, -1259806, -169233, -2899], [719, 45]⟩
private theorem hp1_1 : posOK 12 5 5 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 12 5 5 [0, 1, 2, 3, 4, 5] c1_0 c1_1 = true := by decide +kernel

/-- `n(12, 10) ≥ 32222`. -/
public theorem lower_12_10 : Cage.LowerBound 12 10 32222 :=
  lower_of_no_evenExcess 12 5 10 32222 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 6, e ∈ [0, 1, 2, 3, 4, 5] := by decide +kernel
    have he := key eps (by omega)
    exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h

end LeapsInBounds.Proofs.CageEven
