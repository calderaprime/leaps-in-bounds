module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(18, 5) ≥ M(18, 2) + 3 = 328`

Every order from the Moore order `M(18, 2) = 325` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-48874822, -44051248), (34051248, 38874822)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 1],
      [[55859596178, 0, 0], [11899354694, -344392926, 11960741], [-168253967, 6241069, -2897747]], 0⟩, 11960741, [0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, -1],
      [[-55851943532, 0, 0], [-11903090635, 346392248, -12285879], [167493208, -4855552, 2955376]], 0⟩, 2955376, [0, 0]⟩

private theorem zp1 : rangePos 18 2 2 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 18 2 2 0 1 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(18, 5) ≥ M(18, 2) + 3 = 328`. -/
theorem lower_18_5 : Cage.LowerBound 18 5 328 := by
  refine lower_of_no_excess 18 2 3 328 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
