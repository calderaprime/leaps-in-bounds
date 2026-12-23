module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(16, 5) ≥ M(16, 2) + 3 = 260`

Every order from the Moore order `M(16, 2) = 257` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-46533120, -41400549), (31400549, 36533120)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 1],
      [[56212252714, 0, 0], [12641276593, -413799130, 15973483], [-201695392, 8535753, -4168060]], 0⟩, 15973483, [0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, -1],
      [[-56201553644, 0, 0], [-12647098774, 416938646, -16504277], [200471250, -6422572, 4264028]], 0⟩, 4264028, [0, 0]⟩

private theorem zp1 : rangePos 16 2 2 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 16 2 2 0 1 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(16, 5) ≥ M(16, 2) + 3 = 260`. -/
theorem lower_16_5 : Cage.LowerBound 16 5 260 := by
  refine lower_of_no_excess 16 2 3 260 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
