module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(12, 7) ≥ M(12, 3) + 5 = 1602`

Every order from the Moore order `M(12, 3) = 1597` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-50682438, -48789948), (-6750875, -3150909), (43833346, 45540824)]

private def za1 : CCert :=
  ⟨⟨1000000000, [0, 1, 0],
      [[461523949, 0, 0], [-21759708, 2021566, 159], [-44017319, -45753, -11152], [963627, 42428, 1057]], 0⟩, 1057, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000, [0, -1, 0],
      [[-461496797, 0, 0], [21760997, -2017040, -1129], [44029184, 52468, 11594], [-955668, -35984, -1171]], 0⟩, 11594, [0, 0, 0]⟩

private theorem zp1 : rangePos 12 3 4 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 12 3 4 0 1 5 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(12, 7) ≥ M(12, 3) + 5 = 1602`. -/
theorem lower_12_7 : Cage.LowerBound 12 7 1602 := by
  refine lower_of_no_excess 12 3 5 1602 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 4) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
