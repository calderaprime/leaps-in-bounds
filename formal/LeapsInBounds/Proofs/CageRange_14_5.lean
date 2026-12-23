module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(14, 5) ≥ M(14, 2) + 3 = 200`

Every order from the Moore order `M(14, 2) = 197` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-44051249, -38541019), (28541019, 34051249)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 1],
      [[56637947805, 0, 0], [13543492977, -510111229, 22156866], [-248001769, 12259443, -6310428]], 0⟩, 22156866, [0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, -1],
      [[-56622343616, 0, 0], [-13553159302, 515408187, -23099250], [245908825, -8818969, 6477478]], 0⟩, 6477478, [0, 0]⟩

private theorem zp1 : rangePos 14 2 2 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 14 2 2 0 1 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(14, 5) ≥ M(14, 2) + 3 = 200`. -/
theorem lower_14_5 : Cage.LowerBound 14 5 200 := by
  refine lower_of_no_excess 14 2 3 200 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
