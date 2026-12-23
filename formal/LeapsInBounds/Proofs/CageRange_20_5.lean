module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(20, 5) ≥ M(20, 2) + 3 = 404`

Every order from the Moore order `M(20, 2) = 401` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-51097723, -46533119), (36533119, 41097723)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 1],
      [[55561159392, 0, 0], [11275058277, -292450516, 9233865], [-143157636, 4725601, -2095738]], 0⟩, 9233865, [0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, -1],
      [[-55555482571, 0, 0], [-11277560613, 293787291, -9444202], [142674951, -3773554, 2132049]], 0⟩, 2132049, [0, 0]⟩

private theorem zp1 : rangePos 20 2 2 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 20 2 2 0 1 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(20, 5) ≥ M(20, 2) + 3 = 404`. -/
theorem lower_20_5 : Cage.LowerBound 20 5 404 := by
  refine lower_of_no_excess 20 2 3 404 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
