module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(17, 7) ≥ M(17, 3) + 8 = 4650`

Every order from the Moore order `M(17, 3) = 4642` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-60309944, -58367378), (-6828788, -3104234), (53414178, 55196167)]

private def za1 : CCert :=
  ⟨⟨10000000000, [0, 0, 1],
      [[2962780071, 0, 0], [958090167, -5007270, 12570], [152109353, -1069291, 12570], [3646947, 61621, -4393]], 0⟩, 12570, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000, [0, 0, -1],
      [[-296261858, 0, 0], [-95816744, 512006, -4756], [-15197172, 117987, -1149], [-354143, 4877, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp1 : rangePos 17 3 6 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 17 3 6 0 2 4 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(17, 7) ≥ M(17, 3) + 8 = 4650`. -/
theorem lower_17_7 : Cage.LowerBound 17 7 4650 := by
  refine lower_of_no_excess_odd 17 3 8 4650 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
