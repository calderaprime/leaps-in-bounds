module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(7, 7) ≥ M(7, 3) + 6 = 308`

Every order from the Moore order `M(7, 3) = 302` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-39264611, -35744731), (-8233542, -1647768), (30912379, 33978273)]

private def za1 : CCert :=
  ⟨⟨1000000000, [0, 1, 0],
      [[431288141, 0, 0], [-38637374, 6739671, -888], [-78998490, -252535, -111464], [3083254, 272922, 20151]], 0⟩, 20151, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000, [0, -1, 0],
      [[-430775849, 0, 0], [38592072, -6718368, -29806], [79264616, 366781, 117983], [-2927739, -178934, -27485]], 0⟩, 117983, [0, 0, 0]⟩

private theorem zp1 : rangePos 7 3 4 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 7 3 4 0 2 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(7, 7) ≥ M(7, 3) + 6 = 308`. -/
theorem lower_7_7 : Cage.LowerBound 7 7 308 := by
  refine lower_of_no_excess_odd 7 3 6 308 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
