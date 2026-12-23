module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(5, 9) ≥ M(5, 4) + 6 = 432`

Every order from the Moore order `M(5, 4) = 426` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-34967997, -33390660), (-18086030, -14376297), (7494819, 10793461), (30683229, 31849474)]

private def za1 : CCert :=
  ⟨⟨1000000000, [0, 0, 0, 1],
      [[226328640, 0, 0], [144980655, -1916953, 45113], [60815370, -1226491, 45113], [15229124, -349752, 14720], [665946, -2232, 5956]], 0⟩, 45113, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000, [0, 0, 0, -1],
      [[-226244696, 0, 0], [-144962235, 1922905, -48476], [-60783844, 1249802, -35017], [-15239837, 379871, -10407], [-675588, 33750, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 5 4 4 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 5 4 4 0 2 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(5, 9) ≥ M(5, 4) + 6 = 432`. -/
theorem lower_5_9 : Cage.LowerBound 5 9 432 := by
  refine lower_of_no_excess_odd 5 4 6 432 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
