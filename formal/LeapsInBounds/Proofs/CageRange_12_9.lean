module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(12, 9) ≥ M(12, 4) + 8 = 17577`

Every order from the Moore order `M(12, 4) = 17569` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-556023115, -550240315), (-250188907, -235999374), (164772412, 177963981), (522465241, 527250077)]

private def za1 : CCert :=
  ⟨⟨1000000000000, [0, 0, 0, 1],
      [[177680482959, 0, 0], [78133931013, -135646124, 342996], [21582300252, -62661914, 342996], [3645437278, -12303551, 50435], [228278850, -486174, 12457]], 0⟩, 342996, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000000, [0, 0, 0, -1],
      [[-177679613838, 0, 0], [-78134678256, 136174999, -521290], [-21581411705, 63224240, -265188], [-3645148295, 12885988, -52376], [-227895888, 1070572, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 12 4 7 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 12 4 7 0 1 8 100000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(12, 9) ≥ M(12, 4) + 8 = 17577`. -/
theorem lower_12_9 : Cage.LowerBound 12 9 17577 := by
  refine lower_of_no_excess 12 4 8 17577 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 4) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 5) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 6) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 7) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
