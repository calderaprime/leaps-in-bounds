module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(14, 9) ≥ M(14, 4) + 10 = 33331`

Every order from the Moore order `M(14, 4) = 33321` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-602515610, -596762458), (-267925102, -253732877), (182370980, 195639234), (569048326, 573877507)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, 1],
      [[17301275252, 0, 0], [7092092144, -8811575, 15305], [1818664666, -3821667, 15305], [285637515, -699082, 2027], [17393668, -26901, 479]], 0⟩, 15305, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, -1],
      [[-17301223523, 0, 0], [-7092148939, 8840981, -24467], [-1818615086, 3852368, -11727], [-285623412, 730950, -2160], [-17374387, 58836, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 14 4 9 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 14 4 9 0 1 10 100000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(14, 9) ≥ M(14, 4) + 10 = 33331`. -/
theorem lower_14_9 : Cage.LowerBound 14 9 33331 := by
  refine lower_of_no_excess 14 4 10 33331 (by decide +kernel) (by decide +kernel)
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
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 8) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 9) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
