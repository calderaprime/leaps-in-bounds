module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(15, 7) ≥ M(15, 3) + 6 = 3172`

Every order from the Moore order `M(15, 3) = 3166` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-56457514, -54975827), (-6375955, -3542486), (49999999, 51351783)]

private def za1 : CCert :=
  ⟨⟨10000000000, [0, 0, 1],
      [[3003608945, 0, 0], [1029082891, -6556535, 32293], [173092909, -1480541, 32293], [4101319, 81779, 2638]], 0⟩, 32293, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨10000000000, [0, 0, -1],
      [[-3003429587, 0, 0], [-1029130349, 6689479, -76109], [-172928620, 1624154, -19248], [-3981299, 61460, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp1 : rangePos 15 3 4 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 15 3 4 0 2 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(15, 7) ≥ M(15, 3) + 6 = 3172`. -/
theorem lower_15_7 : Cage.LowerBound 15 7 3172 := by
  refine lower_of_no_excess_odd 15 3 6 3172 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
