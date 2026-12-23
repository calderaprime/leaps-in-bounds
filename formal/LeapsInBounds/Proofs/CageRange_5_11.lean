module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(5, 11) ≥ M(5, 5) + 10 = 1716`

Every order from the Moore order `M(5, 5) = 1706` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-363168376, -352983360), (-242629976, -215413615), (-47984004, -16155887), (168367297, 189909406), (336656588, 343401927)]

private def za1 : CCert :=
  ⟨⟨10000000000, [0, 0, 0, 0, 1],
      [[1482898629, 0, 0], [1018930450, -4204226, 28563], [508123340, -3712848, 28563], [189774653, -1658465, 28563], [46587538, -372232, 8602], [4476668, 57002, 508]], 0⟩, 28563, [0, 0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, 0, -1],
      [[-14826105367, 0, 0], [-10188208333, 42924467, -403732], [-5081164433, 38221712, -437027], [-1896306491, 17836904, -212583], [-464946182, 5030227, -54967], [-44093878, 743569, 0]], 0⟩, 0, [0, 0, 0, 0, 0]⟩

private theorem zp1 : rangePos 5 5 8 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 5 5 8 0 2 5 100000000 zw1 za1 zb1 = true := by
  decide +kernel

/-- `n(5, 11) ≥ M(5, 5) + 10 = 1716`. -/
theorem lower_5_11 : Cage.LowerBound 5 11 1716 := by
  refine lower_of_no_excess_odd 5 5 10 1716 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 4) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
