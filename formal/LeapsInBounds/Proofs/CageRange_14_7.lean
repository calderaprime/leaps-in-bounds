module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(14, 7) ≥ M(14, 3) + 7 = 2570`

Every order from the Moore order `M(14, 3) = 2563` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-54976729, -52577615), (-7252108, -2672182), (47648911, 49829724)]

private def za1 : CCert :=
  ⟨⟨1000000000, [0, 0, 1],
      [[302802817, 0, 0], [107092171, -756552, 2642], [18605102, -174749, 2642], [440387, 12279, -1068]], 0⟩, 2642, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000, [0, 0, -1],
      [[-302770716, 0, 0], [-107108752, 778490, -9694], [-18579347, 196025, -2570], [-421278, 8916, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp1 : rangePos 14 3 6 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 14 3 6 0 1 4 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 14 3 6 6 1 1 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-54789421, -52791595), (-6866254, -3052030), (47841451, 49657850)]

private def za2 : CCert :=
  ⟨⟨1000000000, [1, 0, 0],
      [[229957800, 0, 0], [-88570986, -673224, -10713], [18851627, 225417, 3435], [-1113945, -15617, -446]], 0⟩, 3435, [0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000, [-1, 0, 0],
      [[-22991367, 0, 0], [8855411, 69847, 25], [-1880426, -19607, -146], [115019, 4419, 25]], 0⟩, 25, [0, 0, 0]⟩

private theorem zp2 : rangePos 14 3 5 10000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 14 3 5 4 1 2 10000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(14, 7) ≥ M(14, 3) + 7 = 2570`. -/
theorem lower_14_7 : Cage.LowerBound 14 7 2570 := by
  refine lower_of_no_excess 14 3 7 2570 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
