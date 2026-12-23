module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(16, 9) ≥ M(16, 4) + 10 = 57867`

Every order from the Moore order `M(16, 4) = 57857` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-645045368, -640426419), (-282985318, -271542807), (199999999, 210745839), (612665898, 616588175)]

private def za1 : CCert :=
  ⟨⟨1000000000000, [0, 0, 0, 1],
      [[169506695640, 0, 0], [65337446459, -60954886, 76261], [15707856951, -25005483, 76261], [2315569527, -4305387, 9295], [136733205, -165064, 2095]], 0⟩, 76261, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, -1],
      [[-16950641715, 0, 0], [-6533775932, 6111835, -12893], [-1570756496, 2518043, -5826], [-231545361, 448294, -1008], [-13659233, 34311, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 16 4 9 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 16 4 9 0 1 4 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 16 4 9 5 1 5 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-643782323, -641729790), (-279818390, -274733742), (203004041, 207779217), (613768964, 615512024)]

private def za2 : CCert :=
  ⟨⟨100000000000, [0, 0, 1, 0],
      [[36210330200, 0, 0], [4603668146, 22786955, 2476], [-1831370269, 1948030, 2476], [-605444004, -432719, -5005], [-8545991, 142464, 1066]], 0⟩, 2476, [0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000000, [0, 0, -1, 0],
      [[-36210226544, 0, 0], [-4603723226, -22690909, -39802], [1831504265, -1852913, 7233], [605533148, 528254, 3513], [8641913, -47017, -853]], 0⟩, 7233, [0, 0, 0, 0]⟩

private theorem zp2 : rangePos 16 4 4 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 16 4 4 4 1 1 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(16, 9) ≥ M(16, 4) + 10 = 57867`. -/
theorem lower_16_9 : Cage.LowerBound 16 9 57867 := by
  refine lower_of_no_excess 16 4 10 57867 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 3) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 4) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
