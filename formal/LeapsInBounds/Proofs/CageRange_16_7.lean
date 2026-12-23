module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(16, 7) ≥ M(16, 3) + 7 = 3864`

Every order from the Moore order `M(16, 3) = 3857` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-58255775, -56874166), (-6284420, -3638593), (51894367, 53158586)]

private def za1 : CCert :=
  ⟨⟨10000000000, [0, 1, 0],
      [[4715388122, 0, 0], [-161363185, 10927151, 446], [-325397492, -183616, -33525], [5278689, 169377, 2300]], 0⟩, 2300, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨10000000000, [0, -1, 0],
      [[-4715326036, 0, 0], [161370028, -10913342, -2382], [325423472, 200599, 34454], [-5259809, -152684, -2453]], 0⟩, 34454, [0, 0, 0]⟩

private theorem zp1 : rangePos 16 3 4 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 16 3 4 0 1 1 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 16 3 4 4 1 1 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-58585238, -56511080), (-6950895, -2979228), (51564465, 53461976)]

private def za2 : CCert :=
  ⟨⟨10000000000, [0, 0, 1],
      [[2982069872, 0, 0], [991770880, -5692330, 15866], [161954011, -1246800, 15866], [3876102, 76096, -5795]], 0⟩, 15866, [0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨1000000000, [0, 0, -1],
      [[-298187222, 0, 0], [-99187199, 583200, -5938], [-16178964, 138156, -1476], [-375210, 5870, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp2 : rangePos 16 3 6 10000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 16 3 6 1 1 3 10000000 zw2 za2 zb2 = true := by
  decide +kernel

private theorem zr2_2 : rangeAll 16 3 6 5 1 2 10000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(16, 7) ≥ M(16, 3) + 7 = 3864`. -/
theorem lower_16_7 : Cage.LowerBound 16 7 3864 := by
  refine lower_of_no_excess 16 3 7 3864 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_2 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_2 (j := 1) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
