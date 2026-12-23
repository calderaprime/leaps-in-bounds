module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(18, 9) ≥ M(18, 4) + 11 = 93972`

Every order from the Moore order `M(18, 4) = 93961` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-685175959, -680939511), (-297904327, -287373007), (215729916, 225656689), (653187149, 656819050)]

private def za1 : CCert :=
  ⟨⟨1000000000000, [0, 0, 0, 1],
      [[166765916190, 0, 0], [60857183258, -44184689, 41492], [13820030651, -17248691, 41492], [1926013588, -2812339, 4688], [110198752, -105028, 1017]], 0⟩, 41492, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000000, [0, 0, 0, -1],
      [[-166765753511, 0, 0], [-60857405665, 44288264, -73390], [-13819850745, 17357126, -31555], [-1925941281, 2922351, -5173], [-110111882, 215224, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 18 4 10 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 18 4 10 0 1 6 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 18 4 10 7 1 4 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-684341228, -681799602), (-295805569, -289487452), (217727411, 223682911), (653922260, 656101269)]

private def za2 : CCert :=
  ⟨⟨100000000000, [0, 0, 1, 0],
      [[36325273403, 0, 0], [4420229733, 16727274, 1353], [-1598786180, 1362430, 1353], [-503493832, -282717, -2569], [-7210260, 87588, 503]], 0⟩, 1353, [0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨1000000000000, [0, 0, -1, 0],
      [[-363252082032, 0, 0], [-44203013489, -166674698, -230857], [15988770880, -13032539, 38934], [5035486878, 3421791, 18208], [72701947, -281839, -4015]], 0⟩, 38934, [0, 0, 0, 0]⟩

private theorem zp2 : rangePos 18 4 6 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 18 4 6 6 1 1 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(18, 9) ≥ M(18, 4) + 11 = 93972`. -/
theorem lower_18_9 : Cage.LowerBound 18 9 93972 := by
  refine lower_of_no_excess 18 4 11 93972 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 4) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 5) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 3) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
