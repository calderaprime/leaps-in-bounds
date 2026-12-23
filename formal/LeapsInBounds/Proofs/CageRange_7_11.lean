module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(7, 11) ≥ M(7, 5) + 14 = 10900`

Every order from the Moore order `M(7, 5) = 10886` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-438594725, -432037665), (-282426670, -264495581), (-43144959, -21667411), (216141010, 230907928), (415327336, 419990737)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, 0, 1],
      [[12788853563, 0, 0], [7668582672, -10896296, 22690], [3250302254, -8940255, 22690], [1027767380, -3451413, 22690], [216645262, -677534, 6189], [22441463, 76460, 376]], 0⟩, 22690, [0, 0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, 0, -1],
      [[-12788496979, 0, 0], [-7668546603, 11060171, -40758], [-3250327079, 9123268, -40452], [-1027537992, 3645883, -16783], [-216466851, 874841, -3689], [-22290840, 121140, 0]], 0⟩, 0, [0, 0, 0, 0, 0]⟩

private theorem zp1 : rangePos 7 5 12 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 7 5 12 0 2 3 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 7 5 12 10 2 2 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-437566962, -433201271), (-279493089, -267557121), (-39522908, -25224913), (218676344, 228511424), (416135567, 419242928)]

private def za2 : CCert :=
  ⟨⟨100000000000, [1, 0, 0, 0, 0],
      [[9089754517, 0, 0], [-5688410077, -7326651, -62924], [2573894338, 10520454, 19562], [-959326468, -4905784, -34995], [228017990, 1705581, 19562], [-44747387, 17367, -3895]], 0⟩, 19562, [0, 0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000000, [-1, 0, 0, 0, 0],
      [[-9089108197, 0, 0], [5688507583, 7638616, 33760], [-2573797283, -10113789, -67375], [959787296, 5276369, 39979], [-227498739, -1327118, -9389], [45180176, 360533, 3707]], 0⟩, 39979, [0, 0, 0, 0, 0]⟩

private theorem zp2 : rangePos 7 5 8 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 7 5 8 6 2 2 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(7, 11) ≥ M(7, 5) + 14 = 10900`. -/
theorem lower_7_11 : Cage.LowerBound 7 11 10900 := by
  refine lower_of_no_excess_odd 7 5 14 10900 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
