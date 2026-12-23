module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(7, 9) ≥ M(7, 4) + 6 = 1820`

Every order from the Moore order `M(7, 4) = 1814` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-416089783, -411895556), (-194997826, -184941529), (114226008, 123355475), (383537906, 386805304)]

private def za1 : CCert :=
  ⟨⟨10000000000, [0, 0, 0, 1],
      [[2015719471, 0, 0], [1123391536, -6589128, 83834], [401614600, -3775219, 52588], [86961281, -974967, 15151], [5267824, -74649, 2566]], 0⟩, 83834, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨10000000000, [0, 0, 0, -1],
      [[-2015701887, 0, 0], [-1123389979, 6587073, -83016], [-401618454, 3774058, -50474], [-86966359, 974158, -12672], [-5272953, 73972, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 7 4 2 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 7 4 2 0 2 1 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-418091868, -409692409), (-200000001, -179861176), (109566101, 127844329), (381848081, 388386943)]

private def za2 : CCert :=
  ⟨⟨1000000000, [0, 0, 0, 1],
      [[201578192, 0, 0], [112352074, -656264, 6532], [40178421, -373729, 6532], [8700091, -93105, 1668], [528961, -2954, 664]], 0⟩, 6532, [0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨10000000000, [0, 0, 0, -1],
      [[-2015687003, 0, 0], [-1123539907, 6602242, -80489], [-401714314, 3788241, -50237], [-86987549, 986279, -12693], [-5268545, 85329, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp2 : rangePos 7 4 4 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 7 4 4 2 2 2 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(7, 9) ≥ M(7, 4) + 6 = 1820`. -/
theorem lower_7_9 : Cage.LowerBound 7 9 1820 := by
  refine lower_of_no_excess_odd 7 4 6 1820 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
