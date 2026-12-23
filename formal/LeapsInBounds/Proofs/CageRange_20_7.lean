module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(20, 7) ≥ M(20, 3) + 8 = 7629`

Every order from the Moore order `M(20, 3) = 7621` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-65343646, -63439369), (-6803169, -3140094), (58483739, 60242538)]

private def za1 : CCert :=
  ⟨⟨10000000000, [0, 0, 1],
      [[2915388025, 0, 0], [874084148, -3554152, 6666], [128656015, -707801, 6666], [3062782, 36921, -2086]], 0⟩, 6666, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨10000000000, [0, 0, -1],
      [[-2915289054, 0, 0], [-874138262, 3622444, -26229], [-128568479, 776119, -5892], [-2994925, 31106, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp1 : rangePos 20 3 7 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 20 3 7 0 1 5 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 20 3 7 6 1 2 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-65082343, -63722813), (-6277187, -3661844), (58744187, 60000001)]

private def za2 : CCert :=
  ⟨⟨100000000000, [0, 1, 0],
      [[47741661300, 0, 0], [-1282390623, 68356210, 435], [-2581581608, -895567, -132503], [33270694, 858546, 7114]], 0⟩, 7114, [0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000000, [0, -1, 0],
      [[-47741372847, 0, 0], [1282432859, -68279320, -8462], [2581711527, 984672, 136524], [-33173074, -770376, -7614]], 0⟩, 136524, [0, 0, 0]⟩

private theorem zp2 : rangePos 20 3 5 10000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 20 3 5 5 1 1 10000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(20, 7) ≥ M(20, 3) + 8 = 7629`. -/
theorem lower_20_7 : Cage.LowerBound 20 7 7629 := by
  refine lower_of_no_excess 20 3 8 7629 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 4) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_2 (j := 1) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
