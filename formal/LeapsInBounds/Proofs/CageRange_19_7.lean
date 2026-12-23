module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(19, 7) ≥ M(19, 3) + 8 = 6526`

Every order from the Moore order `M(19, 3) = 6518` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-63620663, -61896911), (-6625520, -3312945), (56933608, 58522431)]

private def za1 : CCert :=
  ⟨⟨1000000000, [0, 0, 1],
      [[292970311, 0, 0], [89965105, -396103, 820], [13562188, -80747, 820], [324245, 4187, -265]], 0⟩, 820, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000, [0, 0, -1],
      [[-292958824, 0, 0], [-89969667, 403772, -3173], [-13552162, 88433, -727], [-316324, 3471, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp1 : rangePos 19 3 6 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 19 3 6 0 2 2 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 19 3 6 6 2 1 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-63343667, -62195053), (-6070887, -3863445), (57207112, 58265940)]

private def za2 : CCert :=
  ⟨⟨100000000000, [0, 1, 0],
      [[47618699955, 0, 0], [-1351757409, 76081188, 2223], [-2722083125, -1069750, -164579], [36969621, 988432, 9364]], 0⟩, 9364, [0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000000, [0, -1, 0],
      [[-47618432676, 0, 0], [1351794168, -76017014, -9259], [2722190399, 1144111, 168110], [-36888464, -914883, -9830]], 0⟩, 168110, [0, 0, 0]⟩

private theorem zp2 : rangePos 19 3 4 10000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 19 3 4 4 2 1 10000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(19, 7) ≥ M(19, 3) + 8 = 6526`. -/
theorem lower_19_7 : Cage.LowerBound 19 7 6526 := by
  refine lower_of_no_excess_odd 19 3 8 6526 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
