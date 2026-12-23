module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(17, 11) ≥ M(17, 5) + 20 = 1188406`

Every order from the Moore order `M(17, 5) = 1188386` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-7031577020, -7022900653), (-4285331837, -4260656174), (-344953933, -314132769), (3762183565, 3784014566), (6853172560, 6860181695)]

private def za1 : CCert :=
  ⟨⟨100000000000000, [1, 0, 1, 0, 1],
      [[50159333745820, 0, 0], [106936799159, -5923744369, 57151], [166629427489, 180734015, -281933], [94836309440, -8503898, -17120], [190952368365, 298248, 57151], [-2822928516, -137273, -12382]], 0⟩, 57151, [0, 0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000000, [-1, 0, -1, 0, -1],
      [[-50159332917026, 0, 0], [-106937972724, 5924221887, -182561], [-166628792634, -180347616, 302408], [-94836091004, 8906445, 4490], [-190952079491, 101431, -64100], [2823209854, 537046, 4838]], 0⟩, 302408, [0, 0, 0, 0, 0]⟩

private theorem zp1 : rangePos 17 5 12 1000000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 17 5 12 0 2 1 1000000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 17 5 12 12 2 1 1000000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-703373031, -702071551), (-429148129, -425446690), (-35266573, -30643284), (375670521, 378945231), (685141062, 686192444)]

private def za2 : CCert :=
  ⟨⟨1000000000000000, [0, 0, 0, 0, 1],
      [[102671329844292, 0, 0], [41444125282216, -4582464070, 1277451], [11378936054085, -2901197549, 1277451], [2321401348881, -762487514, 387132], [318935441517, -116369705, 63989], [26889753433, -9697438, 22344]], 0⟩, 1277451, [0, 0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨1000000000000000, [0, 0, 0, 0, -1],
      [[-102671326325856, 0, 0], [-41444130160606, 4584373740, -1662634], [-11378933839118, 2903340342, -1237112], [-2321399144770, 764693120, -337973], [-318933887638, 118581933, -49016], [-26888072205, 11911981, 0]], 0⟩, 0, [0, 0, 0, 0, 0]⟩

private theorem zp2 : rangePos 17 5 18 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 17 5 18 2 2 5 100000000 zw2 za2 zb2 = true := by
  decide +kernel

private theorem zr2_2 : rangeAll 17 5 18 14 2 3 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(17, 11) ≥ M(17, 5) + 20 = 1188406`. -/
theorem lower_17_11 : Cage.LowerBound 17 11 1188406 := by
  refine lower_of_no_excess_odd 17 5 20 1188406 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 1000000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 3) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 4) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 1000000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_2 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_2 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
