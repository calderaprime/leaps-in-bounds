module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(15, 9) ≥ M(15, 4) + 14 = 44340`

Every order from the Moore order `M(15, 4) = 44326` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-624968735, -618121200), (-277643026, -260713179), (189377590, 205242320), (590521906, 596304325)]

private def za1 : CCert :=
  ⟨⟨1000000000000, [0, 0, 0, 1],
      [[171145175290, 0, 0], [67965313048, -72272626, 49115], [16857795938, -30175915, 49115], [2563309776, -4933778, 17440], [154342650, 295646, -9707]], 0⟩, 49115, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000000, [0, 0, 0, -1],
      [[-171144067332, 0, 0], [-67965848947, 73031148, -173760], [-16857244821, 30924679, -81555], [-2562332901, 5688036, -14573], [-153515347, 457653, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 15 4 12 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 15 4 12 0 2 5 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 15 4 12 12 2 1 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-624415188, -618709745), (-276241263, -262135321), (190716749, 203935504), (591015504, 595833760)]

private def za2 : CCert :=
  ⟨⟨100000000000, [1, 0, 0, 0],
      [[13345359800, 0, 0], [-5514145849, 6047806, -19525], [1512635580, -3410980, 11761], [-260177396, 713091, -2576], [25028433, -81226, 258]], 0⟩, 11761, [0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000000, [-1, 0, 0, 0],
      [[-13345308842, 0, 0], [5513994543, -5995120, 1730], [-1512558860, 3455079, -7380], [260200368, -666904, 1730], [-24997287, 127069, -306]], 0⟩, 1730, [0, 0, 0, 0]⟩

private theorem zp2 : rangePos 15 4 10 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 15 4 10 10 2 1 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(15, 9) ≥ M(15, 4) + 14 = 44340`. -/
theorem lower_15_9 : Cage.LowerBound 15 9 44340 := by
  refine lower_of_no_excess_odd 15 4 14 44340 (by decide) (by omega)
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
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
