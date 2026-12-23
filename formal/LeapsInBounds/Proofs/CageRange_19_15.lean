module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(19, 15) ≥ M(19, 7) + 52 = 684245970`

Every order from the Moore order `M(19, 7) = 684245918` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-78840802021, -78833869734), (-61445529125, -61422817855), (-34765593307, -34728930584), (-2490447616, -2449927414), (30485001384, 30517848539), (58895139463, 58913636960), (78080502251, 78085789057)]

private def za1 : CCert :=
  ⟨⟨10000000000000000000, [0, 0, 0, 0, 0, 0, 1],
      [[446797499419464492, 0, 0], [183624702359668494, 125319208671, -3796379], [54840880412537574, -280802211704, 1585098], [13595779992067566, -112070079837, 1585098], [2858507759166493, -28931485052, 517472], [492124451330703, -5525425304, 74429], [62113721195384, -714791965, 3064], [7042845114312, -59860191, -338]], 0⟩, 1585098, [0, 0, 0, 0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000000000000, [0, 0, 0, 0, 0, 0, -1],
      [[-44679749934908031, 0, 0], [-18362470249832900, -12527549034, 0], [-5484088041313030, 28084578134, -249629], [-1359577995916289, 11211369157, -179623], [-285850770825032, 2897508554, -35263], [-49212440907367, 556902946, -9018], [-6211367842389, 75839581, -808], [-704280211861, 10346410, 0]], 0⟩, 0, [0, 0, 0, 0, 0, 0, 0]⟩

private theorem zp1 : rangePos 19 7 48 10000000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 19 7 48 0 2 14 10000000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 19 7 48 34 2 8 10000000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-78840946325, -78833725193), (-61446002021, -61422344448), (-34766356951, -34728166614), (-2491291857, -2449083311), (30484316851, 30518532638), (58894753912, 58914022139), (78080392045, 78085899134)]

private def za2 : CCert :=
  ⟨⟨10000000000000000000, [1, 0, 1, 0, 1, 0, 0],
      [[4553886046630469156, 0, 0], [-183130786493348058, -23312289722511, 414237], [-54140607154744024, 911786195571, -5895928], [-13124997987222138, 86070340996, -452311], [-2125072493083075, 30176266811, -3000154], [-74554065558062, 5512923361, -187636], [778119646040602, 763147705, 414237], [-18152500847795, 105314843, -95938]], 0⟩, 414237, [0, 0, 0, 0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨10000000000000000000, [-1, 0, -1, 0, -1, 0, 0],
      [[-4553886046487109162, 0, 0], [183130786232011613, 23312385013954, -7312092], [54140607111225097, -911694752089, 3270602], [13124998061264474, -85978109577, 203072], [2125072593241195, -30084149274, 3270601], [74554149703385, -5420801873, 137839], [-778119561246968, -671024803, -451092], [18152586189834, -13192143, 70063]], 0⟩, 3270602, [0, 0, 0, 0, 0, 0, 0]⟩

private theorem zp2 : rangePos 19 7 50 10000000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 19 7 50 28 2 3 10000000000 zw2 za2 zb2 = true := by
  decide +kernel

private theorem zr2_2 : rangeAll 19 7 50 50 2 1 10000000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(19, 15) ≥ M(19, 7) + 52 = 684245970`. -/
theorem lower_19_15 : Cage.LowerBound 19 15 684245970 := by
  refine lower_of_no_excess_odd 19 7 52 684245970 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 4) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 5) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 6) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 7) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 8) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 9) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 10) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 11) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 12) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_1 (j := 13) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw2 za2 zb2 zp2 zr2_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw2 za2 zb2 zp2 zr2_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_2 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_2 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_2 (j := 3) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_2 (j := 4) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_2 (j := 5) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_2 (j := 6) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw1 za1 zb1 zp1 zr1_2 (j := 7) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000000 zw2 za2 zb2 zp2 zr2_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
