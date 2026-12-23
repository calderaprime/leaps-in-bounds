module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(11, 9) ≥ M(11, 4) + 12 = 12234`

Every order from the Moore order `M(11, 4) = 12222` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-533009444, -523437584), (-245288770, -221876595), (151043122, 172732356), (495993999, 503842917)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, 1],
      [[18066060882, 0, 0], [8262350424, -17157380, 24879], [2379990325, -8115334, 24879], [419048766, -1508154, 9042], [26735816, 121448, -6662]], 0⟩, 24879, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, -1],
      [[-18065635310, 0, 0], [-8262527959, 17446508, -78252], [-2379817169, 8397667, -42062], [-418699024, 1790520, -8686], [-26455144, 161266, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 11 4 10 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 11 4 10 0 2 4 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 11 4 10 10 2 1 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-532098458, -524444640), (-242967414, -224247168), (153259050, 170602946), (496809108, 503086576)]

private def za2 : CCert :=
  ⟨⟨10000000000, [1, 0, 0, 0],
      [[1352350548, 0, 0], [-646800359, 1407917, -9268], [209642890, -941159, 6479], [-42955773, 235341, -1684], [4855308, -30598, 203]], 0⟩, 6479, [0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000000, [-1, 0, 0, 0],
      [[-13523282692, 0, 0], [6467425187, -13850081, 11625], [-2096132575, 9583871, -42735], [429622320, -2165015, 11625], [-48448516, 491231, -2511]], 0⟩, 11625, [0, 0, 0, 0]⟩

private theorem zp2 : rangePos 11 4 8 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 11 4 8 8 2 1 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(11, 9) ≥ M(11, 4) + 12 = 12234`. -/
theorem lower_11_9 : Cage.LowerBound 11 9 12234 := by
  refine lower_of_no_excess_odd 11 4 12 12234 (by decide) (by omega)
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
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
