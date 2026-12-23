module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(6, 7) ≥ M(6, 3) + 5 = 192`

Every order from the Moore order `M(6, 3) = 187` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-36585868, -32323307), (-8913689, -991149), (27577017, 31236997)]

private def za1 : CCert :=
  ⟨⟨1000000000, [0, 0, 1],
      [[348304116, 0, 0], [179631918, -4946524, 69768], [45999741, -1577170, 69768], [280069, 269991, -59355]], 0⟩, 69768, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000, [0, 0, -1],
      [[-34769028, 0, 0], [-17991315, 535541, -24815], [-4569502, 197135, -9820], [-7952, 11200, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp1 : rangePos 6 3 4 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 6 3 4 0 1 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 6 3 4 4 1 1 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-36139343, -32970705), (-7868019, -1968867), (28108210, 30838724)]

private def za2 : CCert :=
  ⟨⟨100000000, [0, 1, 0],
      [[41841970, 0, 0], [-4577034, 961228, 1305], [-9395248, -47096, -22528], [429787, 42125, 5028]], 0⟩, 5028, [0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000, [0, -1, 0],
      [[-41771941, 0, 0], [4568459, -961066, -4909], [9426815, 59703, 23174], [-413191, -32484, -6072]], 0⟩, 23174, [0, 0, 0]⟩

private theorem zp2 : rangePos 6 3 3 10000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 6 3 3 3 1 1 10000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(6, 7) ≥ M(6, 3) + 5 = 192`. -/
theorem lower_6_7 : Cage.LowerBound 6 7 192 := by
  refine lower_of_no_excess 6 3 5 192 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
