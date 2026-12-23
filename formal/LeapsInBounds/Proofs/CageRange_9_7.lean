module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(9, 7) ≥ M(9, 3) + 8 = 666`

Every order from the Moore order `M(9, 3) = 658` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 1 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-44171991, -41554366), (-7411130, -2471263), (36643254, 38965496)]

private def za1 : CCert :=
  ⟨⟨100000000, [0, 1, 0],
      [[44772512, 0, 0], [-2947338, 380160, 25], [-5989944, -11438, -3772], [177860, 11078, 499]], 0⟩, 499, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000, [0, -1, 0],
      [[-447600907, 0, 0], [29471392, -3788165, -6061], [59959013, 143387, 39763], [-1741537, -84364, -5985]], 0⟩, 39763, [0, 0, 0]⟩

private theorem zp1 : rangePos 9 3 4 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 9 3 4 0 2 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-44753118, -40803524), (-8688109, -1241561), (35994679, 39491634)]

private def zs2 : List CCert :=
  [⟨⟨100000000000, [1, 0, 0],
      [[23035732129, 0, 0], [-10982927989, -172891791, -6241671], [3056085123, 78466312, 2382142], [-218717877, -4878535, -386972]], 0⟩, 2382142, [0, 0, 0]⟩,
   ⟨⟨100000000000, [-1, 0, 0],
      [[-23000399674, 0, 0], [10969424243, 182516080, 263720], [-3021333217, -62679381, -1114316], [244121986, 19413628, 263720]], 0⟩, 263720, [0, 0, 0]⟩,
   ⟨⟨1000000000000, [0, 1, 0],
      [[447737532453, 0, 0], [-29483720485, 3826198335, -2505916], [-59960469418, -99046805, -36676206], [1794981556, 127522251, 4811570]], 0⟩, 4811570, [0, 0, 0]⟩,
   ⟨⟨100000000000, [0, -1, 0],
      [[-44746864427, 0, 0], [2945905179, -380743319, -1212277], [6010892935, 16258316, 3972703], [-170329021, -7252058, -777827]], 0⟩, 3972703, [0, 0, 0]⟩,
   ⟨⟨100000000000, [0, 0, 1],
      [[32224518516, 0, 0], [13918694555, -196964808, 1390830], [2964359028, -53525670, 1390830], [57173444, 6616200, -830944]], 0⟩, 1390830, [0, 0, 0]⟩,
   ⟨⟨1000000000000, [0, 0, -1],
      [[-322088051151, 0, 0], [-139284439363, 2081399272, -50265248], [-29541733474, 643762921, -16666995], [-500972512, 39719335, 0]], 0⟩, 0, [0, 0, 0]⟩,
   ⟨⟨100000000000, [-1, -3, 3],
      [[-60638069823, 0, 0], [61593648888, -1558058513, 10081536], [23834905955, -198778406, 10081536], [-135918393, -3896730, -5377157]], 0⟩, 10081536, [0, 0, 0]⟩]

private theorem zp2 : ∀ c ∈ zs2, cutPos 9 3 6 10000000 zw2 c = true := by
  simp only [zs2, List.forall_mem_cons]
  and_intros
  all_goals decide +kernel

/-- `n(9, 7) ≥ M(9, 3) + 8 = 666`. -/
theorem lower_9_7 : Cage.LowerBound 9 7 666 := by
  refine lower_of_no_excess_odd 9 3 8 666 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range_cuts 10000000 zw2 zs2 zp2 (by decide +kernel) h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
