module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(13, 7) ≥ M(13, 3) + 8 = 2050`

Every order from the Moore order `M(13, 3) = 2042` up to the bound is excluded by window
certificates in range form (`CageRange`): 1 pair(s) of certificates and 1 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-52677376, -50944915), (-6604955, -3302891), (45980267, 47549870)]

private def za1 : CCert :=
  ⟨⟨10000000000, [0, 0, 1],
      [[3055671587, 0, 0], [1117908871, -8915415, 58533], [200861831, -2136505, 58533], [4627161, 132584, 4969]], 0⟩, 58533, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨10000000000, [0, 0, -1],
      [[-3055388229, 0, 0], [-1118007540, 9124029, -129257], [-200616441, 2361402, -34919], [-4462301, 92766, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp1 : rangePos 13 3 4 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 13 3 4 0 2 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-53082943, -50479913), (-7440964, -2480719), (45563661, 47920877)]

private def zs2 : List CCert :=
  [⟨⟨10000000000, [1, 0, 0],
      [[2298489287, 0, 0], [-918129222, -7865283, -144758], [204104996, 2772534, 47410], [-12496782, -184356, -6359]], 0⟩, 47410, [0, 0, 0]⟩,
   ⟨⟨1000000000, [-1, 0, 0],
      [[-229782333, 0, 0], [91778682, 818473, 375], [-20339357, -237619, -2054], [1302407, 56618, 375]], 0⟩, 375, [0, 0, 0]⟩,
   ⟨⟨10000000000, [0, 1, 0],
      [[4646381180, 0, 0], [-200159985, 17052401, -2107], [-404621203, -330819, -78303], [8168819, 352950, 6710]], 0⟩, 6710, [0, 0, 0]⟩,
   ⟨⟨10000000000, [0, -1, 0],
      [[-4646039903, 0, 0], [200168901, -16991168, -11545], [404798441, 425793, 83901], [-8052082, -261978, -8207]], 0⟩, 83901, [0, 0, 0]⟩,
   ⟨⟨10000000000, [0, 0, 1],
      [[3055791352, 0, 0], [1118039889, -8872069, 35054], [201021462, -2108141, 35054], [4708845, 160286, -15033]], 0⟩, 35054, [0, 0, 0]⟩,
   ⟨⟨100000000000, [0, 0, -1],
      [[-30553654803, 0, 0], [-11182479947, 91510228, -1273293], [-2006807169, 23838739, -350164], [-44555560, 1130789, 0]], 0⟩, 0, [0, 0, 0]⟩,
   ⟨⟨10000000000, [0, -1, 1],
      [[-1590689746, 0, 0], [1318431414, -26069163, 126399], [605383838, -1892281, 126399], [-3700499, -300005, -2000]], 0⟩, 126399, [0, 0, 0]⟩]

private theorem zp2 : ∀ c ∈ zs2, cutPos 13 3 6 10000000 zw2 c = true := by
  simp only [zs2, List.forall_mem_cons]
  and_intros
  all_goals decide +kernel

/-- `n(13, 7) ≥ M(13, 3) + 8 = 2050`. -/
theorem lower_13_7 : Cage.LowerBound 13 7 2050 := by
  refine lower_of_no_excess_odd 13 3 8 2050 (by decide) (by omega)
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
