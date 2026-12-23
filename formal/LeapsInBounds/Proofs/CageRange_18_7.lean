module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(18, 7) ≥ M(18, 3) + 8 = 5535`

Every order from the Moore order `M(18, 3) = 5527` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 1 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-61841495, -60319771), (-6427180, -3505934), (55347429, 56746952)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 1, 0],
      [[47481635167, 0, 0], [-1429062177, 85269553, 765], [-2879114771, -1243124, -204586], [41363286, 1195972, 12318]], 0⟩, 12318, [0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, -1, 0],
      [[-47481151608, 0, 0], [1429117522, -85148668, -15099], [2879331663, 1388758, 211751], [-41205908, -1052137, -13343]], 0⟩, 211751, [0, 0, 0]⟩

private theorem zp1 : rangePos 18 3 5 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 18 3 5 0 1 6 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-61987228, -60160582), (-6721142, -3214670), (55201897, 56881725)]

private def za2 : CCert :=
  ⟨⟨1000000000, [0, 0, 1],
      [[294542346, 0, 0], [92753441, -443866, 1010], [14339396, -92571, 1010], [343685, 5033, -339]], 0⟩, 1010, [0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨1000000000, [0, 0, -1],
      [[-294528620, 0, 0], [-92759258, 453090, -3865], [-14327606, 101715, -908], [-334481, 4089, 0]], 0⟩, 0, [0, 0, 0]⟩

private theorem zp2 : rangePos 18 3 6 10000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 18 3 6 6 1 1 10000000 zw2 za2 zb2 = true := by
  decide +kernel

private def zw3 : List (ℤ × ℤ) :=
  [(-62131883, -59999999), (-7015622, -2923388), (55055271, 57015622)]

private def zs3 : List CCert :=
  [⟨⟨100000000000000, [1, 0, 0],
      [[23065972775665, 0, 0], [-7847333827544, -39908030334, -424400923], [1446990898102, 11527929599, 118059204], [-74573311613, -680158940, -13188031]], 0⟩, 118059204, [0, 0, 0]⟩,
   ⟨⟨10000000000000, [-1, 0, 0],
      [[-2306405503860, 0, 0], [784599556340, 4108792646, 738119], [-144484972826, -1020598083, -4942044], [7618373913, 197889122, 738119]], 0⟩, 738119, [0, 0, 0]⟩,
   ⟨⟨100000000000000, [0, 1, 0],
      [[47481700501938, 0, 0], [-1429066659515, 85349296092, -4375549], [-2879472920702, -1192108157, -202223002], [41418965259, 1248784334, 12114581]], 0⟩, 12114581, [0, 0, 0]⟩,
   ⟨⟨10000000000000, [0, -1, 0],
      [[-4748089643138, 0, 0], [142913649359, -8516002796, -2061832], [287988832560, 144028436, 21402642], [-4112857802, -100565324, -1396774]], 0⟩, 21402642, [0, 0, 0]⟩,
   ⟨⟨1000000000000, [0, 0, 1],
      [[294542349418, 0, 0], [92754622247, -443561550, 998637], [14340579758, -92306509, 998637], [343609209, 5309327, -336865]], 0⟩, 998637, [0, 0, 0]⟩,
   ⟨⟨10000000000000, [0, 0, -1],
      [[-2945285673871, 0, 0], [-927629466112, 4533705956, -38455629], [-143284738647, 1019529830, -9087166], [-3344320072, 43097696, 0]], 0⟩, 0, [0, 0, 0]⟩,
   ⟨⟨10000000000000, [0, -1, 1],
      [[-1802758563446, 0, 0], [1070514197470, -12994062967, 24081506], [431278050924, -839710815, 24081506], [-758137363, -105748892, -7382094]], 0⟩, 24081506, [0, 0, 0]⟩]

private theorem zp3 : ∀ c ∈ zs3, cutPos 18 3 7 10000000 zw3 c = true := by
  simp only [zs3, List.forall_mem_cons]
  and_intros
  all_goals decide +kernel

/-- `n(18, 7) ≥ M(18, 3) + 8 = 5535`. -/
theorem lower_18_7 : Cage.LowerBound 18 7 5535 := by
  refine lower_of_no_excess 18 3 8 5535 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 4) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 5) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range_cuts 10000000 zw3 zs3 zp3 (by decide +kernel) h

end LeapsInBounds.Proofs.CageRange
