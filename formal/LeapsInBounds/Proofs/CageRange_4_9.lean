module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(4, 9) ≥ M(4, 4) + 6 = 167`

Every order from the Moore order `M(4, 4) = 161` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 1 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-31317942, -28121678), (-18241261, -10869681), (4198119, 10588843), (25774096, 27989505)]

private def za1 : CCert :=
  ⟨⟨1000000000, [0, 0, 0, 1],
      [[250288968, 0, 0], [174883662, -3825526, 59412], [81597654, -2562888, 59412], [22637621, -662238, 15511], [548314, 249904, -52732]], 0⟩, 59412, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨1000000000, [0, 0, 0, -1],
      [[-249741767, 0, 0], [-174974443, 4161344, -156086], [-81607327, 2959716, -134487], [-22425831, 1029313, -45539], [-434628, 130371, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 4 4 5 10000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 4 4 5 0 1 3 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 4 4 5 5 1 1 10000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-30831699, -28981161), (-16729300, -12444430), (5663271, 9411172), (26299289, 27612858)]

private def za2 : CCert :=
  ⟨⟨100000000, [0, 0, 1, 0],
      [[29662761, 0, 0], [4227614, 1137242, 11849], [-10772985, 178995, -5912], [-6100511, -88048, -14506], [151832, 67131, 11849]], 0⟩, 11849, [0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000, [0, 0, -1, 0],
      [[-29580726, 0, 0], [-4192044, -1074293, -20040], [10891233, -107407, 29203], [6186725, 167968, 29203], [-56299, 14679, 7493]], 0⟩, 29203, [0, 0, 0, 0]⟩

private theorem zp2 : rangePos 4 4 3 10000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 4 4 3 3 1 1 10000000 zw2 za2 zb2 = true := by
  decide +kernel

private def zw3 : List (ℤ × ℤ) :=
  [(-31080511, -28576236), (-17467604, -11678177), (4954454, 10000001), (26043839, 27804234)]

private def zs3 : List CCert :=
  [⟨⟨100000000, [1, 0, 0, 0],
      [[15630361, 0, 0], [-11906104, 365381, -27326], [6596425, -357205, 27210], [-2704406, 189099, -12429], [404469, -23575, 2926]], 0⟩, 27210, [0, 0, 0, 0]⟩,
   ⟨⟨100000000, [-1, 0, 0, 0],
      [[-15559889, 0, 0], [11708180, -278675, 9208], [-6606613, 370511, -25511], [2638820, -153979, 10606], [-462045, 55046, -5256]], 0⟩, 10606, [0, 0, 0, 0]⟩,
   ⟨⟨100000000, [0, 1, 0, 0],
      [[29893595, 0, 0], [-9974808, -960237, -37895], [-3792941, 540772, -16510], [6648307, 106078, 27090], [-510956, 63722, -4872]], 0⟩, 27090, [0, 0, 0, 0]⟩,
   ⟨⟨1000000000, [0, -1, 0, 0],
      [[-297714615, 0, 0], [99064236, 10657889, 241088], [38818258, -5099256, 241088], [-66356567, -287246, -299627], [5706338, 15495, 110667]], 0⟩, 241088, [0, 0, 0, 0]⟩,
   ⟨⟨100000000, [0, 0, 1, 0],
      [[29667091, 0, 0], [4242822, 1144844, 11409], [-10785653, 183968, -8857], [-6104821, -81396, -13048], [166529, 73000, 11409]], 0⟩, 11409, [0, 0, 0, 0]⟩,
   ⟨⟨100000000, [0, 0, -1, 0],
      [[-29547897, 0, 0], [-4175749, -1073476, -15824], [10937154, -102655, 28845], [6233384, 180546, 28845], [-32365, 27546, 7587]], 0⟩, 28845, [0, 0, 0, 0]⟩,
   ⟨⟨1000000000, [0, 0, 0, 1],
      [[250150758, 0, 0], [175029053, -4197619, 174841], [81529825, -2870660, 174841], [22235257, -885560, 66916], [269687, 23531, 26325]], 0⟩, 174841, [0, 0, 0, 0]⟩,
   ⟨⟨1000000000, [0, 0, 0, -1],
      [[-249734250, 0, 0], [-174834540, 4138960, -166707], [-81449012, 2922948, -135626], [-22354294, 992852, -45266], [-412498, 96298, 0]], 0⟩, 0, [0, 0, 0, 0]⟩,
   ⟨⟨100000000, [2, 0, 1, -2],
      [[10932248, 0, 0], [-54487545, 2655619, -48741], [-13936535, -40425, 17546], [-16076764, 422433, -54383], [830629, -35988, 17546]], 0⟩, 17546, [0, 0, 0, 0]⟩]

private theorem zp3 : ∀ c ∈ zs3, cutPos 4 4 4 10000000 zw3 c = true := by
  simp only [zs3, List.forall_mem_cons]
  and_intros
  all_goals decide +kernel

/-- `n(4, 9) ≥ M(4, 4) + 6 = 167`. -/
theorem lower_4_9 : Cage.LowerBound 4 9 167 := by
  refine lower_of_no_excess 4 4 6 167 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact no_excess_of_range 10000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact no_excess_of_range_cuts 10000000 zw3 zs3 zp3 (by decide +kernel) h
  · exact no_excess_of_range 10000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h

end LeapsInBounds.Proofs.CageRange
