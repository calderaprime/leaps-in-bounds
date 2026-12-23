module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowCuts
public import LeapsInBounds.Proofs.DegreeDiameterWindow_16_5
import Mathlib.Tactic

/-!
# `N(16, 5) ≤ M(16, 5) - 11 = 867846`

Every order from `M(16, 5)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`).
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def c_16_5_10_1 : Cert :=
  ⟨1000000000000, [-1, 1, -1, 1, -1],
      [[-3687759551, 68165793, 9391], [-2497507292, 143516544, -5232], [-3853756179, -4667679, 8482], [-2222302091, 229960, 0], [-4407114065, -12760, -2155]], -2952⟩

private def c_16_5_10_2 : Cert :=
  ⟨1000000000000, [1, -1, 1, -1, 0],
      [[-99979794041, -99370085, 2563], [-40526214755, -137899122, 2563], [-8293731351, 8291793, -10364], [-306402435, 740660, -500], [4076002367, 154215, 2083]], -86982⟩

private def c_16_5_10_3 : Cert :=
  ⟨1000000000000, [1, -1, 0, 0, 0],
      [[-152161123167, -127275368, 4648], [25693127074, -38975050, 4648], [9424413782, 14227091, 4648], [-6082331882, -1660701, -3483], [1583936496, -55754, 1014]], -132118⟩

private def c_16_5_10_4 : Cert :=
  ⟨1000000000000, [6, -8, 10, -10, 9],
      [[71093544523, -366129188, 19096, -659], [1333296103, -1343471324, 11936, -756], [-13536221438, 13957718, -92167, 20], [36652241752, 4420948, 6042, 20], [39746844492, -96293, 19517, -2]], 59425⟩

private def c_16_5_10_5 : Cert :=
  ⟨1000000000000, [6, -10, -1, -10, 10],
      [[-3760504594702, -286023834, -385256], [236809601457, -735747857, 12043], [224736124509, 8723848, 7550], [21039554221, -20214100, -2054], [26362833948, 170700, 12043]], -3265092⟩

private def c_16_5_10_6 : Cert :=
  ⟨1000000000000, [1, 0, 0, 0, 0],
      [[83221401473, -46070284, -31120], [-35384280803, -4027375, -2124], [10538810226, 3941646, 2658], [-2396645802, -1214632, -863], [412656444, 238456, 174]], 72210⟩

private def c_16_5_10_7 : Cert :=
  ⟨100000000000000, [-1, 0, 0, 0, 0],
      [[-8322130630397, 4607252984, 3091203, 0], [3538428252570, 402739085, 202063, 0], [-1053881101694, -394180373, -264103, 0], [239664569808, 121468398, 86387, 0], [-41265629858, -23843847, -17560, -35]], -72205⟩

private def c_16_5_10_8 : Cert :=
  ⟨1000000000000, [0, 1, 0, 0, 0],
      [[235382983860, 81200070, 2773], [-61077568464, 34949760, -22887], [1114443956, -10286067, 2773], [3685675089, 446160, 1527], [-1171278101, 294207, -649]], 204330⟩

private def c_16_5_10_9 : Cert :=
  ⟨1000000000000, [0, -1, 0, 0, 0],
      [[-235382689446, -81203495, 15412], [61077494330, -34948378, 15412], [-1114422449, 10285674, -602], [-3685680122, -446110, -2024], [1171279018, -294206, 736]], -204325⟩

private def c_16_5_10_10 : Cert :=
  ⟨1000000000000, [0, 0, 1, 0, 0],
      [[314954833943, -19212512, 39144], [-6390699966, -62115563, 2260], [-20759422911, 2016486, -8761], [979093052, 2070332, 359], [1459788800, -90636, 833]], 273259⟩

private def c_16_5_10_11 : Cert :=
  ⟨1000000000000, [0, 0, -1, 0, 0],
      [[-314954589705, 19211571, -39500], [6390697066, 62112267, -2275], [20759424296, -2016265, 8750], [-979093140, -2070197, -358], [-1459789199, 90620, -832]], -273253⟩

private def c_16_5_10_12 : Cert :=
  ⟨1000000000000, [0, 0, 0, 1, 0],
      [[262773189722, -47117108, 15457], [59828770000, 36807180, 15457], [-3041311161, 7952278, 2885], [-4796828919, -331134, -1849], [-1032278192, -300591, -374]], 228121⟩

private def c_16_5_10_13 : Cert :=
  ⟨100000000000, [0, 0, 0, -1, 0],
      [[-26277297882, 4711714, -303], [-5982881366, -3680617, -2019], [304132514, -795219, -151], [479682574, 33113, 153], [103227876, 30058, 43]], -228116⟩

private def c_16_5_10_14 : Cert :=
  ⟨1000000000000, [0, 0, 0, 0, 1],
      [[103668103540, 31201182, -14571], [43023725097, -5615232, 1969], [12147496786, -3624402, 1969], [2528702935, -970610, 476], [331111336, -141449, 82]], 89938⟩

private def c_16_5_10_15 : Cert :=
  ⟨1000000000000, [0, 0, 0, 0, -1],
      [[-103668004039, -31202135, 15689], [-43023726421, 5615318, -2485], [-12147494861, 3624450, -1824], [-2528703251, 970628, -510], [-331111280, 141451, -76]], -89935⟩

theorem no_defE_16_5_10 : ¬ DefE G 16 5 10 := by
  intro h
  have hm : moore 16 5 = 867857 := by decide +kernel
  have n : Fintype.card V = 867847 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 1000000000)
    (win := [(-6811965987, -6803712776), (-4158414772, -4134988905), (-343892665, -314696494), (3636498413, 3657144189), (6633703367, 6640325629)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_16_5_10_1, c_16_5_10_2, c_16_5_10_3, c_16_5_10_4, c_16_5_10_5, c_16_5_10_6, c_16_5_10_7, c_16_5_10_8, c_16_5_10_9, c_16_5_10_10, c_16_5_10_11, c_16_5_10_12, c_16_5_10_13, c_16_5_10_14, c_16_5_10_15],
      ∑ s ∈ Finset.range 5, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_16_5_10_1 (by decide +kernel),
      H c_16_5_10_2 (by decide +kernel),
      H c_16_5_10_3 (by decide +kernel),
      H c_16_5_10_4 (by decide +kernel),
      H c_16_5_10_5 (by decide +kernel),
      H c_16_5_10_6 (by decide +kernel),
      H c_16_5_10_7 (by decide +kernel),
      H c_16_5_10_8 (by decide +kernel),
      H c_16_5_10_9 (by decide +kernel),
      H c_16_5_10_10 (by decide +kernel),
      H c_16_5_10_11 (by decide +kernel),
      H c_16_5_10_12 (by decide +kernel),
      H c_16_5_10_13 (by decide +kernel),
      H c_16_5_10_14 (by decide +kernel),
      H c_16_5_10_15 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(16, 5) ≤ M(16, 5) - 11 = 867846`. -/
theorem upper_16_5 : DegreeDiameter.UpperBound 16 5 867846 := by
  have ht : 11 ≤ ∑ j ∈ Finset.range 5, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 5 11 867846 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_16_5_0 (h.toDefE (by omega))
  · exact no_defE_16_5_1 (h.toDefE (by omega))
  · exact no_defE_16_5_2 (h.toDefE (by omega))
  · exact no_defE_16_5_3 (h.toDefE (by omega))
  · exact no_defE_16_5_4 (h.toDefE (by omega))
  · exact no_defE_16_5_5 (h.toDefE (by omega))
  · exact no_defE_16_5_6 (h.toDefE (by omega))
  · exact no_defE_16_5_7 (h.toDefE (by omega))
  · exact no_defE_16_5_8 (h.toDefE (by omega))
  · exact no_defE_16_5_9 (h.toDefE (by omega))
  · exact no_defE_16_5_10 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWide
