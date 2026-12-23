module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowCuts
public import LeapsInBounds.Proofs.DegreeDiameterWide_4_10_e8_1
public import LeapsInBounds.Proofs.DegreeDiameterWide_4_10_e8_2
public import LeapsInBounds.Proofs.DegreeDiameterWide_4_10_e8_3
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
public import LeapsInBounds.Proofs.RegularWindowThreeFast
public import LeapsInBounds.Proofs.DegreeDiameterWindow_4_10
import Mathlib.Tactic

/-!
# `N(4, 10) ≤ M(4, 10) - 10 = 118087`

Every order from `M(4, 10)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_4_10_8 : ¬ Reg G 4 10 8 := by
  intro h
  have hm : moore 4 10 = 118097 := by decide +kernel
  have n : Fintype.card V = 118089 := by have := h.card; omega
  obtain ⟨r, s, F⟩ := three_facts h (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_threeF h F (by omega) (DW := 1000000000)
    (win := [(-3352085594, -3349464728), (-3004275503, -2995685999), (-2416501378, -2401967133), (-1620615190, -1602266747), (-678840595, -659542848), (328461666, 345974416), (1313042690, 1326743030), (2187798362, 2196725910), (2875004750, 2879393785), (3313468560, 3314632548)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_4_10_8_1, c_4_10_8_2, c_4_10_8_3, c_4_10_8_4, c_4_10_8_5, c_4_10_8_6, c_4_10_8_7, c_4_10_8_8, c_4_10_8_9, c_4_10_8_10, c_4_10_8_11, c_4_10_8_12, c_4_10_8_13, c_4_10_8_14, c_4_10_8_15, c_4_10_8_16, c_4_10_8_17, c_4_10_8_18, c_4_10_8_19, c_4_10_8_20, c_4_10_8_21, c_4_10_8_22, c_4_10_8_23, c_4_10_8_24, c_4_10_8_25, c_4_10_8_26],
      ∑ s ∈ Finset.range 10, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_4_10_8_1 ok_4_10_8_1,
      H c_4_10_8_2 ok_4_10_8_2,
      H c_4_10_8_3 ok_4_10_8_3,
      H c_4_10_8_4 ok_4_10_8_4,
      H c_4_10_8_5 ok_4_10_8_5,
      H c_4_10_8_6 ok_4_10_8_6,
      H c_4_10_8_7 ok_4_10_8_7,
      H c_4_10_8_8 ok_4_10_8_8,
      H c_4_10_8_9 ok_4_10_8_9,
      H c_4_10_8_10 ok_4_10_8_10,
      H c_4_10_8_11 ok_4_10_8_11,
      H c_4_10_8_12 ok_4_10_8_12,
      H c_4_10_8_13 ok_4_10_8_13,
      H c_4_10_8_14 ok_4_10_8_14,
      H c_4_10_8_15 ok_4_10_8_15,
      H c_4_10_8_16 ok_4_10_8_16,
      H c_4_10_8_17 ok_4_10_8_17,
      H c_4_10_8_18 ok_4_10_8_18,
      H c_4_10_8_19 ok_4_10_8_19,
      H c_4_10_8_20 ok_4_10_8_20,
      H c_4_10_8_21 ok_4_10_8_21,
      H c_4_10_8_22 ok_4_10_8_22,
      H c_4_10_8_23 ok_4_10_8_23,
      H c_4_10_8_24 ok_4_10_8_24,
      H c_4_10_8_25 ok_4_10_8_25,
      H c_4_10_8_26 ok_4_10_8_26,
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

theorem no_reg_4_10_9 : ¬ Reg G 4 10 9 :=
  no_reg_of_cert3F 1000000000
    [(-3352246773, -3349298223), (-3004807411, -2995143860), (-2417406114, -2401054347), (-1621761194, -1601118250), (-680048609, -658337759), (327363629, 347066118), (1312182678, 1327595925), (2187237473, 2197281117), (2874728840, 2879666544), (3313395362, 3314704854)]
    ⟨1000000000000, [1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
      [[497835606132, 193819988, 4311], [-2734518617, 520407014, 4311], [-2138924166, -77125215, -11693], [-2774043074, 18175096, 4311], [-2087667467, -4862027, -12206], [-2840698978, 1384759, 4311], [-1997414004, -404207, -8875], [-2971719053, 122098, -697], [-1783811818, -34390, -419], [-3408635660, 10798, -20680]], 58905⟩
    ⟨1000000000000, [-1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
      [[-497833165597, -193818033, 20637], [2734435173, -520479434, -13619], [2139132299, 77163430, 17699], [2773901772, -18184191, -9473], [2087705772, 4869980, 14043], [2840715164, -1386753, -5598], [1997408407, 405592, 9303], [2971719701, -122445, 489], [1783813262, 34194, 515], [3408634604, -10803, 20637]], -58904⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(4, 10) ≤ M(4, 10) - 10 = 118087`. -/
theorem upper_4_10 : DegreeDiameter.UpperBound 4 10 118087 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 10, (4 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 4 10 10 118087 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_4_10_0 (h.toDefE (by omega))
  · exact no_defE_4_10_1 (h.toDefE (by omega))
  · exact no_defE_4_10_2 (h.toDefE (by omega))
  · exact no_defE_4_10_3 (h.toDefE (by omega))
  · exact no_defE_4_10_4 (h.toDefE (by omega))
  · exact no_reg_4_10_5 h
  · exact no_reg_4_10_6 h
  · exact no_reg_4_10_7 h
  · exact no_reg_4_10_8 h
  · exact no_reg_4_10_9 h

end LeapsInBounds.Proofs.DegreeDiameterWide
