module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_8
import Mathlib.Tactic

/-!
# `N(8, 8) ≤ M(8, 8) - 16 = 7686385`

Every order from `M(8, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`).
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_8_8_12 : ¬ Reg G 8 8 12 :=
  no_reg_of_cert2 10000000000
    [(-50094498764, -50085649846), (-41732709577, -41703554432), (-28395456239, -28347131888), (-11420298682, -11363289308), (7175191796, 7227783458), (25024720871, 25062858621), (39792198308, 39812260779), (49521024886, 49526550018)]
    ⟨100000000000000, [1, 0, 1, 0, 1, 0, 1, 0],
      [[49966835792438, 1645734003, 5962], [-44090070381, 3688898249, 3843], [-32393956948, -250092316, -3250], [-45169770580, 26153967, 5962], [-30935313719, -3068597, -3383], [-47267667471, 380064, 4350], [-27553163432, -47768, 6], [-54094624506, 6276, -3463]], 3841202⟩
    ⟨1000000000000000, [-1, 0, -1, 0, -1, 0, -1, 0],
      [[-499668343649273, -16456732071, 0, 0], [440902673001, -36888557759, -157427, 0], [323941156886, 2501048403, 0, -887], [451698069344, -261508996, -127617, -502], [309353361779, 30682662, -15507, -210], [472676715359, -3822771, -97348, -58], [275531653077, 450958, -51915, -16], [540946246041, -90880, -17639, -3], [0, 0, -12242, 0], [0, -4059, -5702, 0]], -3841201⟩
    (by decide +kernel)

theorem no_reg_8_8_13 : ¬ Reg G 8 8 13 := by
  intro h
  have hm : moore 8 8 = 7686401 := by decide +kernel
  have n : Fintype.card V = 7686388 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-50094866643, -50085280313), (-41733922646, -41702337889), (-28397468528, -28345117113), (-11422674169, -11360913972), (7172999327, 7229973660), (25023130408, 25064446320), (39791361441, 39813095789), (49520794384, 49526779944)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [1, 0, 1, 0, 1, 0, 1, 0],
      [[49966835817196, 1645735700, 6006], [-44090062522, 3688900701, 4114], [-32393960703, -250092449, -3370], [-45169763567, 26153908, 6006], [-30935317425, -3068539, -3406], [-47267662980, 380053, 4358], [-27553163452, -47768, 4], [-54094627967, 6276, -3462]], 3841201⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000000, [-1, 0, -1, 0, -1, 0, -1, 0],
      [[-49966833998436, -1645743466, 5370], [44089948997, -3688928169, -8801], [32394084821, 250097572, 5370], [45169738349, -26154213, -7170], [30935323252, 3068849, 3775], [47267661838, -380046, -4480], [27553163792, 47751, 34], [54094627831, -6275, 3452]], -3841200⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

theorem no_reg_8_8_14 : ¬ Reg G 8 8 14 := by
  intro h
  have hm : moore 8 8 = 7686401 := by decide +kernel
  have n : Fintype.card V = 7686387 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-50095234457, -50084910713), (-41735135577, -41701121204), (-28399480721, -28343102234), (-11425049666, -11358538637), (7170806764, 7232163775), (25021539832, 25066033910), (39790524499, 39813930725), (49520563858, 49527009846)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨10000000000000, [1, 0, 1, 0, 1, 0, 1, 0],
      [[4996683584508, 164573752, 605], [-4409005404, 368890335, 439], [-3239396452, -25009259, -349], [-4516975639, 2615385, 605], [-3093532118, -306848, -343], [-4726765847, 38004, 437], [-2755316348, -4777, 0], [-5409463143, 628, -346]], 3841201⟩
    (by decide +kernel)
  have b2 := H ⟨10000000000000000, [-1, 0, -1, 0, -1, 0, -1, 0],
      [[-4996683452024678, -164565382093, -2, 0], [4409037472332, -368884384764, -1588334, 0], [3239418804332, 25011107943, 0, -8650], [4516981711721, -2614801715, -1273618, -4933], [3093535255313, 306971199, -151408, -2070], [4726766530573, -38136860, -969408, -572], [2755316606762, 4582043, -514931, -156], [5409463162659, -841480, -172123, -25], [0, 0, -121260, 0], [0, -31124, -56573, 0]], -3841200⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

theorem no_reg_8_8_15 : ¬ Reg G 8 8 15 := by
  intro h
  have hm : moore 8 8 = 7686401 := by decide +kernel
  have n : Fintype.card V = 7686386 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-50095602205, -50084541047), (-41736348371, -41699904378), (-28401492820, -28341087251), (-11427425175, -11356163302), (7168614106, 7234353803), (25019949144, 25067621392), (39789687482, 39814765588), (49520333309, 49527239726)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [1, 0, 1, 0, 1, 0, 1, 0],
      [[49966835876313, 1645739477, 6094], [-44090044937, 3688906205, 4657], [-32393968389, -250092750, -3609], [-45169749033, 26153778, 6094], [-30935324987, -3068408, -3451], [-47267653930, 380030, 4374], [-27553163503, -47769, -1], [-54094634888, 6276, -3461]], 3841200⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000000, [-1, 0, -1, 0, -1, 0, -1, 0],
      [[-49966833604640, -1645748700, 5268], [44089905104, -3688942221, -8739], [32394142286, 250099394, 5268], [45169718158, -26154249, -7169], [30935331502, 3068834, 3773], [47267652951, -380018, -4479], [27553163764, 47746, 35], [54094634744, -6274, 3452]], -3841199⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(8, 8) ≤ M(8, 8) - 16 = 7686385`. -/
theorem upper_8_8 : DegreeDiameter.UpperBound 8 8 7686385 := by
  have ht : 16 ≤ ∑ j ∈ Finset.range 8, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 8 16 7686385 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_8_8_0 (h.toDefE (by omega))
  · exact no_defE_8_8_1 (h.toDefE (by omega))
  · exact no_defE_8_8_2 (h.toDefE (by omega))
  · exact no_defE_8_8_3 (h.toDefE (by omega))
  · exact no_defE_8_8_4 (h.toDefE (by omega))
  · exact no_defE_8_8_5 (h.toDefE (by omega))
  · exact no_defE_8_8_6 (h.toDefE (by omega))
  · exact no_defE_8_8_7 (h.toDefE (by omega))
  · exact no_defE_8_8_8 (h.toDefE (by omega))
  · exact no_reg_8_8_9 h
  · exact no_reg_8_8_10 h
  · exact no_reg_8_8_11 h
  · exact no_reg_8_8_12 h
  · exact no_reg_8_8_13 h
  · exact no_reg_8_8_14 h
  · exact no_reg_8_8_15 h

end LeapsInBounds.Proofs.DegreeDiameterWide
