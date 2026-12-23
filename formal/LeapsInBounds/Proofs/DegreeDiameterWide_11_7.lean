module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
public import LeapsInBounds.Proofs.RegularWindowThreeFast
public import LeapsInBounds.Proofs.DegreeDiameterWindow_11_7
import Mathlib.Tactic

/-!
# `N(11, 7) ≤ M(11, 7) - 24 = 12222198`

Every order from `M(11, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_11_7_18 : ¬ Reg G 11 7 18 := by
  intro h
  have hm : moore 11 7 = 12222222 := by decide +kernel
  have n : Fintype.card V = 12222204 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-5891648830, -5890056935), (-4625029386, -4619911216), (-2655798259, -2647719063), (-249090552, -240335967), (2225491655, 2232484370), (4365249516, 4369148931), (5813053686, 5814162051)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨10000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[4995969980716361, 110325002298, -1], [-2942033908827, 238605481303, -928026], [-4123700474249, -11500641062, -1], [-2808802389044, 846265893, -921453], [-4315538774708, -71734531, -210606], [-2500205628636, 4271971, -194455], [-4936696502298, -2308528, -173888], [0, 0, -15720], [0, -176430, 0], [0, 0, -2458], [0, 0, -437]], 6106752⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-49959698943403, -1103258016, 2444], [29420361293, -2386066904, 1664], [41237054357, 114990490, -5000], [28088019720, -8479494, 2444], [43155390476, 699672, -4080], [25002055899, -60357, -16], [49366965113, 5445, 1833]], -6106751⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

theorem no_reg_11_7_20 : ¬ Reg G 11 7 20 :=
  no_reg_of_cert2 1000000000
    [(-5891737035, -5889968261), (-4625313269, -4619626409), (-2656246860, -2647269965), (-249577080, -239849753), (2225102790, 2232872480), (4365032573, 4369365259), (5812992007, 5814223523)]
    ⟨10000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[4995969985435590, 110325184988, -1], [-2942033196713, 238605595719, -915234], [-4123698682341, -11500717074, -1], [-2808802887885, 846164989, -922886], [-4315537919113, -71846575, -212209], [-2500205628567, 4158140, -195849], [-4936696868142, -2422242, -174008], [0, 0, -15966], [0, -187804, 0], [0, 0, -2471], [0, 0, -437]], 6106751⟩
    ⟨10000000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-4995969898227443, -110325848623, 215026, -11755], [2942031357013, -238606249494, -84898, -9059], [4123706091159, 11499051054, -409769, 435], [2808801801753, -847944768, 215026, 435], [4315538449753, 69973258, -397080, -109], [2500205529516, -6035792, -4355, 23], [4936696888392, 544155, 183876, -4]], -6106750⟩
    (by decide +kernel)

theorem no_reg_11_7_22 : ¬ Reg G 11 7 22 :=
  no_reg_of_cert3F 1000000000
    [(-5891825214, -5889879562), (-4625597106, -4619341553), (-2656695437, -2646820840), (-250063626, -239363553), (2224713885, 2233260551), (4364815598, 4369581555), (5812930317, 5814284985)]
    ⟨10000000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[4995969964853575721, 110325914020647, -1231, -27334706], [-2942027439781496, 238605833605186, -919756241, -11], [-4123695697645453, -11500322492540, -606, 204], [-2808802368965884, 846309469141, -923359804, -429595], [-4315536739652558, -71763912788, -212658775, -201734], [-2500205549229072, 4211870212, -267584999, -117892], [-4936697217004737, -2378790079, -149082131, -21706], [0, 0, 0, 0], [0, -183602786, 0, -2352], [0, 0, -3366081, -625], [0, 0, -365810, 0]], 6106750⟩
    ⟨100000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-49959698900756, -1103260208, 2510], [29420380898, -2386070727, 2224], [41237031139, 114990517, -5202], [28088031538, -8479415, 2510], [43155373619, 699616, -4105], [25002055989, -60350, -10], [49366972422, 5446, 1832]], -6106749⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(11, 7) ≤ M(11, 7) - 24 = 12222198`. -/
theorem upper_11_7 : DegreeDiameter.UpperBound 11 7 12222198 := by
  have ht : 24 ≤ ∑ j ∈ Finset.range 7, (11 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 11 7 24 12222198 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_11_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_11_7_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_11_7_12 h
  · exact absurd even (by decide)
  · exact no_reg_11_7_14 h
  · exact absurd even (by decide)
  · exact no_reg_11_7_16 h
  · exact absurd even (by decide)
  · exact no_reg_11_7_18 h
  · exact absurd even (by decide)
  · exact no_reg_11_7_20 h
  · exact absurd even (by decide)
  · exact no_reg_11_7_22 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWide
