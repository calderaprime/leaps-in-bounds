module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowCuts
public import LeapsInBounds.Proofs.DegreeDiameterWindow_7_6
import Mathlib.Tactic

/-!
# `N(7, 6) ≤ M(7, 6) - 10 = 65308`

Every order from `M(7, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def c_7_6_8_1 : Cert :=
  ⟨100000000000000, [0, 0, -1, 1, -1, 0],
      [[-18637660150274, -1050146458, 392386, 4846], [-512712376334, -73378854492, 392385, 4837], [-1396796746738, -2220791426, -9978339, 4842], [-1288152940533, 3799001877, -22256969, 4842], [1066001599761, -48573756, 179418, -32484], [762181681579, -14025916, 392386, 4841], [0, 0, -851770, 0], [0, 0, -767390, 0], [0, 0, 0, -1116], [0, 0, 0, 0], [0, 0, -4298, 0]], -12253⟩

private def c_7_6_8_2 : Cert :=
  ⟨100000000000000, [9, -2, 10, -3, 10, -10],
      [[296748930906511, 148918528885, 0, 11], [-47265907305391, 568865992545, -9772699, -8], [-21899454515863, -19218043299, -106953763, -14], [-11422293776782, 9069181615, 0, -731175], [-6329115187960, 2198207581, -30134472, 1], [-7265951334659, 656194904, -50093104, -136061], [0, 0, 0, 0], [0, 0, 0, -13568], [0, 0, -839544, 0], [0, 0, -123645, 0]], 194605⟩

private def c_7_6_8_3 : Cert :=
  ⟨1000000000000, [1, 0, 0, 0, 0, 0],
      [[62296375130, 149944919, -159984], [-40053097329, 4681035, 25639], [19455237447, -23190894, 25639], [-8003949030, 14433484, -49524], [2619816640, -5633225, 21227], [-750960883, 1776031, -2568]], 4074⟩

private def c_7_6_8_4 : Cert :=
  ⟨100000000000000, [-1, 0, 0, 0, 0, 0],
      [[-6229722412513, -15220437023, 0, 1], [4005266731255, -690154675, -11512522, -7896], [-1945490889011, 2097161166, -2704376, 0], [800387165884, -1664851935, 0, 0], [-261977611342, 341213015, -1824762, 0], [75098209674, -133213411, -139777, -2631], [0, 0, -156547, 0], [0, 0, -89540, -276], [0, -7398680, -4657, -118], [0, 0, -17881, 0]], -4071⟩

private def c_7_6_8_5 : Cert :=
  ⟨100000000000, [0, 1, 0, 0, 0, 0],
      [[17001059723, -30187531, 13146], [-7900942503, -12298342, -35932], [1504508687, 8832136, 13146], [534981426, -2159363, 946], [-504849123, -57133, -3469], [222785611, 244202, 2215]], 11091⟩

private def c_7_6_8_6 : Cert :=
  ⟨1000000000000, [0, -1, 0, 0, 0, 0],
      [[-169989959707, 302096348, 38557], [79018408039, 122991519, 38557], [-15040066841, -88351181, -171478], [-5348356586, 21602944, -74433], [5049105886, 569940, 38557], [-2227772104, -2442409, -24914]], -11087⟩

private def c_7_6_8_7 : Cert :=
  ⟨10000000000000, [0, 0, 1, 0, 0, 0],
      [[2362216807506, 1891776255, 0, 1], [-467486123906, 3013755173, -964538, -1], [-291946522326, -774769193, -2999269, -77797], [139525239950, -189622017, 0, -27296], [11571902619, 82648690, -926971, -6086], [-31079869480, -11571370, -1319109, -1406], [0, 0, -328449, 0], [0, -2256761, -114219, 0]], 15454⟩

private def c_7_6_8_8 : Cert :=
  ⟨1000000000000, [0, 0, -1, 0, 0, 0],
      [[-236218215222, -189400278, -315815], [46753240217, -302058906, 181356], [29195977253, 76391441, 181356], [-13952041879, 17708358, -108195], [-1157048501, -9587347, -10441], [3108017747, -191066, 30729]], -15450⟩

private def c_7_6_8_9 : Cert :=
  ⟨1000000000000, [0, 0, 0, 1, 0, 0],
      [[248029855034, 31146402, 25474], [30303980150, -299852200, 25474], [-36601265964, -33433355, -224994], [-9723157158, 27749667, -116030], [5205033735, 4587702, 25474], [2823171458, -1835448, 19385]], 16170⟩

private def c_7_6_8_10 : Cert :=
  ⟨1000000000000, [0, 0, 0, -1, 0, 0],
      [[-248006652272, -31320304, 97553], [-30292344604, 299787602, -239248], [36606254363, 33421518, 97553], [9724921894, -27730749, 61547], [-5204403194, -4588366, -25862], [-2823047391, 1833623, -18393]], -16166⟩

private def c_7_6_8_11 : Cert :=
  ⟨1000000000000, [0, 0, 0, 0, 1, 0],
      [[198170888466, -147622412, 138270], [82171482646, 132066554, 138270], [6558155526, 65189404, 138075], [-10795885057, 7466297, -48069], [-6612491135, -4519837, -19410], [-1690760266, -1885958, -10385]], 12971⟩

private def c_7_6_8_12 : Cert :=
  ⟨1000000000000, [0, 0, 0, 0, -1, 0],
      [[-198167848428, 147656876, 27172], [-82172081778, -132055736, -261890], [-6557695864, -65203555, -81222], [10795681367, -7461652, 24581], [6612553734, 4518885, 27172], [1690743864, 1886575, 8157]], -12968⟩

private def c_7_6_8_13 : Cert :=
  ⟨1000000000000, [0, 0, 0, 0, 0, 1],
      [[85299803018, 78869657, -83656], [53351121491, -16019200, 26167], [24744135484, -20497242, 26167], [9222673589, -10324826, 15452], [2679798090, -3455706, 6690], [498822518, -689549, 1638]], 5559⟩

private def c_7_6_8_14 : Cert :=
  ⟨1000000000000, [0, 0, 0, 0, 0, -1],
      [[-85292303398, -78884859, 0], [-53348120666, 16017583, -73537], [-24743934214, 20498930, -36516], [-9223063414, 10325758, -10262], [-2680024029, 3456089, -1694], [-498878464, 689645, -121]], -5557⟩

theorem no_reg_7_6_8 : ¬ Reg G 7 6 8 := by
  intro h
  have hm : moore 7 6 = 65318 := by decide +kernel
  have n : Fintype.card V = 65310 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-4494439786, -4482422949), (-3283879211, -3248229358), (-1397142534, -1347407871), (820918073, 866091991), (2897469753, 2924523379), (4368268579, 4376249935)]) (by decide +kernel)
  rw [n] at total H
  have Hc : ∀ c ∈ [c_7_6_8_1, c_7_6_8_2, c_7_6_8_3, c_7_6_8_4, c_7_6_8_5, c_7_6_8_6, c_7_6_8_7, c_7_6_8_8, c_7_6_8_9, c_7_6_8_10, c_7_6_8_11, c_7_6_8_12, c_7_6_8_13, c_7_6_8_14],
      ∑ s ∈ Finset.range 6, c.wt s * (N s : ℤ) < c.limit := by
    simp only [List.forall_mem_cons]
    exact ⟨H c_7_6_8_1 (by decide +kernel),
      H c_7_6_8_2 (by decide +kernel),
      H c_7_6_8_3 (by decide +kernel),
      H c_7_6_8_4 (by decide +kernel),
      H c_7_6_8_5 (by decide +kernel),
      H c_7_6_8_6 (by decide +kernel),
      H c_7_6_8_7 (by decide +kernel),
      H c_7_6_8_8 (by decide +kernel),
      H c_7_6_8_9 (by decide +kernel),
      H c_7_6_8_10 (by decide +kernel),
      H c_7_6_8_11 (by decide +kernel),
      H c_7_6_8_12 (by decide +kernel),
      H c_7_6_8_13 (by decide +kernel),
      H c_7_6_8_14 (by decide +kernel),
      fun _ h => nomatch h⟩
  exact cuts_exclude _ N total Hc (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(7, 6) ≤ M(7, 6) - 10 = 65308`. -/
theorem upper_7_6 : DegreeDiameter.UpperBound 7 6 65308 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 6, (7 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 7 6 10 65308 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_7_6_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_6_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_6_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_7_6_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_7_6_8 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWide
