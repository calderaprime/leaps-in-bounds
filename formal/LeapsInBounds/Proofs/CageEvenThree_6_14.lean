module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEven_6_14
public import LeapsInBounds.Proofs.CageEvenThree
import Mathlib.Tactic

/-!
# `n(6, 14) ≥ M + 24 = 39086`

`CageEven.lower_6_14` gives `n(6, 14) ≥ M + 16 = 39078`, `M = 39062`. A graph of this kind with at most
`M + 23` vertices is bipartite (`lower_of_no_evenExcess`); the even excesses 16 to 22 (`eps = 8 … 11`)
are excluded by window certificates with a third column (`CageEvenThree`, Theorem CE3):
3 pair(s) of certificates and 1 list(s) of cuts. Chained by `lower_of_prior_even`.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEvenThree

open LeapsInBounds.Proofs.CageEven

-- eps = 8 (e = 16), cagee3_d6_g14_e16.json
private def w8 : List (ℤ × ℤ) := [(9141997, 10689743), (76347914, 79136536), (161721465, 162962344)]
private theorem hw8 : winOK 6 7 8 10000000 w8 = true := by decide +kernel
private def c8_0 : TCert := ⟨⟨1000000000000, [0, 0, 1], [147836626520, 37547534925, 2476929712, -681146874, -204923528, -21062806, 173797], [109070, 109070, -3843]⟩, [0, 0, 0, -407]⟩
private theorem hp8_0 : posOK3 6 7 8 10000000 w8 c8_0 = true := by decide +kernel
private def c8_1 : TCert := ⟨⟨100000000, [0, 0, -1], [-11980439, -3194339, -135561, 90501, 24942, 2967, 126], [-35, -8, 0]⟩, []⟩
private theorem hp8_1 : posOK3 6 7 8 10000000 w8 c8_1 = true := by decide +kernel
private def c8_2 : TCert := ⟨⟨1000000000000, [0, 1, 0], [456634132319, 35183717521, -6944848281, 1233679543, 379809873, 9991795, 4618170], [24806, -174607, 24806]⟩, [0, 0, -193]⟩
private theorem hp8_2 : posOK3 6 7 8 10000000 w8 c8_2 = true := by decide +kernel
private def c8_3 : TCert := ⟨⟨10000000000000, [0, -1, 0], [-3548394990784, -148274889742, 110126049145, -4210223318, -2183570068, 212928402, 5934991], [-7544144, 3490861, 399472]⟩, [0, 0, -24545, -4454]⟩
private theorem hp8_3 : posOK3 6 7 8 10000000 w8 c8_3 = true := by decide +kernel
private def c8_4 : TCert := ⟨⟨10000000000, [1, 0, 0], [5241415767, -470130019, 96087918, 4744204, 291492, 505944, 17927], [-11195, 2552, 307]⟩, [0, 0, -26, -5]⟩
private theorem hp8_4 : posOK3 6 7 8 10000000 w8 c8_4 = true := by decide +kernel
private def c8_5 : TCert := ⟨⟨1000000000000, [-1, 0, 0], [-382322334015, 75371734048, -3939670520, 658022660, 195849512, -7013604, 5468161], [18509, -53701, 18509]⟩, [0, 0, 0, -234]⟩
private theorem hp8_5 : posOK3 6 7 8 10000000 w8 c8_5 = true := by decide +kernel
private def c8_6 : TCert := ⟨⟨10000000000000, [1, 2, -2], [9997331126999, -801447371297, -149090463774, 31698751129, 9734098221, 690491253, 34116708], [-2038075, -5594510, 0]⟩, [0, -140405, 0, -6709]⟩
private theorem hp8_6 : posOK3 6 7 8 10000000 w8 c8_6 = true := by decide +kernel
private def s8 : List TCert := [c8_0, c8_1, c8_2, c8_3, c8_4, c8_5, c8_6]
private theorem ha8 : AllPos3 6 7 8 10000000 w8 s8 := by
  simp only [s8, AllPos3]
  exact ⟨hp8_0, hp8_1, hp8_2, hp8_3, hp8_4, hp8_5, hp8_6, trivial⟩
private theorem hn8 : cutsNo3 6 7 8 1 s8 = true := by decide +kernel

-- eps = 9 (e = 18), cagee3_d6_g14_e18.json
private def w9 : List (ℤ × ℤ) := [(9048544, 10789982), (76171958, 79309467), (161641987, 163038061)]
private theorem hw9 : winOK 6 7 9 10000000 w9 = true := by decide +kernel
private def c9_0 : TCert := ⟨⟨10000000000, [0, 0, 1], [1478288346, 375455653, 24766127, -6812345, -2049402, -210658, 1734], [1089, 1089, -40]⟩, [0, 0, 0, -4]⟩
private theorem hp9_0 : posOK3 6 7 9 10000000 w9 c9_0 = true := by decide +kernel
private def c9_1 : TCert := ⟨⟨100000000000000, [0, 0, -1], [-11969919041736, -3192213888609, -135136058875, 90586386121, 24959631216, 2970687835, 126682458], [-34597284, -8528529, 0]⟩, [0, -175545, -12604]⟩
private theorem hp9_1 : posOK3 6 7 9 10000000 w9 c9_1 = true := by decide +kernel
private theorem hn9 : pairNo3 6 7 9 c9_0 c9_1 = true := by decide +kernel

-- eps = 10 (e = 20), cagee3_d6_g14_e20.json
private def w10 : List (ℤ × ℤ) := [(89554539, 108906618), (759957685, 794822727), (1615622733, 1631135699)]
private theorem hw10 : winOK 6 7 10 100000000 w10 = true := by decide +kernel
private def c10_0 : TCert := ⟨⟨1000000000000, [0, 0, 1], [147823792880, 37544142867, 2476406447, -681300861, -204952535, -21067999, 173205], [108743, 108743, -4127]⟩, [0, 0, 0, -393]⟩
private theorem hp10_0 : posOK3 6 7 10 100000000 w10 c10_0 = true := by decide +kernel
private def c10_1 : TCert := ⟨⟨10000000000000000, [0, 0, -1], [-1195934058954894, -319008925606788, -13470414748244, 9067269240108, 2497699520558, 297399506745, 12722067125], [-3540964638, -828738756, 0]⟩, [0, -7095569, -4578175]⟩
private theorem hp10_1 : posOK3 6 7 10 100000000 w10 c10_1 = true := by decide +kernel
private theorem hn10 : pairNo3 6 7 10 c10_0 c10_1 = true := by decide +kernel

-- eps = 11 (e = 22), cagee3_d6_g14_e22.json
private def w11 : List (ℤ × ℤ) := [(8862719, 10991790), (75819335, 79654962), (161482318, 163188876)]
private theorem hw11 : winOK 6 7 11 10000000 w11 = true := by decide +kernel
private def c11_0 : TCert := ⟨⟨10000000000, [0, 0, 1], [1478233764, 375437886, 24763574, -6813217, -2049587, -210685, 1732], [1085, 1085, -43]⟩, [0, 0, 0, -4]⟩
private theorem hp11_0 : posOK3 6 7 11 10000000 w11 c11_0 = true := by decide +kernel
private def c11_1 : TCert := ⟨⟨100000000000000, [0, 0, -1], [-11948899235094, -3187962544143, -134279249537, 90757725671, 24994130498, 2977255827, 127752060], [-33417542, -8182082, 0]⟩, [0, -301251, -56609]⟩
private theorem hp11_1 : posOK3 6 7 11 10000000 w11 c11_1 = true := by decide +kernel
private theorem hn11 : pairNo3 6 7 11 c11_0 c11_1 = true := by decide +kernel

/-- `n(6, 14) ≥ 39086`. -/
public theorem lower_6_14 : Cage.LowerBound 6 14 39086 :=
  lower_of_prior_even 6 7 16 22 39078 39086 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) CageEven.lower_6_14
    fun eps h1 h2 m G _ sg h => by
    have key : eps = 8 ∨ eps = 9 ∨ eps = 10 ∨ eps = 11 := by omega
    rcases key with rfl | rfl | rfl | rfl
    · exact not_cuts3 (r := 1) (by decide) hw8 rfl ha8 hn8 h
    · exact not_pair3 (by decide) hw9 hp9_0 hp9_1 hn9 h
    · exact not_pair3 (by decide) hw10 hp10_0 hp10_1 hn10 h
    · exact not_pair3 (by decide) hw11 hp11_0 hp11_1 hn11 h

end LeapsInBounds.Proofs.CageEvenThree
