module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEven_7_14
public import LeapsInBounds.Proofs.CageEvenThree
import Mathlib.Tactic

/-!
# `n(7, 14) ≥ M + 32 = 112006`

`CageEven.lower_7_14` gives `n(7, 14) ≥ M + 26 = 112000`, `M = 111974`. A graph of this kind with at most
`M + 31` vertices is bipartite (`lower_of_no_evenExcess`); the even excesses 26 to 30 (`eps = 13 … 15`)
are excluded by window certificates with a third column (`CageEvenThree`, Theorem CE3):
2 pair(s) of certificates and 1 list(s) of cuts. Chained by `lower_of_prior_even`.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEvenThree

open LeapsInBounds.Proofs.CageEven

-- eps = 13 (e = 26), cagee3_d7_g14_e26.json
private def w13 : List (ℤ × ℤ) := [(110240286, 127705151), (917180883, 948648318), (1941111394, 1955113967)]
private theorem hw13 : winOK 7 7 13 100000000 w13 = true := by decide +kernel
private def c13_0 : TCert := ⟨⟨100000000000000, [0, 0, 1], [14076105885596, 3095125514554, 180441716318, -37534940712, -9757735843, -854728905, 4792047], [2548721, 2548721, -77349]⟩, [0, 0, 0, -5346]⟩
private theorem hp13_0 : posOK3 7 7 13 100000000 w13 c13_0 = true := by decide +kernel
private def c13_1 : TCert := ⟨⟨100000000000000000, [0, 0, -1], [-11337259736529875, -2638750672926413, -104356499131565, 50204797163269, 11861452822637, 1197155273357, 44127300703], [-9319349023, -1943761097, 0]⟩, [0, -27230280, -9280734, -4332608]⟩
private theorem hp13_1 : posOK3 7 7 13 100000000 w13 c13_1 = true := by decide +kernel
private def c13_2 : TCert := ⟨⟨100000000000000, [0, 1, 0], [45563341955715, 3078230210598, -488958400584, 69497361524, 18518512818, 421537435, 161950191], [467828, -4074460, 467828]⟩, [0, 0, -2605]⟩
private theorem hp13_2 : posOK3 7 7 13 100000000 w13 c13_2 = true := by decide +kernel
private def c13_3 : TCert := ⟨⟨10000000000000, [0, -1, 0], [-3520869319226, -135261494296, 77642395527, -2161383460, -1056954510, 87334887, 2299359], [-2260762, 800886, 79884]⟩, [0, 0, -3265, -498]⟩
private theorem hp13_3 : posOK3 7 7 13 100000000 w13 c13_3 = true := by decide +kernel
private def c13_4 : TCert := ⟨⟨10000000000000000, [1, 0, 0], [5336903130158807, -400549451827447, 66972169871502, 2820153402359, 122696863956, 205989527708, 6560147004], [-3233872842, 585932052, 62137843]⟩, [0, 0, -3497928, -515933]⟩
private theorem hp13_4 : posOK3 7 7 13 100000000 w13 c13_4 = true := by decide +kernel
private def c13_5 : TCert := ⟨⟨100000000000, [-1, 0, 0], [-39300932047, 6349926453, -279082143, 36864398, 9574626, -300705, 185668], [355, -1289, 355]⟩, [0, 0, 0, -3]⟩
private theorem hp13_5 : posOK3 7 7 13 100000000 w13 c13_5 = true := by decide +kernel
private def c13_6 : TCert := ⟨⟨10000000000000, [1, 2, -2], [10159255934484, -649792538425, -107859398366, 17403664303, 4645571476, 276746884, 11646028], [-328336, -1288009, 0]⟩, [0, -22400, -2834, -2497]⟩
private theorem hp13_6 : posOK3 7 7 13 100000000 w13 c13_6 = true := by decide +kernel
private def s13 : List TCert := [c13_0, c13_1, c13_2, c13_3, c13_4, c13_5, c13_6]
private theorem ha13 : AllPos3 7 7 13 100000000 w13 s13 := by
  simp only [s13, AllPos3]
  exact ⟨hp13_0, hp13_1, hp13_2, hp13_3, hp13_4, hp13_5, hp13_6, trivial⟩
private theorem hn13 : cutsNo3 7 7 13 1 s13 = true := by decide +kernel

-- eps = 14 (e = 28), cagee3_d7_g14_e28.json
private def w14 : List (ℤ × ℤ) := [(1094, 1285), (9158, 9500), (19404, 19558)]
private theorem hw14 : winOK 7 7 14 1000 w14 = true := by decide +kernel
private def c14_0 : TCert := ⟨⟨1000000000000000, [0, 0, 1], [140761265794460, 30951219802586, 1804413376512, -375351375161, -97578158340, -8547308229, 47926156], [25464059, 25464059, -793935]⟩, [0, 0, 0, -52742]⟩
private theorem hp14_0 : posOK3 7 7 14 1000 w14 c14_0 = true := by decide +kernel
private def c14_1 : TCert := ⟨⟨100000000000, [0, 0, -1], [-11299165195, -2632400778, -103298004, 50380115, 11890804, 1201926, 44807], [-9482, -1929, 0]⟩, [0, -9, -6]⟩
private theorem hp14_1 : posOK3 7 7 14 1000 w14 c14_1 = true := by decide +kernel
private theorem hn14 : pairNo3 7 7 14 c14_0 c14_1 = true := by decide +kernel

-- eps = 15 (e = 30), cagee3_d7_g14_e30.json
private def w15 : List (ℤ × ℤ) := [(10894030, 12909496), (91473830, 95105087), (194000882, 195616675)]
private theorem hw15 : winOK 7 7 15 10000000 w15 = true := by decide +kernel
private def c15_0 : TCert := ⟨⟨10000000000000, [0, 0, 1], [1407629219860, 309513325245, 18044648758, -3753508060, -975773935, -85472280, 479597], [254382, 254382, -8166]⟩, [0, 0, 0, -520]⟩
private theorem hp15_0 : posOK3 7 7 15 10000000 w15 c15_0 = true := by decide +kernel
private def c15_1 : TCert := ⟨⟨1000000000000000, [0, 0, -1], [-112929610515282, -26313591324981, -1031252261178, 504091627640, 118956600263, 12027091639, 449179550], [-92486927, -19886435, 0]⟩, [0, -283450, -15028]⟩
private theorem hp15_1 : posOK3 7 7 15 10000000 w15 c15_1 = true := by decide +kernel
private theorem hn15 : pairNo3 7 7 15 c15_0 c15_1 = true := by decide +kernel

/-- `n(7, 14) ≥ 112006`. -/
public theorem lower_7_14 : Cage.LowerBound 7 14 112006 :=
  lower_of_prior_even 7 7 26 30 112000 112006 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) CageEven.lower_7_14
    fun eps h1 h2 m G _ sg h => by
    have key : eps = 13 ∨ eps = 14 ∨ eps = 15 := by omega
    rcases key with rfl | rfl | rfl
    · exact not_cuts3 (r := 1) (by decide) hw13 rfl ha13 hn13 h
    · exact not_pair3 (by decide) hw14 hp14_0 hp14_1 hn14 h
    · exact not_pair3 (by decide) hw15 hp15_0 hp15_1 hn15 h

end LeapsInBounds.Proofs.CageEvenThree
