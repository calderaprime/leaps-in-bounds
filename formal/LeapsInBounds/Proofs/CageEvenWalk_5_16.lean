module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEven_5_16
public import LeapsInBounds.Proofs.CageEvenWalk
import Mathlib.Tactic

/-!
# `n(5, 16) ≥ M + 32 = 43722`

`CageEven.lower_5_16` gives `n(5, 16) ≥ M + 28 = 43718`, `M = 43690`. A graph of this kind with at most
`M + 31` vertices is bipartite (`lower_of_no_evenExcess`); the even excesses 28 to 30 (`eps = 14 … 15`)
are excluded by window certificates with walk rows (`CageEvenWalk`, Theorem CEW):
0 pair(s) of certificates and 2 list(s) of cuts. Chained by `lower_of_prior_even`.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEvenWalkCells

open LeapsInBounds.Proofs.CageEven LeapsInBounds.Proofs.CageEvenThree
  LeapsInBounds.Proofs.CageEvenWalk

-- eps = 14 (e = 28), cagew_d5_g16_e28.json
private def w14 : List (ℤ × ℤ) := [(0, 30019720), (22010965504, 24873121725), (78436671307, 81533309111), (135965695949, 137150216685)]
private theorem hw14 : winOK 5 8 14 10000000000 w14 = true := by decide +kernel
private def c14_0 : TCert := ⟨⟨100000000000000000, [0, 0, 0, 1], [10102304457968630, 3555433034797235, 434763380671861, -69240646150447, -45296501528806, -10706330748352, -1315638755537, -47330299247], [0, 0, -3056804213, -783974946, -124115244]⟩, [-491869786]⟩
private theorem hp14_0 : posOKW 5 8 14 10000000000 w14 c14_0 = true := by decide +kernel
private def c14_1 : TCert := ⟨⟨10000000000000000, [0, 0, 0, -1], [-939480615872484, -337841347887808, -39043716344142, 8033191269356, 4806126489639, 1138711011511, 147775386112, 7968949847], [-2178431751, -914997644, -103991249]⟩, [-910279, -5939382, -1283030]⟩
private theorem hp14_1 : posOKW 5 8 14 10000000000 w14 c14_1 = true := by decide +kernel
private def c14_2 : TCert := ⟨⟨1000, [0, 0, 1, 0], [473, 49, -9, 0, 1, 0, 0, 0], [0, 0, 0]⟩, [0, 0, 0, 0]⟩
private theorem hp14_2 : posOKW 5 8 14 10000000000 w14 c14_2 = true := by decide +kernel
private def c14_3 : TCert := ⟨⟨1000000, [0, 0, -1, 0], [-274995, -31552, 13687, 1556, -500, -37, 17, 0], [-1, 0, 0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp14_3 : posOKW 5 8 14 10000000000 w14 c14_3 = true := by decide +kernel
private def c14_4 : TCert := ⟨⟨100000000000000000, [0, 1, 0, 0], [40467880862693385, -3192981247355018, -124223789448869, 366750008938676, -51282639812864, 10978051048675, 1379152921159, 59970607607], [-45103030190, -32074417280, 0, -3383802490]⟩, [-592058963, -246851233, -12462548]⟩
private theorem hp14_4 : posOKW 5 8 14 10000000000 w14 c14_4 = true := by decide +kernel
private def c14_5 : TCert := ⟨⟨100000000000000000, [0, -1, 0, 0], [-40234200243556769, 3251612146492023, 139213266531140, -362906517195516, 52234902615588, -10751110559605, -1325710544015, -49325145272], [0, 0, -16472584806, 0, -290612619]⟩, [-1819177185, 0, 0, -4001334]⟩
private theorem hp14_5 : posOKW 5 8 14 10000000000 w14 c14_5 = true := by decide +kernel
private def c14_6 : TCert := ⟨⟨100000000000000000, [1, 0, 0, 0], [22177753233174969, -3455466812482891, 1074034916021256, -137885670257986, 47566443351844, -3766123725293, 1720210495268, 38556051015], [-108278437577, 0, -9393259041, 0, -462575204]⟩, [-198946638, -79279204, -57094516]⟩
private theorem hp14_6 : posOKW 5 8 14 10000000000 w14 c14_6 = true := by decide +kernel
private def c14_7 : TCert := ⟨⟨10000000000000000, [-1, 0, 0, 0], [-1647761355374442, 488001768749491, -71734086449802, 22690303449679, -2536094676838, 924848545653, -41525337341, 22231219023], [0, -1595809493, 0, -109577065]⟩, [0, -25948917, 0, -3190762]⟩
private theorem hp14_7 : posOKW 5 8 14 10000000000 w14 c14_7 = true := by decide +kernel
private def c14_8 : TCert := ⟨⟨100000000000000000, [-5, -2, -6, 6], [-302282509808823743, 24546574975533348, 5320188329189660, 379444235556731, -730721857866074, -95605955912352, -10282552851116, -635225250666], [16692981912, 22427095397, 19369399341, -9952121622, -69385457]⟩, [0, 0, 0, -15267205]⟩
private theorem hp14_8 : posOKW 5 8 14 10000000000 w14 c14_8 = true := by decide +kernel
private def s14 : List TCert := [c14_0, c14_1, c14_2, c14_3, c14_4, c14_5, c14_6, c14_7, c14_8]
private theorem ha14 : AllPosW 5 8 14 10000000000 w14 s14 := by
  simp only [s14, AllPosW]
  exact ⟨hp14_0, hp14_1, hp14_2, hp14_3, hp14_4, hp14_5, hp14_6, hp14_7, hp14_8, trivial⟩
private theorem hn14 : cutsNo3 5 8 14 2 s14 = true := by decide +kernel

-- eps = 15 (e = 30), cagew_d5_g16_e30.json
private def w15 : List (ℤ × ℤ) := [(0, 34480654), (21909991456, 24977232562), (78323604362, 81641915191), (135921771254, 137191004523)]
private theorem hw15 : winOK 5 8 15 10000000000 w15 = true := by decide +kernel
private def c15_0 : TCert := ⟨⟨100000000000000000, [0, 0, 0, 1], [10161422568006156, 3570206715281156, 438430959802274, -68348880454895, -45072842750673, -10649571211715, -1302084176193, -44621505179], [2432303496, 2432303496, -591853983, -293072676, -124312205]⟩, []⟩
private theorem hp15_0 : posOKW 5 8 15 10000000000 w15 c15_0 = true := by decide +kernel
private def c15_1 : TCert := ⟨⟨100000000000000000, [0, 0, 0, -1], [-9393696133380086, -3378125809958684, -390363509358396, 80351152834702, 48066319559774, 11388357552167, 1478024026244, 79738361365], [-21783980111, -9151719360, -1040154596]⟩, [-8882704, -59350158, -12823525]⟩
private theorem hp15_1 : posOKW 5 8 15 10000000000 w15 c15_1 = true := by decide +kernel
private def c15_2 : TCert := ⟨⟨1000, [0, 0, 1, 0], [473, 49, -9, 0, 1, 0, 0, 0], [0, 0, 0]⟩, [0, 0, 0, 0]⟩
private theorem hp15_2 : posOKW 5 8 15 10000000000 w15 c15_2 = true := by decide +kernel
private def c15_3 : TCert := ⟨⟨1000000, [0, 0, -1, 0], [-275239, -31614, 13672, 1553, -501, -38, 17, 0], [-1, 0, 0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp15_3 : posOKW 5 8 15 10000000000 w15 c15_3 = true := by decide +kernel
private def c15_4 : TCert := ⟨⟨100000000000000000, [0, 1, 0, 0], [40479933291309981, -3189957148598314, -123455803586886, 366952480445533, -51235874948154, 10990157548159, 1381918049666, 60518807504], [-45184821997, -32092481993, 0, -3385915463]⟩, [-593158415, -246967643, -12393480]⟩
private theorem hp15_4 : posOKW 5 8 15 10000000000 w15 c15_4 = true := by decide +kernel
private def c15_5 : TCert := ⟨⟨100000000000000000, [0, -1, 0, 0], [-40231028737632532, 3252409981831477, 139425553909336, -362855980801840, 52250698093416, -10748414329567, -1324993885447, -49180270138], [0, 0, -16474207969, 0, -290563343]⟩, [-1819741255, 0, 0, -4019561]⟩
private theorem hp15_5 : posOKW 5 8 15 10000000000 w15 c15_5 = true := by decide +kernel
private def c15_6 : TCert := ⟨⟨1000000000000000, [1, 0, 0, 0], [222933084709456, -34266145240310, 10812294434441, -1360751723883, 480188665761, -36560681178, 17467578932, 438456064], [-1036367840, 47757749, -97205057, 0, -3833615]⟩, [-5228860, 0, -565120]⟩
private theorem hp15_6 : posOKW 5 8 15 10000000000 w15 c15_6 = true := by decide +kernel
private def c15_7 : TCert := ⟨⟨100000000000, [-1, 0, 0, 0], [-16476396475, 4880284411, -717259978, 226925136, -25356511, 9249877, -415030, 222370], [0, -15961, 0, -1096]⟩, [0, -260, 0, -32]⟩
private theorem hp15_7 : posOKW 5 8 15 10000000000 w15 c15_7 = true := by decide +kernel
private def c15_8 : TCert := ⟨⟨10000000000000000, [2, -1, 2, -2], [4030253085683544, -411376137474283, -123292117584718, -78947215888420, 34344433018909, 1192840672987, 160884574829, 10610171892], [-1568051999, 0, -5400773740, 0, -14862875]⟩, [-732374490, 0, -3164727, -6889101]⟩
private theorem hp15_8 : posOKW 5 8 15 10000000000 w15 c15_8 = true := by decide +kernel
private def c15_9 : TCert := ⟨⟨100000000000000000, [-1, 0, -1, 1], [-40779991942078007, 3554498989650756, 654351867665758, 205537509372771, -147547237141803, -11831878011006, -1584970594282, -101127855468], [-3532945412, -15866696882, 0, -3797726711]⟩, [-957996860, -140460962, 0, -10191543]⟩
private theorem hp15_9 : posOKW 5 8 15 10000000000 w15 c15_9 = true := by decide +kernel
private def s15 : List TCert := [c15_0, c15_1, c15_2, c15_3, c15_4, c15_5, c15_6, c15_7, c15_8, c15_9]
private theorem ha15 : AllPosW 5 8 15 10000000000 w15 s15 := by
  simp only [s15, AllPosW]
  exact ⟨hp15_0, hp15_1, hp15_2, hp15_3, hp15_4, hp15_5, hp15_6, hp15_7, hp15_8, hp15_9, trivial⟩
private theorem hn15 : cutsNo3 5 8 15 2 s15 = true := by decide +kernel

/-- `n(5, 16) ≥ 43722`. -/
public theorem lower_5_16 : Cage.LowerBound 5 16 43722 :=
  lower_of_prior_even 5 8 28 30 43718 43722 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) CageEven.lower_5_16
    fun eps h1 h2 m G _ sg h => by
    have key : eps = 14 ∨ eps = 15 := by omega
    rcases key with rfl | rfl
    · exact not_cutsW (r := 2) (by decide) hw14 rfl ha14 hn14 h
    · exact not_cutsW (r := 2) (by decide) hw15 rfl ha15 hn15 h

end LeapsInBounds.Proofs.CageEvenWalkCells
