module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEven_8_14
public import LeapsInBounds.Proofs.CageEvenWalk
import Mathlib.Tactic

/-!
# `n(8, 14) ≥ M + 32 = 274546`

`CageEven.lower_8_14` gives `n(8, 14) ≥ M + 20 = 274534`, `M = 274514`. A graph of this kind with at most
`M + 31` vertices is bipartite (`lower_of_no_evenExcess`); the even excesses 20 to 30 (`eps = 10 … 15`)
are excluded by window certificates with walk rows (`CageEvenWalk`, Theorem CEW):
3 pair(s) of certificates and 3 list(s) of cuts. Chained by `lower_of_prior_even`.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEvenWalkCells

open LeapsInBounds.Proofs.CageEven LeapsInBounds.Proofs.CageEvenThree
  LeapsInBounds.Proofs.CageEvenWalk

-- eps = 10 (e = 20), cagew_d8_g14_e20.json
private def w10 : List (ℤ × ℤ) := [(13374710, 14361413), (107956454, 109734388), (226890901, 227682134)]
private theorem hw10 : winOK 8 7 10 10000000 w10 = true := by decide +kernel
private def c10_0 : TCert := ⟨⟨1000000000000000, [0, 0, 1], [134843725364014, 26169769977645, 1347525365475, -230757980988, -52559974894, -4034304358, 9346555], [0, 0, -40321, -155458]⟩, [0, 0, -1840]⟩
private theorem hp10_0 : posOKW 8 7 10 10000000 w10 c10_0 = true := by decide +kernel
private def c10_1 : TCert := ⟨⟨1000, [0, 0, -1], [19, -22, -1, 0, 0, 0, 0], [0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp10_1 : posOKW 8 7 10 10000000 w10 c10_1 = true := by decide +kernel
private def c10_2 : TCert := ⟨⟨10000, [0, 1, 0], [4545, 273, -36, 4, 1, 0, 0], [0, 0, 0]⟩, []⟩
private theorem hp10_2 : posOKW 8 7 10 10000000 w10 c10_2 = true := by decide +kernel
private def c10_3 : TCert := ⟨⟨1000, [0, -1, 0], [-227, -13, 6, 0, 0, 0, 0], [0, 0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp10_3 : posOKW 8 7 10 10000000 w10 c10_3 = true := by decide +kernel
private def c10_4 : TCert := ⟨⟨1000000000000, [1, 0, 0], [536633528170, -35458725234, 4849258089, 169378173, 4205153, 9374056, 246130], [-132001, 1129, -1235, -256]⟩, [0, 0, -33]⟩
private theorem hp10_4 : posOKW 8 7 10 10000000 w10 c10_4 = true := by decide +kernel
private def c10_5 : TCert := ⟨⟨1000000000, [-1, 0, 0], [-400802754, 54863012, -2077271, 226487, 52202, -1457, 743], [1, -4, 1]⟩, [0, 0, 0, 0]⟩
private theorem hp10_5 : posOKW 8 7 10 10000000 w10 c10_5 = true := by decide +kernel
private def c10_6 : TCert := ⟨⟨100000000000000, [-5, -8, 8], [-464999778422712, 25270960437410, 2759005674088, -440052292551, -100168035879, -6075726923, -215299969], [4963819, 4963819, -412642, -166900]⟩, [0, 0, 0, -1943]⟩
private theorem hp10_6 : posOKW 8 7 10 10000000 w10 c10_6 = true := by decide +kernel
private def c10_7 : TCert := ⟨⟨1000000000000000, [0, 1, -1], [309697554518152, -305686357877, -5176640269503, 630290351976, 149094701014, 5457571074, 580420591], [1466644, -19886894, 1466644]⟩, [0, 0, -16065]⟩
private theorem hp10_7 : posOKW 8 7 10 10000000 w10 c10_7 = true := by decide +kernel
private def s10 : List TCert := [c10_0, c10_1, c10_2, c10_3, c10_4, c10_5, c10_6, c10_7]
private theorem ha10 : AllPosW 8 7 10 10000000 w10 s10 := by
  simp only [s10, AllPosW]
  exact ⟨hp10_0, hp10_1, hp10_2, hp10_3, hp10_4, hp10_5, hp10_6, hp10_7, trivial⟩
private theorem hn10 : cutsNo3 8 7 10 1 s10 = true := by decide +kernel

-- eps = 11 (e = 22), cagew_d8_g14_e22.json
private def w11 : List (ℤ × ℤ) := [(1332613, 1441155), (10786718, 10982297), (22685089, 22772128)]
private theorem hw11 : winOK 8 7 11 1000000 w11 = true := by decide +kernel
private def c11_0 : TCert := ⟨⟨1000000000000000, [0, 0, 1], [134844465479564, 26169898749050, 1347539596344, -230755254545, -52559843519, -4034251457, 9351751], [0, 0, -40268, -155463]⟩, [0, 0, -1838]⟩
private theorem hp11_0 : posOKW 8 7 11 1000000 w11 c11_0 = true := by decide +kernel
private def c11_1 : TCert := ⟨⟨1000, [0, 0, -1], [19, -22, -1, 0, 0, 0, 0], [0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp11_1 : posOKW 8 7 11 1000000 w11 c11_1 = true := by decide +kernel
private def c11_2 : TCert := ⟨⟨10000, [0, 1, 0], [4545, 273, -36, 4, 1, 0, 0], [0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp11_2 : posOKW 8 7 11 1000000 w11 c11_2 = true := by decide +kernel
private def c11_3 : TCert := ⟨⟨1000, [0, -1, 0], [-227, -13, 6, 0, 0, 0, 0], [0, 0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp11_3 : posOKW 8 7 11 1000000 w11 c11_3 = true := by decide +kernel
private def c11_4 : TCert := ⟨⟨10000000000000, [1, 0, 0], [5366433884244, -354572944862, 48494792562, 1694083631, 42093759, 93746862, 2462007], [-1320107, 11297, -12345, -2558]⟩, [0, 0, -328]⟩
private theorem hp11_4 : posOKW 8 7 11 1000000 w11 c11_4 = true := by decide +kernel
private def c11_5 : TCert := ⟨⟨1000000000, [-1, 0, 0], [-400804178, 54862855, -2077318, 226485, 52202, -1457, 743], [1, -4, 1]⟩, [0, 0, 0, 0]⟩
private theorem hp11_5 : posOKW 8 7 11 1000000 w11 c11_5 = true := by decide +kernel
private def c11_6 : TCert := ⟨⟨100000000000, [1, 2, -2], [102749047541, -5443385675, -812697761, 105532591, 24902024, 1279629, 47051], [-646, -3743, 0]⟩, [0, -25, -2]⟩
private theorem hp11_6 : posOKW 8 7 11 1000000 w11 c11_6 = true := by decide +kernel
private def s11 : List TCert := [c11_0, c11_1, c11_2, c11_3, c11_4, c11_5, c11_6]
private theorem ha11 : AllPosW 8 7 11 1000000 w11 s11 := by
  simp only [s11, AllPosW]
  exact ⟨hp11_0, hp11_1, hp11_2, hp11_3, hp11_4, hp11_5, hp11_6, trivial⟩
private theorem hn11 : cutsNo3 8 7 11 1 s11 = true := by decide +kernel

-- eps = 12 (e = 24), cagew_d8_g14_e24.json
private def w12 : List (ℤ × ℤ) := [(132776445, 144617382), (1077779001, 1099114906), (2268108647, 2277603618)]
private theorem hw12 : winOK 8 7 12 100000000 w12 = true := by decide +kernel
private def c12_0 : TCert := ⟨⟨10000000000000000, [0, 0, 1], [1348454151814536, 261700595103723, 13475578134138, -2307518528646, -525596314112, -40341853833, 93584570], [0, 0, -403153, -1554659]⟩, [0, 0, -18383]⟩
private theorem hp12_0 : posOKW 8 7 12 100000000 w12 c12_0 = true := by decide +kernel
private def c12_1 : TCert := ⟨⟨10000000000000000, [0, 0, -1], [-1086364125154727, -224256288978695, -8126654200888, 3071436305453, 634440965259, 55620006844, 1815841639], [-300849691, -55998793, 0]⟩, [0, -1126506, -154758]⟩
private theorem hp12_1 : posOKW 8 7 12 100000000 w12 c12_1 = true := by decide +kernel
private theorem hn12 : pairNo3 8 7 12 c12_0 c12_1 = true := by decide +kernel

-- eps = 13 (e = 26), cagew_d8_g14_e26.json
private def w13 : List (ℤ × ℤ) := [(1322920, 1451203), (10768855, 11000002), (22677077, 22779943)]
private theorem hw13 : winOK 8 7 13 1000000 w13 = true := by decide +kernel
private def c13_0 : TCert := ⟨⟨100000000000000, [0, 0, 1], [13484639729733, 2617022699760, 134757641312, -23074828987, -5255941194, -403411645, 936538], [0, 0, -4037, -15547]⟩, [0, 0, -184]⟩
private theorem hp13_0 : posOKW 8 7 13 1000000 w13 c13_0 = true := by decide +kernel
private def c13_1 : TCert := ⟨⟨100000000000000, [0, 0, -1], [-10859940919284, -2242032958312, -81190725592, 30725209882, 6345963851, 556417113, 18185339], [-3002085, -559351, 0]⟩, [0, -11256, -1546]⟩
private theorem hp13_1 : posOKW 8 7 13 1000000 w13 c13_1 = true := by decide +kernel
private theorem hn13 : pairNo3 8 7 13 c13_0 c13_1 = true := by decide +kernel

-- eps = 14 (e = 28), cagew_d8_g14_e28.json
private def w14 : List (ℤ × ℤ) := [(131808605, 145623754), (1075991932, 1100884819), (2267306574, 2278384315)]
private theorem hw14 : winOK 8 7 14 100000000 w14 = true := by decide +kernel
private def c14_0 : TCert := ⟨⟨1000000000000000, [0, 0, 1], [134847823326627, 26170407637726, 1347610862212, -230745032897, -52558860230, -4034044978, 9375966], [0, 0, -40428, -155473]⟩, [0, 0, -1839]⟩
private theorem hp14_0 : posOKW 8 7 14 100000000 w14 c14_0 = true := by decide +kernel
private def c14_1 : TCert := ⟨⟨100000000000000000, [0, 0, -1], [-10856261776499618, -2241507475519801, -81115212867647, 30736016852333, 6347512973704, 556632968907, 18212105020], [-3111203883, -563631270, 0]⟩, [0, -1598773, -1134975]⟩
private theorem hp14_1 : posOKW 8 7 14 100000000 w14 c14_1 = true := by decide +kernel
private theorem hn14 : pairNo3 8 7 14 c14_0 c14_1 = true := by decide +kernel

-- eps = 15 (e = 30), cagew_d8_g14_e30.json
private def w15 : List (ℤ × ℤ) := [(131325737, 146128115), (1075097816, 1101769364), (2266904898, 2278774070)]
private theorem hw15 : winOK 8 7 15 100000000 w15 = true := by decide +kernel
private def c15_0 : TCert := ⟨⟨10000000000000000, [0, 0, 1], [1348489691765141, 261705988900490, 13476327164143, -2307409825980, -525585745740, -40339663128, 93840796], [0, 0, -404703, -1554769]⟩, [0, 0, -18397]⟩
private theorem hp15_0 : posOKW 8 7 15 100000000 w15 c15_0 = true := by decide +kernel
private def c15_1 : TCert := ⟨⟨1000000000000000, [0, 0, -1], [-108523576573985, -22409460357392, -810350628077, 307474850930, 63491534472, 5568621013, 182405075], [-29890832, -5580644, 0]⟩, [0, -112358, -15437]⟩
private theorem hp15_1 : posOKW 8 7 15 100000000 w15 c15_1 = true := by decide +kernel
private def c15_2 : TCert := ⟨⟨10000, [0, 1, 0], [4545, 273, -36, 4, 1, 0, 0], [0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp15_2 : posOKW 8 7 15 100000000 w15 c15_2 = true := by decide +kernel
private def c15_3 : TCert := ⟨⟨1000, [0, -1, 0], [-227, -13, 6, 0, 0, 0, 0], [0, 0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp15_3 : posOKW 8 7 15 100000000 w15 c15_3 = true := by decide +kernel
private def c15_4 : TCert := ⟨⟨10000000000000, [1, 0, 0], [5365370700146, -354723836845, 48474045867, 1691062313, 41660058, 93687078, 2454206], [-1331883, 0, -13747, -2761]⟩, [0, -202, -328]⟩
private theorem hp15_4 : posOKW 8 7 15 100000000 w15 c15_4 = true := by decide +kernel
private def c15_5 : TCert := ⟨⟨10000000000, [-1, 0, 0], [-4008070886, 548624407, -20774255, 2264812, 521997, -14569, 7434], [9, -38, 9]⟩, [0, 0, 0, 0]⟩
private theorem hp15_5 : posOKW 8 7 15 100000000 w15 c15_5 = true := by decide +kernel
private def c15_6 : TCert := ⟨⟨10000000, [-1, -2, 2], [-10285430, 542836, 81058, -10584, -2495, -129, -5], [0, 0, 0, 0]⟩, [0, 0, 0, 0]⟩
private theorem hp15_6 : posOKW 8 7 15 100000000 w15 c15_6 = true := by decide +kernel
private def c15_7 : TCert := ⟨⟨1000000000000, [-5, -8, 8], [-4649597551701, 252766243076, 27598411682, -4399394431, -1001523677, -60734237, -2150077], [52495, 52495, -4306, -1607]⟩, [0, 0, 0, -23]⟩
private theorem hp15_7 : posOKW 8 7 15 100000000 w15 c15_7 = true := by decide +kernel
private def s15 : List TCert := [c15_0, c15_1, c15_2, c15_3, c15_4, c15_5, c15_6, c15_7]
private theorem ha15 : AllPosW 8 7 15 100000000 w15 s15 := by
  simp only [s15, AllPosW]
  exact ⟨hp15_0, hp15_1, hp15_2, hp15_3, hp15_4, hp15_5, hp15_6, hp15_7, trivial⟩
private theorem hn15 : cutsNo3 8 7 15 1 s15 = true := by decide +kernel

/-- `n(8, 14) ≥ 274546`. -/
public theorem lower_8_14 : Cage.LowerBound 8 14 274546 :=
  lower_of_prior_even 8 7 20 30 274534 274546 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) CageEven.lower_8_14
    fun eps h1 h2 m G _ sg h => by
    have key : eps = 10 ∨ eps = 11 ∨ eps = 12 ∨ eps = 13 ∨ eps = 14 ∨ eps = 15 := by omega
    rcases key with rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_cutsW (r := 1) (by decide) hw10 rfl ha10 hn10 h
    · exact not_cutsW (r := 1) (by decide) hw11 rfl ha11 hn11 h
    · exact not_pairW (by decide) hw12 hp12_0 hp12_1 hn12 h
    · exact not_pairW (by decide) hw13 hp13_0 hp13_1 hn13 h
    · exact not_pairW (by decide) hw14 hp14_0 hp14_1 hn14 h
    · exact not_cutsW (r := 1) (by decide) hw15 rfl ha15 hn15 h

end LeapsInBounds.Proofs.CageEvenWalkCells
