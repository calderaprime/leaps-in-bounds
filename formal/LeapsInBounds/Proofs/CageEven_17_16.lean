module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(17, 16) ≥ M + 102 = 572662408`

A graph of this kind with at most `M + 101` vertices, `M = 572662306`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 100 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 5 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 8231), (9357593596, 9387578227), (31983768325, 32016223446), (54621204071, 54633624106)]
private theorem hw1 : winOK 17 8 47 1000000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000000, [0, 0, 0, 1], [731951142161052100, 80874595186033488, 3082805998881228, -52845809566310, -14520158301396, -951815418872, -31481421425, -302331522], [4320270, 4320271, 23547]⟩
private theorem hp1_0 : posOK 17 8 47 1000000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000000000000, [0, 0, 0, -1], [-647937738695566898579817, -75623762168520816002898, -2754629044404841667492, 73356844089968702481, 15802079845342528461, 1031917179949438766, 36469446378104471, 595744957967975], [-22424035545404, -3187911130937, -99004657578]⟩
private theorem hp1_1 : posOK 17 8 47 1000000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 17 8 47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 43, 44, 45, 46, 47] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 93134), (93566370221, 93885355674), (319827319809, 320172587059), (546208073045, 546340201059)]
private theorem hw2 : winOK 17 8 50 10000000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000000, [0, 0, 0, 1], [7319917817533, 808771347841, 30829647092, -528358909, -145195384, -9517767, -314790, -3022], [43, 43, 0]⟩
private theorem hp2_0 : posOK 17 8 50 10000000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6479215696034128, -756227515461335, -27545658782493, 733607923392, 158023266256, 10319325998, 364704065, 5958014], [-224202, -31879, -990]⟩
private theorem hp2_1 : posOK 17 8 50 10000000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3113706, 141086, -5641, -162, 27, 1, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 17 8 50 10000000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-240292683, -9666206, 841699, 33600, -1648, -36, 5, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 17 8 50 10000000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43539039662943411, -749722139881726, -21774654725529, 6458713662635, -223255271954, 10331276878, 365448188, 6001786], [-295856, -105994, 16068]⟩
private theorem hp2_4 : posOK 17 8 50 10000000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42621285550877753, 807081681799987, 25359641320678, -6234651515925, 237258954982, -9456250186, -310959547, -2796567], [117022, 117022, -16821]⟩
private theorem hp2_5 : posOK 17 8 50 10000000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨10000000000000000, [1, 0, 0, 0], [2600252245676906, -96999803669371, 7859441604866, -235293398729, 21725130470, -358187436, 49744872, 734821], [-150010, 13696, -1064]⟩
private theorem hp2_6 : posOK 17 8 50 10000000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-191039945440524133, 14011560412154460, -516470405321605, 40371431922333, -1119897171076, 101592165697, -878705169, 167446189], [44635, -441625, 44635]⟩
private theorem hp2_7 : posOK 17 8 50 10000000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨1000000000000000000, [-1, 0, -1, 1], [-428764592920830911, 8018622570105697, 357622337563115, 51443451160998, -5297489801686, -97104573301, -3267890185, -37277193], [174839, -336452, 174839]⟩
private theorem hp2_8 : posOK 17 8 50 10000000000 w2 c2_8 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8]
private theorem ha2 : AllPos 17 8 50 10000000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, trivial⟩
private theorem hn2_0 : cutsNo 17 8 50 2 [11, 25, 48, 50] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 7), (9360462, 9384708), (31986876, 32013119), (54622393, 54632437)]
private theorem hw3 : winOK 17 8 38 1000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨10000000000000, [0, 0, 0, 1], [731828772627, 80866948329, 3082328101, -52875676, -14522025, -951932, -31489, -303], [4, 4, 0]⟩
private theorem hp3_0 : posOK 17 8 38 1000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6479859396812488, -756267749225669, -27548173443220, 733450748544, 158013442217, 10318712127, 364665843, 5955766], [-224356, -31880, -990]⟩
private theorem hp3_1 : posOK 17 8 38 1000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3112870, 141034, -5644, -163, 27, 1, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 17 8 38 1000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-240335530, -9668884, 841532, 33589, -1649, -36, 5, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 17 8 38 1000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨10000000000000000000, [0, 1, 0, 0], [4352995340542532083, -75029003292762083, -2181014811555158, 645649532767270, -22339390489864, 1032261325592, 36490871651, 597005299], [-29656960, -10594035, 1606644]⟩
private theorem hp3_4 : posOK 17 8 38 1000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨10000000000000000000, [0, -1, 0, 0], [-4263409949644121358, 80628083037323746, 2530958371207905, -623778030964614, 23706339749448, -946846778899, -31172031213, -284131912], [11703325, 11703324, -1681976]⟩
private theorem hp3_5 : posOK 17 8 38 1000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨1000000000000000000, [1, 0, 0, 0], [259941639418065380, -9705204533505808, 785617641175713, -23549747001112, 2171237547554, -35898436604, 4969524316, 73190195], [-15000687, 1370066, -106456]⟩
private theorem hp3_6 : posOK 17 8 38 1000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨1000000000000000, [-1, 0, 0, 0], [-191079505862238, 14009087902548, -516624933685, 40361774285, -1120500736, 101554447, -881054, 167308], [45, -441, 45]⟩
private theorem hp3_7 : posOK 17 8 38 1000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨1000000000000000000, [-3, -1, -4, 4], [-1916168595675103545, 28262664353998426, 2333613891458832, 111371979725797, -17177721967163, -552096110609, -13280087801, -225558072], [-5897504, 747774, 454564]⟩
private theorem hp3_8 : posOK 17 8 38 1000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨1000000000000000000, [-6, 6, -5, 6], [265159318256684641, 11864105226506373, -60601504478587, 658949171067864, -43759518160294, 59230531527, -3516599435, 12275625], [1961787, -9196315, 1961787]⟩
private theorem hp3_9 : posOK 17 8 38 1000000 w3 c3_9 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9]
private theorem ha3 : AllPos 17 8 38 1000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, trivial⟩
private theorem hn3_0 : cutsNo 17 8 38 2 [24, 36, 38] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(0, 598), (935982568, 938534454), (3198618632, 3201380772), (5462212976, 5463270003)]
private theorem hw4 : winOK 17 8 40 100000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨10000000000000, [0, 0, 0, 1], [731855973093, 80868648117, 3082434329, -52869037, -14521610, -951906, -31487, -303], [4, 4, 0]⟩
private theorem hp4_0 : posOK 17 8 40 100000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6479751170496625, -756260984623816, -27547750661137, 733477173766, 158015093895, 10318815336, 364672269, 5956144], [-224330, -31880, -990]⟩
private theorem hp4_1 : posOK 17 8 40 100000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3113010, 141042, -5643, -163, 27, 1, 0, 0], [0, 0, 0]⟩
private theorem hp4_2 : posOK 17 8 40 100000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-240328457, -9668442, 841559, 33591, -1648, -36, 5, 0], [0, 0, 0]⟩
private theorem hp4_3 : posOK 17 8 40 100000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨10000000000000000, [0, 1, 0, 0], [4353147623582870, -75019485586884, -2180419955749, 645686711734, -22337067023, 1032406524, 36499913, 597537], [-29645, -10595, 1607]⟩
private theorem hp4_4 : posOK 17 8 40 100000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42631959977524393, 806414547865019, 25317941669008, -6237257905736, 237096049055, -9466427853, -311593288, -2833847], [117031, 117031, -16820]⟩
private theorem hp4_5 : posOK 17 8 40 100000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [25995549433735600, -970433857503043, 78567176396710, -2354636435146, 217144897207, -3588522695, 497034696, 7323858], [-1500073, 137000, -10645]⟩
private theorem hp4_6 : posOK 17 8 40 100000000 w4 c4_6 = true := by decide +kernel
private def c4_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-191072833730690204, 14009504913293538, -516598871477477, 40363403149176, -1120398938452, 101560808232, -880657787, 167331328], [44614, -441413, 44614]⟩
private theorem hp4_7 : posOK 17 8 40 100000000 w4 c4_7 = true := by decide +kernel
private def c4_8 : ECert := ⟨10000000000000000000, [-3, -1, -4, 4], [-19161401916454081087, 282644395383366472, 23337248382208017, 1113789136218185, -171772886573754, -5520690306326, -132784014474, -2254588714], [-58931677, 7477280, 4545673]⟩
private theorem hp4_8 : posOK 17 8 40 100000000 w4 c4_8 = true := by decide +kernel
private def c4_9 : ECert := ⟨1000000000000000000000, [-8, 8, -5, -8], [-313617241375507810395, -91003278238881608829, -6011939544585074616, 932414520050479356, -30788432407047252, 1760826340382893, 43571032629125, 741179704997], [-292761118, -18849076026, 2379073731]⟩
private theorem hp4_9 : posOK 17 8 40 100000000 w4 c4_9 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9]
private theorem ha4 : AllPos 17 8 40 100000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, trivial⟩
private theorem hn4_0 : cutsNo 17 8 40 2 [26, 40] s4 = true := by decide +kernel
private def w5 : List (ℤ × ℤ) := [(0, 10), (9356954, 9388218), (31983076, 32016915), (54620938, 54633890)]
private theorem hw5 : winOK 17 8 49 1000000 w5 = true := by decide +kernel
private def c5_0 : ECert := ⟨1000000000000000, [0, 0, 0, 1], [73197822740343, 8087628776410, 308291177597, -5283919890, -1451974514, -95178960, -3147981, -30224], [432, 432, 2]⟩
private theorem hp5_0 : posOK 17 8 49 1000000 w5 c5_0 = true := by decide +kernel
private def c5_1 : ECert := ⟨1000000000, [0, 0, 0, -1], [-64792699, -7562309, -275459, 7336, 1580, 103, 4, 0], [0, 0, 0]⟩
private theorem hp5_1 : posOK 17 8 49 1000000 w5 c5_1 = true := by decide +kernel
private def c5_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3113638, 141082, -5641, -162, 27, 1, 0, 0], [0, 0, 0]⟩
private theorem hp5_2 : posOK 17 8 49 1000000 w5 c5_2 = true := by decide +kernel
private def c5_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-240296285, -9666431, 841685, 33599, -1648, -36, 5, 0], [0, 0, 0]⟩
private theorem hp5_3 : posOK 17 8 49 1000000 w5 c5_3 = true := by decide +kernel
private def c5_4 : ECert := ⟨10000000000000000, [0, 1, 0, 0], [4353827634521760, -74976984733593, -2177763643009, 645852730184, -22326691840, 1033054907, 36540287, 599912], [-29592, -10599, 1607]⟩
private theorem hp5_4 : posOK 17 8 49 1000000 w5 c5_4 = true := by decide +kernel
private def c5_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42622329128409146, 807016460172088, 25355564648016, -6234906337554, 237243028020, -9457245179, -311021504, -2800212], [117023, 117023, -16821]⟩
private theorem hp5_5 : posOK 17 8 49 1000000 w5 c5_5 = true := by decide +kernel
private def c5_6 : ECert := ⟨10000000000000000, [1, 0, 0, 0], [2600184385436378, -97004045283469, 7859176519123, -235309967176, 21724094900, -358252135, 49740842, 734584], [-150010, 13697, -1064]⟩
private theorem hp5_6 : posOK 17 8 49 1000000 w5 c5_6 = true := by decide +kernel
private def c5_7 : ECert := ⟨10000000000000000000, [-1, 0, 0, 0], [-1910431675736261157, 140113590255453283, -5164829925901604, 403706453066107, -11199463316688, 1015890932535, -8788964751, 1674349360], [446332, -4416055, 446332]⟩
private theorem hp5_7 : posOK 17 8 49 1000000 w5 c5_7 = true := by decide +kernel
private def c5_8 : ECert := ⟨10000000000, [-2, -3, -3, 3], [-23509576751, 356901803, 24397155, -674813, -73049, -6547, -169, -3], [0, 0, 0]⟩
private theorem hp5_8 : posOK 17 8 49 1000000 w5 c5_8 = true := by decide +kernel
private def c5_9 : ECert := ⟨100000000000000000, [-1, 1, -1, 1], [38488369890076, 13134354316606, 11549733322864, 11450694297784, -762526898665, 25787293, 1605663, 94451], [-141761, -148121, 34118]⟩
private theorem hp5_9 : posOK 17 8 49 1000000 w5 c5_9 = true := by decide +kernel
private def c5_10 : ECert := ⟨100000000000000000, [-3, -4, -4, 4], [-322127173377254726, 5082108232228283, 299102567402130, -8212867490480, -1046376714908, -86101607595, -2418012074, -40188154], [301596, 391989, -2724]⟩
private theorem hp5_10 : posOK 17 8 49 1000000 w5 c5_10 = true := by decide +kernel
private def c5_11 : ECert := ⟨1000000000000000000, [5, 1, 6, -6], [2801716276634513065, -42548752437847811, -2939410723367015, -207418372562901, 28200227526051, 773019382046, 21479377731, 397965915], [264235, 264234, -826941]⟩
private theorem hp5_11 : posOK 17 8 49 1000000 w5 c5_11 = true := by decide +kernel
private def s5 : List ECert := [c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9, c5_10, c5_11]
private theorem ha5 : AllPos 17 8 49 1000000 w5 s5 := by
  simp only [s5, AllPos]
  exact ⟨hp5_0, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10, hp5_11, trivial⟩
private theorem hn5_0 : cutsNo 17 8 49 2 [27, 37, 39, 41, 49] s5 = true := by decide +kernel
private def w6 : List (ℤ × ℤ) := [(0, 67), (93591878, 93859829), (319854953, 320144981), (546218651, 546329642)]
private theorem hw6 : winOK 17 8 42 10000000 w6 = true := by decide +kernel
private def c6_0 : ECert := ⟨100000000000000000, [0, 0, 0, 1], [7318825176854500, 808703068580550, 30825379911588, -528625585483, -145212050920, -9518808298, -314854952, -3025712], [43201, 43201, 236]⟩
private theorem hp6_0 : posOK 17 8 42 10000000 w6 c6_0 = true := by decide +kernel
private def c6_1 : ECert := ⟨1000000000, [0, 0, 0, -1], [-64796452, -7562544, -275473, 7335, 1580, 103, 4, 0], [0, 0, 0]⟩
private theorem hp6_1 : posOK 17 8 42 10000000 w6 c6_1 = true := by decide +kernel
private def c6_2 : ECert := ⟨10000000, [0, 0, 1, 0], [3113149, 141051, -5643, -163, 27, 1, 0, 0], [0, 0, 0]⟩
private theorem hp6_2 : posOK 17 8 42 10000000 w6 c6_2 = true := by decide +kernel
private def c6_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-240321243, -9667991, 841588, 33593, -1648, -36, 5, 0], [0, 0, 0]⟩
private theorem hp6_3 : posOK 17 8 42 10000000 w6 c6_3 = true := by decide +kernel
private def c6_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43532990348902381, -750100226033340, -21798285136425, 6457236770402, -223347569088, 10325508902, 365089024, 5980659], [-296329, -105958, 16067]⟩
private theorem hp6_4 : posOK 17 8 42 10000000 w6 c6_4 = true := by decide +kernel
private def c6_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42629827106303612, 806547846764793, 25326273670981, -6236737125250, 237128599155, -9464394255, -311466661, -2826398], [117029, 117029, -16820]⟩
private theorem hp6_5 : posOK 17 8 42 10000000 w6 c6_5 = true := by decide +kernel
private def c6_6 : ECert := ⟨10000000000000000, [1, 0, 0, 0], [2599695447243333, -97034604306318, 7857266510394, -235429340023, 21716633780, -358718308, 49711812, 732876], [-150008, 13699, -1064]⟩
private theorem hp6_6 : posOK 17 8 42 10000000 w6 c6_6 = true := by decide +kernel
private def c6_7 : ECert := ⟨1000000000000000000000, [-1, 0, 0, 0], [-191066247986590967557, 14009916511397511027, -516573146986608707, 40365010859808046, -1120298462736665, 101567087352605, -880266790054, 167354328569], [44618237, -441455242, 44618241]⟩
private theorem hp6_7 : posOK 17 8 42 10000000 w6 c6_7 = true := by decide +kernel
private def c6_8 : ECert := ⟨10000000000000000000, [1, 4, -4, 4], [12981845433239928677, -481920998061018071, 43781117097655443, 3395311774746807, -196916280967883, -1813813416980, 247299796693, 3590309610], [-806991154, 9407346, 8310227]⟩
private theorem hp6_8 : posOK 17 8 42 10000000 w6 c6_8 = true := by decide +kernel
private def c6_9 : ECert := ⟨100000000000000000, [2, 3, 3, -3], [235855592195403115, -3521528771557096, -241003472602552, 6933637369037, 742079125760, 66197096361, 1734319697, 30961274], [4115, -319405, 4115]⟩
private theorem hp6_9 : posOK 17 8 42 10000000 w6 c6_9 = true := by decide +kernel
private def s6 : List ECert := [c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8, c6_9]
private theorem ha6 : AllPos 17 8 42 10000000 w6 s6 := by
  simp only [s6, AllPos]
  exact ⟨hp6_0, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9, trivial⟩
private theorem hn6_0 : cutsNo 17 8 42 2 [42] s6 = true := by decide +kernel

/-- `n(17, 16) ≥ 572662408`. -/
public theorem lower_17_16 : Cage.LowerBound 17 16 572662408 :=
  lower_of_no_evenExcess 17 8 100 572662408 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 51, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 43, 44, 45, 46, 47] ++ ([11, 25, 48, 50] ++ ([24, 36, 38] ++ ([26, 40] ++ ([27, 37, 39, 41, 49] ++ [42])))) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw5 rfl ha5 hn5_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw6 rfl ha6 hn6_0 he h

end LeapsInBounds.Proofs.CageEven
