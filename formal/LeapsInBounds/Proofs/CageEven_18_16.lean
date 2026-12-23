module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(18, 16) ≥ M + 104 = 871969784`

A graph of this kind with at most `M + 103` vertices, `M = 871969680`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 102 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 3 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 2), (994684, 996990), (3398752, 3401247), (5803685, 5804641)]
private theorem hw1 : winOK 18 8 42 100000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000000000, [0, 0, 0, 1], [72671920099873327, 7593201975096272, 273323745060939, -4336305523582, -1135182658432, -70175994178, -2188201252, -19848450], [250248, 250248, 1286]⟩
private theorem hp1_0 : posOK 18 8 42 100000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000000, [0, 0, 0, -1], [-642980564257508420, -71006220099115812, -2443484585751967, 60407327155580, 12354419618305, 760724704376, 25339231146, 390552275], [-13697597, -1844051, -53997]⟩
private theorem hp1_1 : posOK 18 8 42 100000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 18 8 42 [0, 2, 4, 8, 10, 12, 14, 16, 18, 24, 26, 28, 30, 38, 40, 42] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 6218), (9944939520, 9971803755), (33985458076, 34014535707), (58036064599, 58047192126)]
private theorem hw2 : winOK 18 8 49 1000000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000000000000, [0, 1, 0, 1], [500137603636391617, 53169273082502, 48202566425458, 47910406621216, -2992185337821, 63175746, 3703800, 205767], [-418955, -434801, 93032]⟩
private theorem hp2_0 : posOK 18 8 49 1000000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨100000000000000000000, [0, -1, 0, -1], [-49948558561263318153, -1481554372312038, -4594637310793699, -4777768555389689, 299999235686578, 39595811908, 2321506653, 128973939], [43400777, 43400769, -9302817]⟩
private theorem hp2_1 : posOK 18 8 49 1000000000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 18 8 49 [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49] c2_0 c2_1 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 6736), (9944391453, 9972352189), (33984864395, 34015128870), (58035837323, 58047419035)]
private theorem hw3 : winOK 18 8 51 1000000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨10000000000000000000, [0, 0, 0, 1], [726818288876958116, 75937847706216570, 2733580254771001, -43342891542600, -11350640504269, -701690185130, -21877922077, -198257223], [2502643, 2502643, 12848]⟩
private theorem hp3_0 : posOK 18 8 51 1000000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨10000000000, [0, 0, 0, -1], [-642941899, -71003946, -2443351, 60415, 12355, 761, 25, 0], [0, 0, 0]⟩
private theorem hp3_1 : posOK 18 8 51 1000000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨100000000, [0, 0, 1, 0], [31050894, 1330685, -49916, -1370, 214, 8, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 18 8 51 1000000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-239549313, -9132753, 744692, 28140, -1289, -27, 3, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 18 8 51 1000000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨1000000000000000000, [0, 1, 0, 0], [435841288379096616, -7047350304418662, -196139866617986, 53951493863422, -1756722529109, 76136872914, 2537698815, 39264988], [-1791741, -619475, 87627]⟩
private theorem hp3_4 : posOK 18 8 51 1000000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-426819696663745948, 7578031592530102, 227356501096724, -52115218670861, 1864737496550, -69784283993, -2165235231, -18572544], [683921, 683921, -91739]⟩
private theorem hp3_5 : posOK 18 8 51 1000000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [26072692602738336, -916157868732988, 69792095024239, -1968635754170, 170820623952, -2654936312, 346175818, 4846851], [-928196, 79748, -5805]⟩
private theorem hp3_6 : posOK 18 8 51 1000000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨10000000000000000000, [-1, 0, 0, 0], [-1917282040317950901, 132203270895887419, -4591710440339347, 337304589428043, -8820918418630, 751350121714, -6130876547, 1097909406], [242688, -2562888, 242688]⟩
private theorem hp3_7 : posOK 18 8 51 1000000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨10000000000000000000000, [1, 0, 1, -1], [4361102401493398551019, -71216792660011740025, -2906620674833012991, -417585590204417842, 42341634091753374, 763936978996817, 25527574170121, 401015676899], [-9215455568, 2489949660, -983747338]⟩
private theorem hp3_8 : posOK 18 8 51 1000000000 w3 c3_8 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8]
private theorem ha3 : AllPos 18 8 51 1000000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, trivial⟩
private theorem hn3_0 : cutsNo 18 8 51 2 [6, 32, 51] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(0, 7), (9945212, 9971531), (33985753, 34014241), (58036177, 58047080)]
private theorem hw4 : winOK 18 8 48 1000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7267856340, 759359271, 27334673, -433495, -113510, -7017, -219, -2], [0, 0, 0]⟩
private theorem hp4_0 : posOK 18 8 48 1000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6429548175827982, -710047054720061, -24433954883817, 604125684169, 123547279436, 7607428379, 253402942, 3906113], [-136938, -18440, -540]⟩
private theorem hp4_1 : posOK 18 8 48 1000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨100000000, [0, 0, 1, 0], [31049204, 1330585, -49921, -1370, 214, 8, 0, 0], [0, 0, 0]⟩
private theorem hp4_2 : posOK 18 8 48 1000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨1000000000000000000, [0, 0, -1, 0], [-239557926701891301, -9133259984170039, 744661704866665, 28138060610602, -1289037191657, -26783665899, 3448020373, 47705308], [-9707020, 363938, 34887]⟩
private theorem hp4_3 : posOK 18 8 48 1000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨1000000000000000000, [0, 1, 0, 0], [435823008385333483, -7048425586022636, -196203119405088, 53947773087667, -1756941381507, 76124000541, 2536944116, 39223060], [-1792648, -619413, 87626]⟩
private theorem hp4_4 : posOK 18 8 48 1000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨10000000000000000000, [0, -1, 0, 0], [-4268456109309658932, 75765072295764136, 2272668266868303, -521204938807167, 18644271796662, -698025321538, -21663051160, -186319824], [6839345, 6839344, -917366]⟩
private theorem hp4_5 : posOK 18 8 48 1000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [26070993148406693, -916257837465896, 69786214254863, -1968981671173, 170800275171, -2656132999, 346105652, 4842953], [-928191, 79753, -5806]⟩
private theorem hp4_6 : posOK 18 8 48 1000000 w4 c4_6 = true := by decide +kernel
private def c4_7 : ECert := ⟨10000000000000000000000, [-1, 0, 0, 0], [-1917361845914590635089, 132198576385423832131, -4591986568799805009, 337288346734876650, -8821873822226820, 751293927536280, -6134171437265, 1097726359577], [242658862, -2562574216, 242658880]⟩
private theorem hp4_7 : posOK 18 8 48 1000000 w4 c4_7 = true := by decide +kernel
private def c4_8 : ECert := ⟨100000000000, [-3, -1, -4, 4], [-191786788975, 2647174973, 206254799, 9373985, -1345152, -40707, -922, -15], [0, 0, 0]⟩
private theorem hp4_8 : posOK 18 8 48 1000000 w4 c4_8 = true := by decide +kernel
private def c4_9 : ECert := ⟨100000000000000000, [-5, -2, -6, 6], [-322480976918551693, 4782833463099363, 284388706738948, 12353341825072, -2014971715740, -63520849975, -1681428099, -26423184], [2864, 53690, 35716]⟩
private theorem hp4_9 : posOK 18 8 48 1000000 w4 c4_9 = true := by decide +kernel
private def c4_10 : ECert := ⟨1000000000000000000, [-8, 8, -5, -8], [-307805044890896156, -85354262731695705, -5372013464225489, 778822044111223, -24239723722010, 1298583594369, 30261620057, 485262799], [417422, -11003460, 1297525]⟩
private theorem hp4_10 : posOK 18 8 48 1000000 w4 c4_10 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10]
private theorem ha4 : AllPos 18 8 48 1000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, trivial⟩
private theorem hn4_0 : cutsNo 18 8 48 2 [20, 22, 34, 48] s4 = true := by decide +kernel
private def w5 : List (ℤ × ℤ) := [(0, 66), (99446653, 99720781), (339851611, 340148324), (580359508, 580473057)]
private theorem hw5 : winOK 18 8 50 10000000 w5 = true := by decide +kernel
private def c5_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7268075124, 759372139, 27335430, -433451, -113508, -7017, -219, -2], [0, 0, 0]⟩
private theorem hp5_0 : posOK 18 8 50 10000000 w5 c5_0 = true := by decide +kernel
private def c5_1 : ECert := ⟨100000000000000000, [0, 0, 0, -1], [-6429460577689649, -710041902022471, -24433651786362, 604143514453, 123548328328, 7607490066, 253406559, 3906314], [-136925, -18440, -540]⟩
private theorem hp5_1 : posOK 18 8 50 10000000 w5 c5_1 = true := by decide +kernel
private def c5_2 : ECert := ⟨100000000, [0, 0, 1, 0], [31050326, 1330651, -49918, -1370, 214, 8, 0, 0], [0, 0, 0]⟩
private theorem hp5_2 : posOK 18 8 50 10000000 w5 c5_2 = true := by decide +kernel
private def c5_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-239552136, -9132919, 744682, 28139, -1289, -27, 3, 0], [0, 0, 0]⟩
private theorem hp5_3 : posOK 18 8 50 10000000 w5 c5_3 = true := by decide +kernel
private def c5_4 : ECert := ⟨100000000000000000000, [0, 1, 0, 0], [43583513707819136468, -704771214577348809, -19616115130784942, 5395024179154681, -175679617472370, 7613254133613, 253744485209, 3925087957], [-179204112, -61945412, 8762696]⟩
private theorem hp5_4 : posOK 18 8 50 10000000 w5 c5_4 = true := by decide +kernel
private def c5_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-426828388594950779, 7577520289072450, 227326422755885, -52116988056647, 1864633411529, -69790404747, -2165594093, -18592480], [683926, 683926, -91738]⟩
private theorem hp5_5 : posOK 18 8 50 10000000 w5 c5_5 = true := by decide +kernel
private def c5_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [26072124544527179, -916191284052735, 69790129332845, -1968751378598, 170813822271, -2655336314, 346152364, 4845548], [-928194, 79750, -5806]⟩
private theorem hp5_6 : posOK 18 8 50 10000000 w5 c5_6 = true := by decide +kernel
private def c5_7 : ECert := ⟨100000000000000000, [-1, 0, 0, 0], [-19173078789533798, 1322017510726116, -45917998406193, 3372993310116, -88212277223, 7513319281, -61319432, 10978501], [2427, -25628, 2427]⟩
private theorem hp5_7 : posOK 18 8 50 10000000 w5 c5_7 = true := by decide +kernel
private def c5_8 : ECert := ⟨100000000000, [-3, -1, -4, 4], [-191784494334, 2647309950, 206262738, 9374452, -1345125, -40706, -922, -15], [0, 0, 0]⟩
private theorem hp5_8 : posOK 18 8 50 10000000 w5 c5_8 = true := by decide +kernel
private def c5_9 : ECert := ⟨1000000000000000000, [-5, -2, -6, 6], [-3224775774894209606, 47830334262300266, 2844004688701071, 123540336972325, -20149310217470, -635184563774, -16812877526, -264153866], [31556, 536870, 357167]⟩
private theorem hp5_9 : posOK 18 8 50 10000000 w5 c5_9 = true := by decide +kernel
private def c5_10 : ECert := ⟨10000000000000000000, [-3, 3, -2, -3], [-1453142812399403033, -331461324685493256, -19212238852535149, 2955871976310945, -92503394278999, 4836612762046, 117814778216, 1880682579], [-10529802, -40810110, 4909324]⟩
private theorem hp5_10 : posOK 18 8 50 10000000 w5 c5_10 = true := by decide +kernel
private def s5 : List ECert := [c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9, c5_10]
private theorem ha5 : AllPos 18 8 50 10000000 w5 s5 := by
  simp only [s5, AllPos]
  exact ⟨hp5_0, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, hp5_10, trivial⟩
private theorem hn5_0 : cutsNo 18 8 50 2 [36, 44, 46, 50] s5 = true := by decide +kernel

/-- `n(18, 16) ≥ 871969784`. -/
public theorem lower_18_16 : Cage.LowerBound 18 16 871969784 :=
  lower_of_no_evenExcess 18 8 102 871969784 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 52, e ∈ [0, 2, 4, 8, 10, 12, 14, 16, 18, 24, 26, 28, 30, 38, 40, 42] ++ ([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49] ++ ([6, 32, 51] ++ ([20, 22, 34, 48] ++ [36, 44, 46, 50]))) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw5 rfl ha5 hn5_0 he h

end LeapsInBounds.Proofs.CageEven
