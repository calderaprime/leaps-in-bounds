module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(20, 16) ≥ M + 122 = 1887062682`

A graph of this kind with at most `M + 121` vertices, `M = 1887062560`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 120 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 6 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 2), (1111851, 1114138), (3798763, 3801237), (6486531, 6487480)]
private theorem hw1 : winOK 20 8 55 100000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000000000, [0, 0, 0, 1], [718220048498723297, 67672972192236034, 2191960968366624, -30192675607612, -7228506050106, -401177472027, -11221535023, -91384443], [919161, 919161, 4228]⟩
private theorem hp1_0 : posOK 20 8 55 100000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000000, [0, 0, 0, -1], [-634597733541569548, -63271799093516304, -1960320307376619, 42384283348617, 7870164990083, 434944330690, 12994073945, 180011410], [-5545355, -675609, -17755]⟩
private theorem hp1_1 : posOK 20 8 55 100000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 20 8 55 [0, 1, 2, 3, 5, 6, 7, 8, 10, 12, 13, 14, 16, 21, 22, 24, 25, 26, 28, 29, 30, 37, 38, 39, 40, 42, 53, 54, 55] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 6), (11117488, 11142400), (37986515, 38013480), (64864896, 64875216)]
private theorem hw2 : winOK 20 8 60 1000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7182573300, 676749342, 21920642, -301872, -72282, -4012, -112, -1], [0, 0, 0]⟩
private theorem hp2_0 : posOK 20 8 60 1000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000000000000000000, [0, 0, 0, -1], [-63458341641624441, -6327104553657136, -196028064540582, 4238637089390, 787027486478, 43495011279, 1299437744, 18002658], [-554447, -67560, -1776]⟩
private theorem hp2_1 : posOK 20 8 60 1000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30909181, 1195074, -39879, -999, 136, 4, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 20 8 60 1000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2382616017, -82228321, 5949979, 203131, -8214, -154, 18, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 20 8 60 1000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨1000000000000000000, [0, 1, 0, 0], [436642325991621487, -6289093511925112, -161314736367771, 38778401214260, -1130805213760, 43521719460, 1300839658, 18072754], [-713737, -230973, 28812]⟩
private theorem hp2_4 : posOK 20 8 60 1000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨10000000000000000000, [0, -1, 0, 0], [-4277689798110406254, 67561114407639182, 1858946658888975, -374847197156215, 11988932181496, -399386400903, -11127517601, -86683532], [2549165, 2549167, -301640]⟩
private theorem hp2_5 : posOK 20 8 60 1000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨1000000000000000000, [1, 0, 0, 0], [261965521181297569, -8243590937922519, 561192588724121, -14178923521688, 1098942940322, -15298983810, 1780660781, 22608514], [-3844607, 295382, -19094]⟩
private theorem hp2_6 : posOK 20 8 60 1000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-192878041160457606, 11879774118828673, -369814526197377, 24251448712018, -568813856058, 43196658853, -316215744, 50613732], [7941, -94446, 7941]⟩
private theorem hp2_7 : posOK 20 8 60 1000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨10000000000, [-3, -1, -4, 4], [-19207905250, 234875563, 16445040, 681962, -85924, -2328, -47, -1], [0, 0, 0]⟩
private theorem hp2_8 : posOK 20 8 60 1000000 w2 c2_8 = true := by decide +kernel
private def c2_9 : ECert := ⟨10000000000000000000, [-5, -2, -6, 6], [-32302702864529233221, 425092254014855696, 22674249038896616, 900265357069799, -128709498701010, -3632754938727, -86157032540, -1214558474], [-292732, 1835357, 1174380]⟩
private theorem hp2_9 : posOK 20 8 60 1000000 w2 c2_9 = true := by decide +kernel
private def c2_10 : ECert := ⟨10000000000000000000, [-2, 2, -1, -2], [36249192690770677, -159443822845445396, -11881959152065683, 1375405978798325, -35576040540569, 1970805752985, 38266206553, 698786164], [1007459, -10015508, 1007453]⟩
private theorem hp2_10 : posOK 20 8 60 1000000 w2 c2_10 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8, c2_9, c2_10]
private theorem ha2 : AllPos 20 8 60 1000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, trivial⟩
private theorem hn2_0 : cutsNo 20 8 60 2 [4, 18, 32, 44, 58, 60] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 2), (1111934, 1114055), (3798852, 3801147), (6486566, 6487446)]
private theorem hw3 : winOK 20 8 51 100000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨1000000000000000000, [0, 1, 0, 1], [500075935551089411, 36709342934455, 34644817706523, 34536158353701, -1918022462882, 16720972, 877665, 43883], [-158703, -163305, 30588]⟩
private theorem hp3_0 : posOK 20 8 51 100000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨10000000000000000000, [0, -1, 0, -1], [-4996184764247031746, -126326789743699, -333775912491014, -344694608500265, 19215328281607, 1680054462, 88190165, 4409539], [1631011, 1631011, -305871]⟩
private theorem hp3_1 : posOK 20 8 51 100000 w3 c3_1 = true := by decide +kernel
private theorem hn3 : pairNo 20 8 51 [9, 11, 15, 17, 19, 23, 27, 31, 33, 35, 41, 43, 45, 47, 49, 51] c3_0 c3_1 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(0, 35), (111195643, 111403227), (379887640, 380112327), (648657572, 648743558)]
private theorem hw4 : winOK 20 8 50 10000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7181834679, 676710471, 21918597, -301980, -72288, -4012, -112, -1], [0, 0, 0]⟩
private theorem hp4_0 : posOK 20 8 50 10000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨1000000000, [0, 0, 0, -1], [-63461218, -6327256, -196036, 4238, 787, 43, 1, 0], [0, 0, 0]⟩
private theorem hp4_1 : posOK 20 8 50 10000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30905397, 1194875, -39890, -999, 136, 4, 0, 0], [0, 0, 0]⟩
private theorem hp4_2 : posOK 20 8 50 10000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2382808930, -82238474, 5949445, 203102, -8216, -154, 18, 0], [0, 0, 0]⟩
private theorem hp4_3 : posOK 20 8 50 10000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43660150628536946, -629124193296130, -16142781120742, 3877244992951, -113111842300, 4350523586, 129997440, 1802949], [-71457, -23092, 2881]⟩
private theorem hp4_4 : posOK 20 8 50 10000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨10000000000000000000, [0, -1, 0, 0], [-4278269634179783217, 67530597224151478, 1857340412762401, -374931739347293, 11984482486704, -399620542360, -11139808142, -87298071], [2549275, 2549274, -301627]⟩
private theorem hp4_5 : posOK 20 8 50 10000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨1000000000000000000, [1, 0, 0, 0], [261927628755631943, -8245585289860567, 561087620926496, -14184448074473, 1098652167213, -15314284791, 1779857555, 22568354], [-3844572, 295424, -19097]⟩
private theorem hp4_6 : posOK 20 8 50 10000000 w4 c4_6 = true := by decide +kernel
private def c4_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-192895869022876280, 11878835814002254, -369863909846877, 24248849628819, -568950645241, 43189459906, -316593639, 50594837], [7939, -94421, 7939]⟩
private theorem hp4_7 : posOK 20 8 50 10000000 w4 c4_7 = true := by decide +kernel
private def c4_8 : ECert := ⟨10000000000000000000, [-3, -1, -4, 4], [-19208675007140605039, 234835050966753720, 16442907834069813, 681849672909353, -85929670611720, -2328662351196, -47213677320, -676467627], [-15418481, 1440178, 815166]⟩
private theorem hp4_8 : posOK 20 8 50 10000000 w4 c4_8 = true := by decide +kernel
private def c4_9 : ECert := ⟨1000000000000000000000, [3, 4, 4, -4], [3230727305194554594308, -42354321320433809155, -2128421092095287264, 48140441709764547, 5200035958174520, 363404264215680, 8622462738373, 121793831667], [-595056660, -836438476, 4923574]⟩
private theorem hp4_9 : posOK 20 8 50 10000000 w4 c4_9 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9]
private theorem ha4 : AllPos 20 8 50 10000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, trivial⟩
private theorem hn4_0 : cutsNo 20 8 50 2 [20, 36, 50] s4 = true := by decide +kernel
private def w5 : List (ℤ × ℤ) := [(0, 17), (111228850, 111370007), (379923598, 380076386), (648671336, 648729807)]
private theorem hw5 : winOK 20 8 34 10000000 w5 = true := by decide +kernel
private def c5_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7180648887, 676648066, 21915312, -302153, -72297, -4012, -112, -1], [0, 0, 0]⟩
private theorem hp5_0 : posOK 20 8 34 10000000 w5 c5_0 = true := by decide +kernel
private def c5_1 : ECert := ⟨100000000000000000000, [0, 0, 0, -1], [-6346581427838296722, -632749786328266339, -19604876535200958, 423754753907127, 78697013968901, 4349199342104, 129927933714, 1799473858], [-55490813, -6756387, -177552]⟩
private theorem hp5_1 : posOK 20 8 34 10000000 w5 c5_1 = true := by decide +kernel
private def c5_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30899329, 1194555, -39907, -1000, 136, 4, 0, 0], [0, 0, 0]⟩
private theorem hp5_2 : posOK 20 8 34 10000000 w5 c5_2 = true := by decide +kernel
private def c5_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2383117519, -82254716, 5948590, 203057, -8218, -154, 18, 0], [0, 0, 0]⟩
private theorem hp5_3 : posOK 20 8 34 10000000 w5 c5_3 = true := by decide +kernel
private def c5_4 : ECert := ⟨100000000000000000000, [0, 1, 0, 0], [43653623035492710344, -629467750782795100, -16160863136879458, 3876293309541142, -113161928292913, 4347887663196, 129859074192, 1796030889], [-71590495, -23083813, 2880945]⟩
private theorem hp5_4 : posOK 20 8 34 10000000 w5 c5_4 = true := by decide +kernel
private def c5_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-427920022567623537, 6748161954780742, 185476252476558, -37506742172987, 1197734113784, -39999631962, -1115953350, -8828436], [254945, 254945, -30161]⟩
private theorem hp5_5 : posOK 20 8 34 10000000 w5 c5_5 = true := by decide +kernel
private def c5_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [26186708965424925, -824877157685791, 56091991925312, -1419327441085, 109818761181, -1533873038, 177857428, 2250419], [-384452, 29549, -1910]⟩
private theorem hp5_6 : posOK 20 8 34 10000000 w5 c5_6 = true := by decide +kernel
private def c5_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-192924409141438508, 11877333714255991, -369942967090831, 24244688819274, -569169627767, 43177935269, -317198598, 50564589], [7936, -94382, 7936]⟩
private theorem hp5_7 : posOK 20 8 34 10000000 w5 c5_7 = true := by decide +kernel
private def c5_8 : ECert := ⟨1000000000000000000, [-3, -1, -4, 4], [-1920990825742982126, 23477014457274963, 1643949176126602, 68166988143245, -8593913260410, -232916032036, -4723981804, -67777469], [-1546678, 144064, 81514]⟩
private theorem hp5_8 : posOK 20 8 34 10000000 w5 c5_8 = true := by decide +kernel
private def c5_9 : ECert := ⟨10000000000000000000, [-12, 12, -11, 12], [2385629630579981886, 90237990620153025, 2322641797223274, 8083329851221965, -452228052524369, 151917114860, -17862929608, -228901252], [1590294, -40501649, 7225983]⟩
private theorem hp5_9 : posOK 20 8 34 10000000 w5 c5_9 = true := by decide +kernel
private def s5 : List ECert := [c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9]
private theorem ha5 : AllPos 20 8 34 10000000 w5 s5 := by
  simp only [s5, AllPos]
  exact ⟨hp5_0, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, trivial⟩
private theorem hn5_0 : cutsNo 20 8 34 2 [34] s5 = true := by decide +kernel
private def w6 : List (ℤ × ℤ) := [(0, 5), (11119978, 11139909), (37989212, 38010785), (64865928, 64874185)]
private theorem hw6 : winOK 20 8 48 1000000 w6 = true := by decide +kernel
private def c6_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7181687918, 676702747, 21918190, -302001, -72289, -4012, -112, -1], [0, 0, 0]⟩
private theorem hp6_0 : posOK 20 8 48 1000000 w6 c6_0 = true := by decide +kernel
private def c6_1 : ECert := ⟨10000000000000000000, [0, 0, 0, -1], [-634617882614842505, -63272859603045604, -1960376123930495, 42381345564526, 7870010364329, 434936193494, 12993646820, 179990055], [-5546601, -675619, -17755]⟩
private theorem hp6_1 : posOK 20 8 48 1000000 w6 c6_1 = true := by decide +kernel
private def c6_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30904642, 1194835, -39892, -999, 136, 4, 0, 0], [0, 0, 0]⟩
private theorem hp6_2 : posOK 20 8 48 1000000 w6 c6_2 = true := by decide +kernel
private def c6_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2382847362, -82240497, 5949338, 203097, -8216, -154, 18, 0], [0, 0, 0]⟩
private theorem hp6_3 : posOK 20 8 48 1000000 w6 c6_3 = true := by decide +kernel
private def c6_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43659338297468469, -629166946791739, -16145031326246, 3877126561852, -113118075192, 4350195561, 129980221, 1802088], [-71474, -23091, 2881]⟩
private theorem hp6_4 : posOK 20 8 48 1000000 w6 c6_4 = true := by decide +kernel
private def c6_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-427838559233658139, 6752449429565199, 185701919093677, -37494864632787, 1198359262442, -39966736666, -1114226605, -8742097], [254930, 254930, -30162]⟩
private theorem hp6_5 : posOK 20 8 48 1000000 w6 c6_5 = true := by decide +kernel
private def c6_6 : ECert := ⟨1000000000000000000, [1, 0, 0, 0], [261920136200391827, -8245979643727843, 561066865571976, -14185540462557, 1098594671700, -15317310265, 1779698729, 22560413], [-3844568, 295432, -19098]⟩
private theorem hp6_6 : posOK 20 8 48 1000000 w6 c6_6 = true := by decide +kernel
private def c6_7 : ECert := ⟨10000000000000000000, [-1, 0, 0, 0], [-1928994572166684280, 118786469632888284, -3698738493805072, 242483265064650, -5689781770598, 431880109635, -3166696968, 505910343], [79387, -944165, 79387]⟩
private theorem hp6_7 : posOK 20 8 48 1000000 w6 c6_7 = true := by decide +kernel
private def c6_8 : ECert := ⟨10000000000, [-3, -1, -4, 4], [-19208830362, 234826875, 16442478, 681827, -85931, -2329, -47, -1], [0, 0, 0]⟩
private theorem hp6_8 : posOK 20 8 48 1000000 w6 c6_8 = true := by decide +kernel
private def c6_9 : ECert := ⟨10000000000000000000, [-20, -7, -24, 24], [-124850351536925730134, 1637164229830420324, 89067330610541739, 3987976071983228, -526191799878714, -14098210462389, -331746135080, -4683826597], [-8514904, 5034152, 4985464]⟩
private theorem hp6_9 : posOK 20 8 48 1000000 w6 c6_9 = true := by decide +kernel
private def c6_10 : ECert := ⟨1000000000000000000, [-2, 2, -1, -2], [3385577253495353, -15956979475318339, -1188858903739177, 137505704629716, -3559440471509, 196983927521, 3821547235, 69624950], [100747, -1001459, 100747]⟩
private theorem hp6_10 : posOK 20 8 48 1000000 w6 c6_10 = true := by decide +kernel
private def s6 : List ECert := [c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8, c6_9, c6_10]
private theorem ha6 : AllPos 20 8 48 1000000 w6 s6 := by
  simp only [s6, AllPos]
  exact ⟨hp6_0, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9, hp6_10, trivial⟩
private theorem hn6_0 : cutsNo 20 8 48 2 [46, 48] s6 = true := by decide +kernel
private def w7 : List (ℤ × ℤ) := [(0, 45), (111181116, 111417761), (379871907, 380128049), (648651550, 648749573)]
private theorem hw7 : winOK 20 8 57 10000000 w7 = true := by decide +kernel
private def c7_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7182348786, 676737527, 21920020, -301905, -72284, -4012, -112, -1], [0, 0, 0]⟩
private theorem hp7_0 : posOK 20 8 57 10000000 w7 c7_0 = true := by decide +kernel
private def c7_1 : ECert := ⟨100000000000000000000, [0, 0, 0, -1], [-6345920820449533411, -632715016401822626, -19603046514949829, 423851073353740, 78702083594685, 4349466130811, 129941937452, 1800173999], [-55449980, -6756062, -177551]⟩
private theorem hp7_1 : posOK 20 8 57 10000000 w7 c7_1 = true := by decide +kernel
private def c7_2 : ECert := ⟨1000000000000000000000, [0, 0, 1, 0], [309080476378132604684, 11950141118674815160, -398823709851269381, -9988095819270296, 1364819753385646, 44001458090005, -273969240744, 52726060358], [74041577, 74041751, -22953793]⟩
private theorem hp7_2 : posOK 20 8 57 10000000 w7 c7_2 = true := by decide +kernel
private def c7_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2382674095, -82231378, 5949818, 203122, -8214, -154, 18, 0], [0, 0, 0]⟩
private theorem hp7_3 : posOK 20 8 57 10000000 w7 c7_3 = true := by decide +kernel
private def c7_4 : ECert := ⟨1000000000000000000, [0, 1, 0, 0], [436630115814847907, -6289736167013492, -161348560254024, 38776621032602, -1130898902698, 43516788746, 1300580833, 18059813], [-713983, -230957, 28812]⟩
private theorem hp7_4 : posOK 20 8 57 10000000 w7 c7_4 = true := by decide +kernel
private def c7_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-427786323236758530, 6755198645527591, 185846621588431, -37487248461037, 1198760123138, -39945643474, -1113119381, -8686735], [254920, 254920, -30164]⟩
private theorem hp7_5 : posOK 20 8 57 10000000 w7 c7_5 = true := by decide +kernel
private def c7_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [26195412126114940, -824419093707267, 56116100911985, -1418058557625, 109885546159, -1530358712, 178041913, 2259643], [-384460, 29539, -1909]⟩
private theorem hp7_6 : posOK 20 8 57 10000000 w7 c7_6 = true := by decide +kernel
private def c7_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-192883412338012008, 11879491428696932, -369829404387298, 24250665662519, -568855067777, 43194489972, -316329595, 50608039], [7941, -94439, 7941]⟩
private theorem hp7_7 : posOK 20 8 57 10000000 w7 c7_7 = true := by decide +kernel
private def c7_8 : ECert := ⟨10000000000, [-2, -3, -3, 3], [-23571222927, 297275698, 17378101, -395871, -36220, -2762, -60, -1], [0, 0, 0]⟩
private theorem hp7_8 : posOK 20 8 57 10000000 w7 c7_8 = true := by decide +kernel
private def c7_9 : ECert := ⟨10000000000000000000, [-1, 1, -1, 1], [1996853931106863, 759352240171406, 694220849539192, 690792877018076, -38356780519378, 527497993, 27688459, 1384428], [-3163318, -3266588, 611772]⟩
private theorem hp7_9 : posOK 20 8 57 10000000 w7 c7_9 = true := by decide +kernel
private def c7_10 : ECert := ⟨10000000000000, [-3, -4, -4, 4], [-32301407689639, 423851916011, 21300458412, -480549292, -51955353, -3631674, -86100, -1212], [6, 8, 0]⟩
private theorem hp7_10 : posOK 20 8 57 10000000 w7 c7_10 = true := by decide +kernel
private def c7_11 : ECert := ⟨10000000000000000000, [-37, -48, -48, 48], [-390005334299073873204, 5180827880893749229, 250634045925643978, -5591093324904825, -632679526721998, -43333737575104, -1046109236574, -14521697156], [98026196, 98026162, -433701]⟩
private theorem hp7_11 : posOK 20 8 57 10000000 w7 c7_11 = true := by decide +kernel
private def s7 : List ECert := [c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6, c7_7, c7_8, c7_9, c7_10, c7_11]
private theorem ha7 : AllPos 20 8 57 10000000 w7 s7 := by
  simp only [s7, AllPos]
  exact ⟨hp7_0, hp7_1, hp7_2, hp7_3, hp7_4, hp7_5, hp7_6, hp7_7, hp7_8, hp7_9, hp7_10, hp7_11, trivial⟩
private theorem hn7_0 : cutsNo 20 8 57 2 [52, 56, 57] s7 = true := by decide +kernel
private def w8 : List (ℤ × ℤ) := [(0, 6), (11117695, 11142193), (37986740, 38013256), (64864982, 64875131)]
private theorem hw8 : winOK 20 8 59 1000000 w8 = true := by decide +kernel
private def c8_0 : ECert := ⟨100000000000, [0, 0, 0, 1], [7182497528, 676745355, 21920432, -301883, -72283, -4012, -112, -1], [0, 0, 0]⟩
private theorem hp8_0 : posOK 20 8 59 1000000 w8 c8_0 = true := by decide +kernel
private def c8_1 : ECert := ⟨1000000000, [0, 0, 0, -1], [-63458619, -6327119, -196029, 4239, 787, 43, 1, 0], [0, 0, 0]⟩
private theorem hp8_1 : posOK 20 8 59 1000000 w8 c8_1 = true := by decide +kernel
private def c8_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30908797, 1195054, -39880, -999, 136, 4, 0, 0], [0, 0, 0]⟩
private theorem hp8_2 : posOK 20 8 59 1000000 w8 c8_2 = true := by decide +kernel
private def c8_3 : ECert := ⟨10000000000, [0, 0, -1, 0], [-2382635636, -82229354, 5949925, 203128, -8214, -154, 18, 0], [0, 0, 0]⟩
private theorem hp8_3 : posOK 20 8 59 1000000 w8 c8_3 = true := by decide +kernel
private def c8_4 : ECert := ⟨10000000000000000000, [0, 1, 0, 0], [4366382403033531190, -62893085615582300, -1613260545978429, 387778055262375, -11308365641520, 435200695318, 13007530485, 180684239], [-7138174, -2309677, 288118]⟩
private theorem hp8_4 : posOK 20 8 59 1000000 w8 c8_4 = true := by decide +kernel
private def c8_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42777484298547644, 675580286474918, 18587842385834, -3748557456971, 119884822473, -3994100768, -111287604, -867457], [25492, 25492, -3016]⟩
private theorem hp8_5 : posOK 20 8 59 1000000 w8 c8_5 = true := by decide +kernel
private def c8_6 : ECert := ⟨10000000000000000000, [1, 0, 0, 0], [2619616417798913801, -82437951155194483, 5611818420352722, -141794891065263, 10989131719240, -153005503389, 17805785480, 226044026], [-38446035, 2953859, -190942]⟩
private theorem hp8_6 : posOK 20 8 59 1000000 w8 c8_6 = true := by decide +kernel
private def c8_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-192879777975078323, 11879682711204169, -369819337103590, 24251195522300, -568827181396, 43195957537, -316252557, 50611891], [7941, -94444, 7941]⟩
private theorem hp8_7 : posOK 20 8 59 1000000 w8 c8_7 = true := by decide +kernel
private def c8_8 : ECert := ⟨10000000000, [-2, -3, -3, 3], [-23571120870, 297281070, 17378384, -395856, -36219, -2762, -60, -1], [0, 0, 0]⟩
private theorem hp8_8 : posOK 20 8 59 1000000 w8 c8_8 = true := by decide +kernel
private def c8_9 : ECert := ⟨1000000000, [-1, 1, -1, 1], [215555, 76770, 69466, 69082, -3836, 0, 0, 0], [0, 0, 0]⟩
private theorem hp8_9 : posOK 20 8 59 1000000 w8 c8_9 = true := by decide +kernel
private def c8_10 : ECert := ⟨10000000000000000000, [-5, -4, -6, 6], [-40907917517944993065, 557591583346590522, 26254093428196274, 143305159871216, -105114042011129, -4451651465790, -109468419803, -1440743135], [6829283, 6829275, 577303]⟩
private theorem hp8_10 : posOK 20 8 59 1000000 w8 c8_10 = true := by decide +kernel
private def c8_11 : ECert := ⟨1000000000000000000, [10, 3, 12, -12], [6042615366543961706, -77744246250685228, -4321686837553574, -216102604785045, 27016328484636, 690587315105, 16327312696, 244676248], [-2, -91885, -266139]⟩
private theorem hp8_11 : posOK 20 8 59 1000000 w8 c8_11 = true := by decide +kernel
private def s8 : List ECert := [c8_0, c8_1, c8_2, c8_3, c8_4, c8_5, c8_6, c8_7, c8_8, c8_9, c8_10, c8_11]
private theorem ha8 : AllPos 20 8 59 1000000 w8 s8 := by
  simp only [s8, AllPos]
  exact ⟨hp8_0, hp8_1, hp8_2, hp8_3, hp8_4, hp8_5, hp8_6, hp8_7, hp8_8, hp8_9, hp8_10, hp8_11, trivial⟩
private theorem hn8_0 : cutsNo 20 8 59 2 [59] s8 = true := by decide +kernel

/-- `n(20, 16) ≥ 1887062682`. -/
public theorem lower_20_16 : Cage.LowerBound 20 16 1887062682 :=
  lower_of_no_evenExcess 20 8 120 1887062682 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 61, e ∈ [0, 1, 2, 3, 5, 6, 7, 8, 10, 12, 13, 14, 16, 21, 22, 24, 25, 26, 28, 29, 30, 37, 38, 39, 40, 42, 53, 54, 55] ++ ([4, 18, 32, 44, 58, 60] ++ ([9, 11, 15, 17, 19, 23, 27, 31, 33, 35, 41, 43, 45, 47, 49, 51] ++ ([20, 36, 50] ++ ([34] ++ ([46, 48] ++ ([52, 56, 57] ++ [59])))))) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he | he | he | he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_pair (by decide) (by decide) hw3 hp3_0 hp3_1 hn3 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw4 rfl ha4 hn4_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw5 rfl ha5 hn5_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw6 rfl ha6 hn6_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw7 rfl ha7 hn7_0 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw8 rfl ha8 hn8_0 he h

end LeapsInBounds.Proofs.CageEven
