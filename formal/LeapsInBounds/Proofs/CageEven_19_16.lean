module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(19, 16) ≥ M + 118 = 1296466068`

A graph of this kind with at most `M + 117` vertices, `M = 1296465950`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 116 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 5 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 2), (1053131, 1055700), (3598609, 3601390), (6145051, 6146117)]
private theorem hw1 : winOK 19 8 54 100000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨100000000000000000000, [0, 0, 0, 1], [7222751620089910938, 715681595831226931, 24404303584469030, -359812902611647, -90006084541489, -5264392572077, -155237438053, -1331646146], [14957147, 14957148, 72573]⟩
private theorem hp1_0 : posOK 19 8 54 100000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000000000000, [0, 0, 0, -1], [-6385263271466317159, -669154486200462954, -21819464610508042, 503414973154359, 97983906274526, 5707533118800, 179784590145, 2623601967], [-86030583, -11006522, -304883]⟩
private theorem hp1_1 : posOK 19 8 54 100000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 19 8 54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 35, 36, 37, 38, 39, 40, 41, 50, 51, 52, 53, 54] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 620), (1053037589, 1055794024), (3598507919, 3601491463), (6145013317, 6146155071)]
private theorem hw2 : winOK 19 8 58 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000000000, [0, 0, 0, 1], [72231074494211, 7157013620748, 244054016388, -3597519021, -900026957, -52642043, -1552270, -13311], [150, 150, 1]⟩
private theorem hp2_0 : posOK 19 8 58 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000000000000000000, [0, 0, 0, -1], [-63851249738391990, -6691468026606473, -218190377287571, 5034386894957, 979852239061, 57076063099, 1797886440, 26238153], [-860174, -110064, -3049]⟩
private theorem hp2_1 : posOK 19 8 58 100000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30977334, 1259306, -44473, -1165, 170, 6, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 19 8 58 100000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-238866161, -8653774, 663581, 23804, -1022, -20, 2, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 19 8 58 100000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43627681122563958, -664611728110488, -17743463889731, 4553484736929, -140081041606, 5712240505, 180045332, 2637325], [-111592, -37322, 4948]⟩
private theorem hp2_4 : posOK 19 8 58 100000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨10000000000000000000, [0, -1, 0, 0], [-4273049805663404906, 71445519010947566, 2051255110588822, -439964638584603, 14862753962074, -523751285274, -15374851409, -125328097], [4119437, 4119437, -517980]⟩
private theorem hp2_5 : posOK 19 8 58 100000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨1000000000000000000, [1, 0, 0, 0], [261389453916944809, -8677809572652197, 624009051020567, -16630668208385, 1361913018613, -19995964130, 2460354236, 32777861], [-5901665, 478730, -32782]⟩
private theorem hp2_6 : posOK 19 8 58 100000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨100000000000000000000, [-1, 0, 0, 0], [-19232819696481930328, 1251454610359558589, -41085702037350165, 2847244083082706, -70404262246460, 5653839723446, -43613753241, 7375984870], [1366864, -15345534, 1366864]⟩
private theorem hp2_7 : posOK 19 8 58 100000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨100000000000, [-3, -1, -4, 4], [-191937886270, 2489287402, 183596652, 7962869, -1068323, -30545, -653, -10], [0, 0, 0]⟩
private theorem hp2_8 : posOK 19 8 58 100000000 w2 c2_8 = true := by decide +kernel
private def c2_9 : ECert := ⟨1000000000000000000, [-5, -2, -6, 6], [-3227644634926783310, 45015540736306974, 2531455154851045, 105034974929139, -16002950128202, -476607660328, -11922914345, -177136663], [-12724, 309125, 201666]⟩
private theorem hp2_9 : posOK 19 8 58 100000000 w2 c2_9 = true := by decide +kernel
private def c2_10 : ECert := ⟨1000000000000000000, [-2, 2, -1, -2], [1717042086545297, -16944935745726317, -1318554911500629, 161377834250726, -4411813706512, 258030952462, 5270212775, 100544238], [173304, -1625596, 173304]⟩
private theorem hp2_10 : posOK 19 8 58 100000000 w2 c2_10 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8, c2_9, c2_10]
private theorem ha2 : AllPos 19 8 58 100000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, trivial⟩
private theorem hn2_0 : cutsNo 19 8 58 2 [17, 30, 31, 42, 43, 44, 58] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(0, 40), (105332264, 105550881), (359881666, 360118295), (614513150, 614603705)]
private theorem hw3 : winOK 19 8 46 10000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000000000, [0, 0, 0, 1], [7222038232523, 715641967180, 24402102111, -359935202, -90012879, -5264770, -155258, -1333], [15, 15, 0]⟩
private theorem hp3_0 : posOK 19 8 46 10000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨1000000000000000000, [0, 0, 0, -1], [-63855447003090893, -6691701216359540, -218203332464375, 5033667138701, 979812250902, 57073841866, 1797763408, 26231678], [-860572, -110067, -3049]⟩
private theorem hp3_1 : posOK 19 8 46 10000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30971828, 1259000, -44490, -1166, 170, 6, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 19 8 46 10000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-238894227, -8655333, 663494, 23799, -1023, -20, 2, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 19 8 46 10000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43621734859441033, -664942076780438, -17761816581200, 4552465146495, -140137681976, 5709094061, 179871043, 2628152], [-111778, -37310, 4947]⟩
private theorem hp3_4 : posOK 19 8 46 10000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000000, [0, -1, 0, 0], [-427389417449218283, 7139861036433855, 204864892620174, -44010943245034, 1485470963225, -52419807325, -1539959980, -12663067], [411969, 411969, -51795]⟩
private theorem hp3_5 : posOK 19 8 46 10000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [26133444447172164, -868086568258964, 62383926365703, -1664010073278, 136138897419, -2002507117, 245874183, 3269300], [-590158, 47883, -3279]⟩
private theorem hp3_6 : posOK 19 8 46 10000000 w3 c3_6 = true := by decide +kernel
private def c3_7 : ECert := ⟨100000000000000000000, [-1, 0, 0, 0], [-19235408934975386413, 1251310764561333368, -41093693343258983, 2846800135341806, -70428924998747, 5652469669064, -43689644556, 7371990566], [1366346, -15339646, 1366346]⟩
private theorem hp3_7 : posOK 19 8 46 10000000 w3 c3_7 = true := by decide +kernel
private def c3_8 : ECert := ⟨100000000000, [-3, -1, -4, 4], [-191949119554, 2488663353, 183561984, 7960943, -1068430, -30551, -654, -10], [0, 0, 0]⟩
private theorem hp3_8 : posOK 19 8 46 10000000 w3 c3_8 = true := by decide +kernel
private def c3_9 : ECert := ⟨10000000000000000000, [-5, -2, -6, 6], [-32278109296846095096, 450063024623982127, 25309419311067626, 1050064629099591, -160045339887838, -4766956465651, -119277883665, -1773931987], [-218536, 3092149, 2016570]⟩
private theorem hp3_9 : posOK 19 8 46 10000000 w3 c3_9 = true := by decide +kernel
private def c3_10 : ECert := ⟨100000000000000000, [-2, 2, -1, -2], [142690730974584, -1696105470628954, -131945037547430, 16132808787904, -441457726827, 25787743128, 526170861, 10009666], [17331, -162541, 17331]⟩
private theorem hp3_10 : posOK 19 8 46 10000000 w3 c3_10 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9, c3_10]
private theorem ha3 : AllPos 19 8 46 10000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, hp3_7, hp3_8, hp3_9, hp3_10, trivial⟩
private theorem hn3_0 : cutsNo 19 8 46 2 [18, 32, 46] s3 = true := by decide +kernel
private def w4 : List (ℤ × ℤ) := [(0, 61), (105306133, 105577027), (359853364, 360146577), (614502315, 614614525)]
private theorem hw4 : winOK 19 8 57 10000000 w4 = true := by decide +kernel
private def c4_0 : ECert := ⟨10000000000000000, [0, 0, 0, 1], [722301811737734, 71569639971513, 2440512596860, -35976721656, -9000354646, -526425159, -15522963, -133124], [1496, 1496, 7]⟩
private theorem hp4_0 : posOK 19 8 57 10000000 w4 c4_0 = true := by decide +kernel
private def c4_1 : ECert := ⟨10000000000, [0, 0, 0, -1], [-638515866, -66914867, -2181914, 50343, 9798, 571, 18, 0], [0, 0, 0]⟩
private theorem hp4_1 : posOK 19 8 57 10000000 w4 c4_1 = true := by decide +kernel
private def c4_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30976877, 1259281, -44475, -1165, 170, 6, 0, 0], [0, 0, 0]⟩
private theorem hp4_2 : posOK 19 8 57 10000000 w4 c4_2 = true := by decide +kernel
private def c4_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-238868437, -8653901, 663574, 23804, -1022, -20, 2, 0], [0, 0, 0]⟩
private theorem hp4_3 : posOK 19 8 57 10000000 w4 c4_3 = true := by decide +kernel
private def c4_4 : ECert := ⟨10000000000000000000, [0, 1, 0, 0], [4362718877554007727, -66463908216742426, -1774498349664252, 455340031753624, -14008573128657, 571197997735, 18003089983, 263656567], [-11160684, -3732103, 494761]⟩
private theorem hp4_4 : posOK 19 8 57 10000000 w4 c4_4 = true := by decide +kernel
private def c4_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42731196721757626, 714416375933128, 20510394675365, -4399766194536, 148620883400, -5237882538, -153768992, -1254359], [41195, 41195, -5180]⟩
private theorem hp4_5 : posOK 19 8 57 10000000 w4 c4_5 = true := by decide +kernel
private def c4_6 : ECert := ⟨1000000000000000000, [1, 0, 0, 0], [261384971508019705, -8678058613307914, 623995215817991, -16631436848132, 1361870315197, -19998335931, 2460222842, 32770946], [-5901663, 478739, -32782]⟩
private theorem hp4_6 : posOK 19 8 57 10000000 w4 c4_6 = true := by decide +kernel
private def c4_7 : ECert := ⟨10000000000000000000, [-1, 0, 0, 0], [-1923302513410945172, 125144319732956676, -4108633609000137, 284720886197138, -7040621890035, 565373101889, -4361977462, 737566795], [136682, -1534504, 136682]⟩
private theorem hp4_7 : posOK 19 8 57 10000000 w4 c4_7 = true := by decide +kernel
private def c4_8 : ECert := ⟨10000000000000000000, [-2, -3, -3, 3], [-23553008352262224648, 314822325407098540, 19337754162075421, -468023177892536, -45152742215457, -3623453474326, -83210375013, -1243391135], [-7235703, 11390403, -144947]⟩
private theorem hp4_8 : posOK 19 8 57 10000000 w4 c4_8 = true := by decide +kernel
private def c4_9 : ECert := ⟨1000000000, [-1, 1, -1, 1], [272645, 91619, 81562, 81004, -4761, 0, 0, 0], [0, 0, 0]⟩
private theorem hp4_9 : posOK 19 8 57 10000000 w4 c4_9 = true := by decide +kernel
private def c4_10 : ECert := ⟨1000000000000000000, [-5, -2, -6, 6], [-3227658179684801541, 45014788250734337, 2531413349139388, 105032652535354, -16003079138722, -476614827428, -11923311347, -177157558], [-13489, 309131, 201665]⟩
private theorem hp4_10 : posOK 19 8 57 10000000 w4 c4_10 = true := by decide +kernel
private def c4_11 : ECert := ⟨1000000000000000000, [27, 7, 32, -32], [15742793573250644686, -216315241491590705, -12515209873643685, -725619593662393, 91332206196671, 2347615329803, 59016114571, 922573043], [17802, 17800, -1276065]⟩
private theorem hp4_11 : posOK 19 8 57 10000000 w4 c4_11 = true := by decide +kernel
private def s4 : List ECert := [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10, c4_11]
private theorem ha4 : AllPos 19 8 57 10000000 w4 s4 := by
  simp only [s4, AllPos]
  exact ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4, hp4_5, hp4_6, hp4_7, hp4_8, hp4_9, hp4_10, hp4_11, trivial⟩
private theorem hn4_0 : cutsNo 19 8 57 2 [33, 45, 47, 49, 56, 57] s4 = true := by decide +kernel
private def w5 : List (ℤ × ℤ) := [(0, 6), (10532750, 10555565), (35987651, 36012345), (61451117, 61460569)]
private theorem hw5 : winOK 19 8 48 1000000 w5 = true := by decide +kernel
private def c5_0 : ECert := ⟨1000000000000000, [0, 0, 0, 1], [72222162269288, 7156518547514, 244026513932, -3599046873, -900111836, -52646758, -1552531, -13325], [150, 150, 1]⟩
private theorem hp5_0 : posOK 19 8 48 1000000 w5 c5_0 = true := by decide +kernel
private def c5_1 : ECert := ⟨10000000000, [0, 0, 0, -1], [-638547307, -66916614, -2182011, 50338, 9798, 571, 18, 0], [0, 0, 0]⟩
private theorem hp5_1 : posOK 19 8 48 1000000 w5 c5_1 = true := by decide +kernel
private def c5_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30972750, 1259051, -44487, -1165, 170, 6, 0, 0], [0, 0, 0]⟩
private theorem hp5_2 : posOK 19 8 48 1000000 w5 c5_2 = true := by decide +kernel
private def c5_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-238889528, -8655072, 663508, 23800, -1023, -20, 2, 0], [0, 0, 0]⟩
private theorem hp5_3 : posOK 19 8 48 1000000 w5 c5_3 = true := by decide +kernel
private def c5_4 : ECert := ⟨100000000000000000, [0, 1, 0, 0], [43622728597901317, -664886869290314, -17758749527596, 4552635538549, -140128216344, 5709619887, 179900170, 2629685], [-111747, -37312, 4947]⟩
private theorem hp5_4 : posOK 19 8 48 1000000 w5 c5_4 = true := by decide +kernel
private def c5_5 : ECert := ⟨10000000000000000000, [0, -1, 0, 0], [-4273752559295537058, 71406477873313335, 2049086034821324, -440085147883926, 14856058813123, -524123138030, -15395449004, -126412205], [4119647, 4119647, -517953]⟩
private theorem hp5_5 : posOK 19 8 48 1000000 w5 c5_5 = true := by decide +kernel
private def c5_6 : ECert := ⟨100000000000000000, [1, 0, 0, 0], [26134365561580659, -868035394926369, 62386769398196, -1663852129911, 136147672308, -2002019729, 245901182, 3270721], [-590159, 47881, -3279]⟩
private theorem hp5_6 : posOK 19 8 48 1000000 w5 c5_6 = true := by decide +kernel
private def c5_7 : ECert := ⟨100000000000000000, [-1, 0, 0, 0], [-19234973333979999, 1251334965532347, -41092348932167, 2846874824891, -70424775755, 5652700159, -43676876, 7372662], [1366, -15341, 1366]⟩
private theorem hp5_7 : posOK 19 8 48 1000000 w5 c5_7 = true := by decide +kernel
private def c5_8 : ECert := ⟨1000000000000000000, [-3, -1, -4, 4], [-1919472394139728680, 24887678015075217, 1835677864853478, 79612652139650, -10684120837320, -305503032293, -6536099563, -98782452], [-2353032, 241616, 139979]⟩
private theorem hp5_8 : posOK 19 8 48 1000000 w5 c5_8 = true := by decide +kernel
private def c5_9 : ECert := ⟨10000000000000000000, [3, 4, 4, -4], [32282188606336001147, -448306950647735524, -23682409766261349, 569774903447676, 64808896931585, 4768258094223, 119349982093, 1777726758], [-9872017, -13603275, 84585]⟩
private theorem hp5_9 : posOK 19 8 48 1000000 w5 c5_9 = true := by decide +kernel
private def s5 : List ECert := [c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9]
private theorem ha5 : AllPos 19 8 48 1000000 w5 s5 := by
  simp only [s5, AllPos]
  exact ⟨hp5_0, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, hp5_9, trivial⟩
private theorem hn5_0 : cutsNo 19 8 48 2 [34, 48] s5 = true := by decide +kernel
private def w6 : List (ℤ × ℤ) := [(0, 57), (105310884, 105572273), (359858510, 360141435), (614504285, 614612558)]
private theorem hw6 : winOK 19 8 55 10000000 w6 = true := by decide +kernel
private def c6_0 : ECert := ⟨100000000000000, [0, 0, 0, 1], [7222841546171, 715686590901, 24404581072, -359797487, -90005228, -5264345, -155235, -1332], [15, 15, 0]⟩
private theorem hp6_0 : posOK 19 8 55 10000000 w6 c6_0 = true := by decide +kernel
private def c6_1 : ECert := ⟨10000000000000000000, [0, 0, 0, -1], [-638522807511641115, -66915253087338408, -2181935598123566, 50342100826442, 9798424157275, 570755174387, 17978562179, 262365626], [-8602721, -1100649, -30488]⟩
private theorem hp6_1 : posOK 19 8 55 10000000 w6 c6_1 = true := by decide +kernel
private def c6_2 : ECert := ⟨100000000, [0, 0, 1, 0], [30975965, 1259230, -44477, -1165, 170, 6, 0, 0], [0, 0, 0]⟩
private theorem hp6_2 : posOK 19 8 55 10000000 w6 c6_2 = true := by decide +kernel
private def c6_3 : ECert := ⟨1000000000, [0, 0, -1, 0], [-238873192, -8654165, 663559, 23803, -1022, -20, 2, 0], [0, 0, 0]⟩
private theorem hp6_3 : posOK 19 8 55 10000000 w6 c6_3 = true := by decide +kernel
private def c6_4 : ECert := ⟨10000000000000000000, [0, 1, 0, 0], [4362620475499687879, -66469375014449828, -1774802062608238, 455323159129038, -14009510438479, 571145928192, 18000205760, 263504767], [-11163755, -3731901, 494757]⟩
private theorem hp6_4 : posOK 19 8 55 10000000 w6 c6_4 = true := by decide +kernel
private def c6_5 : ECert := ⟨100000000000000000, [0, -1, 0, 0], [-42732598273615681, 714338514357037, 20506068751196, -4400006534370, 148607530813, -5238624147, -153810071, -1256521], [41195, 41195, -5180]⟩
private theorem hp6_5 : posOK 19 8 55 10000000 w6 c6_5 = true := by decide +kernel
private def c6_6 : ECert := ⟨10000000000000000, [1, 0, 0, 0], [2613756744215495, -86785751072605, 6239665202927, -166330309886, 13617817492, -200032553, 24599503, 327566], [-59016, 4788, -328]⟩
private theorem hp6_6 : posOK 19 8 55 10000000 w6 c6_6 = true := by decide +kernel
private def c6_7 : ECert := ⟨1000000000000000000, [-1, 0, 0, 0], [-192334682973206976, 12514185772514111, -410877038480390, 28471328746536, -704104402391, 56534965269, -436327639, 73749843], [13667, -153441, 13667]⟩
private theorem hp6_7 : posOK 19 8 55 10000000 w6 c6_7 = true := by decide +kernel
private def c6_8 : ECert := ⟨10000000000000, [-2, -3, -3, 3], [-23553133688317, 314815362565, 19337367329, -468044668, -45153936, -3623520, -83214, -1244], [-7, 11, 0]⟩
private theorem hp6_8 : posOK 19 8 55 10000000 w6 c6_8 = true := by decide +kernel
private def c6_9 : ECert := ⟨100000000000, [-1, 0, -1, 1], [-42955829375, 709584081, 27889173, 3657416, -329896, -5361, -161, -2], [0, 0, 0]⟩
private theorem hp6_9 : posOK 19 8 55 10000000 w6 c6_9 = true := by decide +kernel
private def c6_10 : ECert := ⟨10000000000, [-3, -4, -4, 4], [-32275348340, 448686965, 23703522, -568602, -64744, -4765, -119, -2], [0, 0, 0]⟩
private theorem hp6_10 : posOK 19 8 55 10000000 w6 c6_10 = true := by decide +kernel
private def c6_11 : ECert := ⟨10000000000000000000, [-13, -12, -16, 16], [-114068238313561643725, 1626568831616771660, 82081472087148136, -253104262576521, -326759665142247, -16470002533391, -423439219105, -6039221632], [35736950, 35736954, 1910466]⟩
private theorem hp6_11 : posOK 19 8 55 10000000 w6 c6_11 = true := by decide +kernel
private def s6 : List ECert := [c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, c6_8, c6_9, c6_10, c6_11]
private theorem ha6 : AllPos 19 8 55 10000000 w6 s6 := by
  simp only [s6, AllPos]
  exact ⟨hp6_0, hp6_1, hp6_2, hp6_3, hp6_4, hp6_5, hp6_6, hp6_7, hp6_8, hp6_9, hp6_10, hp6_11, trivial⟩
private theorem hn6_0 : cutsNo 19 8 55 2 [55] s6 = true := by decide +kernel

/-- `n(19, 16) ≥ 1296466068`. -/
public theorem lower_19_16 : Cage.LowerBound 19 16 1296466068 :=
  lower_of_no_evenExcess 19 8 116 1296466068 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 59, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 35, 36, 37, 38, 39, 40, 41, 50, 51, 52, 53, 54] ++ ([17, 30, 31, 42, 43, 44, 58] ++ ([18, 32, 46] ++ ([33, 45, 47, 49, 56, 57] ++ ([34, 48] ++ [55])))) := by decide +kernel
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
