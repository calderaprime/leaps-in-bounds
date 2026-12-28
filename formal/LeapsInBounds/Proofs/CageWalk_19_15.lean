module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(19, 15) ≥ M(19, 7) + 104 = 684246022`

Every even excess from the Moore order `M(19, 7) = 684245918` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 24 certificates in 1 group(s),
each made for the largest excess of its group and used for all of them.
-/

public section

set_option maxHeartbeats 2000000
-- one declaration at a time: run in parallel the kernel checks need too much memory
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageWalk

open LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
  LeapsInBounds.Proofs.CageWindowWalk LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w0 : List (ℤ × ℤ) :=
  [(-7884469654,-7882996541),(-6145829368,-6141003215),(-3478620944,-3470830099),(-251324320,
  -242713759),(3046651584,3053631616),(5888472690,5892403412),(7807752576,7808876024)]
private def c0_0 : C3Cert :=
  ⟨⟨100000000000000000000000,[-128,128,39,115,65,114,128],[[8169577651271776477585925,0,0,0],
  [459012368344457251457135,14274343128344050004,0,-8651592153],[-39187760297924645560959,
  -2034105997234802627,0,-348935137],[24389480835712319305196,236610972405645165,-41692366393,
  -28829372],[-3301090162344198404581,-67809901029426224,-3904591827,0],[1506090914139244947803,
  8245691286857694,0,0],[-620197934581966040043,-2583454384770432,-363430510658,0],
  [38269571958668780037,239302399584731,-6443259954,-615112],[],[-3864113806,0,-1932056903,0]],0⟩,
  0,0,[],[],[]⟩
private theorem p0_0 : posRW 19 7 102 1000000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨10000000000000000000000,[256,-256,-107,-214,-173,-203,-256],[[-1712347988982219745768496,0,0,
  0],[-85638586454404994935846,-1646646239242519000,-132801502688,-1423219285],
  [11124033360196384092488,452902592664907776,-25509190360,-277243401],[-4460092501635007888076,
  -59423234812947538,0,0],[823731943293855433006,12864712232054906,0,0],[-372007315497061966059,
  -2035971888556742,-203969993860,-2749892],[86349641318143624869,497801066904366,0,-2812351],
  [-7985467713565783431,-54817531421773,-7749361326,-2634838],[-10536246368,0,-2634061592,0],
  [-40773352,0,-10193338,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_1 : posRW 19 7 102 1000000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨10000000000000000000000,[-19,-103,-65,-102,-52,-128,128],[[-740642974548697801195007,0,0,0],
  [21946954572540079366715,-1057536446758681875,0,-638440318],[10297469034099283108007,
  -85017393231509011,0,-3150975],[1778254627341338604236,-33822749713130270,-9088797230,0],
  [803741355426592893186,-2658112826552234,0,0],[139041358395595151322,-1150636154309938,
  -208720013,0],[56252013686769786233,-74684673060623,-1075317337,-124144],[1107559048584972183,
  -22095738867980,-1506751475,-144717],[-23309089696,0,-1456818106,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_2 : posRW 19 7 102 1000000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨1000000000000000000000,[-64,55,9,51,10,64,-64],[[26479416394050288344162,0,0,0],
  [237814028390384023533,97624268642436001,-166053969,-61618272],[-648529959067567596368,
  -1616244650682510,-525087230,0],[-19423459616502129615,2424902737032627,26745312,0],
  [-50982030375977551745,-62677437296985,26745312,-170335],[-2757583353641580390,83932964345246,
  -133852807,0],[-4759779005162732649,-3849961695419,-2495173575,-22917],[55923021625764296,
  1862458872206,26745312,-28826],[],[0,0,-1645702,0]],0⟩,26745312,0,[],[],[]⟩
private theorem p0_3 : posRW 19 7 102 1000000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨100000000000000000000000,[-4,-2,3,-4,4,-3,-4],[[-47739457355927597768709,0,0,0],
  [-2053772741519801764755,-1688189764129061815,-136829692413,-381903975],
  [-5755421370626958211918,758478489911565,0,-17316437],[-407388512985073625503,27460601996709201,
  -49578232313,-28434202],[-466412776614254906467,-37504093428811,-336000502445,0],
  [55645394452442838766,717938990855697,-11700197900,-162481],[47327803670620246213,
  -11563976211914,0,0],[-119700277198315132,16014313654815,-1674218775,-95748],[0,0,-1699540172,
  0]],0⟩,0,0,[],[],[]⟩
private theorem p0_4 : posRW 19 7 102 1000000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨10000000000000000000000,[4,4,2,1,-1,-4,-4],[[3410422124382688551843,0,0,0],
  [-5793341379074851452868,4679742467358410,-1058814677037,0],[-165035460470694696533,
  -4227980562358438,-10842937715,-5394581],[-4482658501405605935,-370488403124388,0,0],
  [6196570195556291982,-119304623000216,0,0],[2700214964221803040,32224958053605,-1290029230,
  -127637],[-62641189676425396,30212932977253,-175788696,-144700],[44807422755474926,
  -120134601364,-100880580,-118474],[0,0,-3113864,0],[0,0,-7087064,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_5 : posRW 19 7 102 1000000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨1000000000000000000000,[32,4,10,7,3,12,-32],[[6275843055895019706669,0,0,0],
  [-1023862837709064888164,2556133917086471,0,0],[-70918352074031372832,4872423861534017,0,
  -2254456],[-64484195149330322548,64555171737283,-177946009,0],[-6036167414421638682,
  147233273033412,-123006151,-1503],[-5081930234221043138,1417380872908,-1604164402,0],
  [-162590889931103812,5148450707387,0,-8864],[-80682158066721361,-80481836859,-22853309,-5235],
  [-16607480,0,-830374,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_6 : posRW 19 7 102 1000000000 w0 c0_6 = true := by decide +kernel
private def c0_7 : C3Cert :=
  ⟨⟨100000000000000000000,[-1,-1,1,0,1,1,1],[[43945048230645795675,0,0,0],[11430272793508881156,
  -236877382106945,0,-64493],[-989463696416829941,35002544495683,0,-44144],[226998288632916802,
  1331808752016,0,0],[-57627260587164703,-447072413470,-9330481,0],[-11549726951956877,
  152215774115,-17507834,0],[7174667183420558,-57072057850,0,0],[-333471577072712,12220510204,
  -803851,-44],[0,0,-264906,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_7 : posRW 19 7 102 1000000000 w0 c0_7 = true := by decide +kernel
private def c0_8 : C3Cert :=
  ⟨⟨100000000000000000000,[1,0,-1,0,1,1,1],[[23307795876771605938,0,0,0],[11714050788389591076,
  39576508577895,54633,0],[1463681470760745504,-32940976445353,54633,0],[-596518888029884695,
  1642489886753,-6424010,-3194],[26329536968586443,2068262841481,-22975922,-413],
  [10078288845695708,-288293834675,-2184573,-12],[-885431566063671,-36576717471,54633,0],
  [166022807761995,15639648351,54633,-57],[0,0,-124021,0]],0⟩,54633,0,[],[],[]⟩
private theorem p0_8 : posRW 19 7 102 1000000000 w0 c0_8 = true := by decide +kernel
private def c0_9 : C3Cert :=
  ⟨⟨100000000000000000000000,[-1,1,0,0,1,-1,1],[[20644954977844052214552,0,0,0],
  [-1426167873744429659205,-125360243827880727,-376126464398,0],[-497159813270680082358,
  -61745157831695935,0,-26774382],[-14477397849816668739,3099638740373861,-170570194029,-3550412],
  [-2651303392834652388,-3339505726635,-35551038764,0],[49855785785058995851,68166600834900,0,0],
  [3542777042498857665,6100871196580,-1085749037,-44538],[731538264654683611,1762104741657,
  -850764275,-6823],[0,0,-126280361,0],[0,0,-53612471,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_9 : posRW 19 7 102 1000000000 w0 c0_9 = true := by decide +kernel
private def c0_10 : C3Cert :=
  ⟨⟨10000000000000000000000,[1,0,0,0,0,0,0],[[378734798214840181426,0,0,0],
  [-157159861541517932708,437739878257442,0,0],[47782146433212251878,293388335250923,0,-2670418],
  [-12207496082688362790,-133694953902705,-2540121395,0],[2681412952173707833,37314307366776,0,0],
  [-506951042247708901,-7885336649829,-1024296998,0],[62343599905164339,1131838072593,-30409476,
  -6865],[-9867697446285024,-78073818785,-46870313,-4688],[0,0,-2897634,0],[0,0,-2393446,0]],0⟩,0,
  0,[],[],[]⟩
private theorem p0_10 : posRW 19 7 102 1000000000 w0 c0_10 = true := by decide +kernel
private def c0_11 : C3Cert :=
  ⟨⟨100000000000000000000000,[-1,0,0,0,0,0,0],[[-3787347979025994502772,0,0,0],
  [1571598593068334793893,-4375252184139547,-249409995297,0],[-477821461239427011588,
  -2931723457620345,0,-3618357],[122074961328560574807,1339101895370402,0,0],
  [-26814126977840119089,-370989970746151,-5379250551,0],[5069512470274074428,81006317824816,0,
  -11774],[-623433863024433372,-9165401024840,-272435029,0],[98679091165729970,2933716772231,
  -24382860,-1982],[0,0,-13349578,0],[0,0,-3230459,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_11 : posRW 19 7 102 1000000000 w0 c0_11 = true := by decide +kernel
private def c0_12 : C3Cert :=
  ⟨⟨100000000000000000000,[0,1,0,0,0,0,0],[[12336603287144222990,0,0,0],[-3988689198466474331,
  29695451489538,-1046983835,-40132],[676188516751716079,-18538248335783,0,-14332],
  [-8978101850996925,3796694255361,-42755428,-1020],[-34289927348275429,-246075825734,0,0],
  [12413836521795785,-73837131955,-3747420,0],[-2119992031429073,30592919974,-2331078,-85],
  [245764322274141,4483965751,-327577,-55],[],[0,0,-28238,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_12 : posRW 19 7 102 1000000000 w0 c0_12 = true := by decide +kernel
private def c0_13 : C3Cert :=
  ⟨⟨1000000000000000000000,[0,-1,0,0,0,0,0],[[-123366032730288974255,0,0,0],[39886891028709509970,
  -296863308139408,0,-994924],[-6761885228296035439,185473674371480,-1693561289,-223904],
  [89781086861649410,-37875878069201,0,-9013],[342899385444811207,2551827309657,0,0],
  [-124138275469061030,829442530569,-180302510,0],[21200009100736865,-214857617150,0,0],
  [-2457553104713527,46231655855,-10890677,-15],[0,0,-412078,0],[0,0,-346948,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_13 : posRW 19 7 102 1000000000 w0 c0_13 = true := by decide +kernel
private def c0_14 : C3Cert :=
  ⟨⟨10000000000000000000,[0,0,1,0,0,0,0],[[2027427581201303947,0,0,0],[-370783228635201408,
  -11899160812037,-133630060,-3733],[-41065685223754006,2764672160889,0,-2953],[28519458966359851,
  41624810674,0,0],[-3230922692016164,-99736755786,-1896780,0],[-967659029893674,11467668344,
  -879074,0],[359349940909302,2656080357,0,-10],[-22553231789035,994544157,-43934,-8],[0,0,-21058,
  0]],0⟩,0,0,[],[],[]⟩
private theorem p0_14 : posRW 19 7 102 1000000000 w0 c0_14 = true := by decide +kernel
private def c0_15 : C3Cert :=
  ⟨⟨1000000000000000000000,[0,0,-1,0,0,0,0],[[-202742757922965666154,0,0,0],[37078321668467744212,
  1190072423638134,0,0],[4106568690344023222,-276310313895306,0,-181215],[-2851945811016654193,
  -4005866361590,-807352169,-23568],[323092417823087666,10130322657170,0,0],[96766055622449207,
  -990130170008,-62440838,0],[-35934839086068661,-108971223534,-22624017,0],[2255475853577306,
  57183163691,-1096753,-86],[0,0,-437694,0],[0,0,-322443,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_15 : posRW 19 7 102 1000000000 w0 c0_15 = true := by decide +kernel
private def c0_16 : C3Cert :=
  ⟨⟨100000000000000000000000,[0,0,0,1,0,0,0],[[23807049266903447818152,0,0,0],
  [-309697347631011571190,168755004474585106,0,-198602287],[-1318556294919670254382,
  -3770448364010572,-596790360673,-91009322],[35107850640602754814,-6227992279399828,-38035239494,
  0],[72578886990136140798,216248780403477,0,-210736],[-3138902950257441375,176475800384117,
  -46718443117,0],[-4181532345649755847,-3439706845929,-3568601713,-28005],[39319873800113617,
  3683787597254,-2852703508,0],[],[0,0,-138543604,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_16 : posRW 19 7 102 1000000000 w0 c0_16 = true := by decide +kernel
private def c0_17 : C3Cert :=
  ⟨⟨100000000000000000000,[0,0,0,-1,0,0,0],[[-23807049249821145981,0,0,0],[309697335743222822,
  -168743917406956,-269451125,-3234],[1318556249648964374,3781518962769,0,0],[-35107838920360503,
  6239044280573,0,-3076],[-72578873120147714,-205196804376,-16962992,0],[3138913726189962,
  -165423515507,-577727,0],[4181543003220800,14492063322,0,-92],[-39309029440846,7368528584,
  -35228,-86],[0,0,-74620,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_17 : posRW 19 7 102 1000000000 w0 c0_17 = true := by decide +kernel
private def c0_18 : C3Cert :=
  ⟨⟨1000000000000000000000,[0,0,0,0,1,0,0],[[214772366916599911495,0,0,0],[34481229171576879417,
  -1184930944514726,671187,0],[-6085706638555209498,-214470549959196,671187,0],
  [-2943696045756183900,17970548491990,-1012955003,-25327],[-157556127735831893,9416419732307,
  -160497220,-3369],[140005750555637128,349593329255,671187,0],[35642768604982203,-145941728559,
  671187,0],[1426995702876959,75420369700,671187,-134],[0,0,-1739794,0]],0⟩,671187,0,[],[],[]⟩
private theorem p0_18 : posRW 19 7 102 1000000000 w0 c0_18 = true := by decide +kernel
private def c0_19 : C3Cert :=
  ⟨⟨100000000000000000000,[0,0,0,0,-1,0,0],[[-21477236673859909913,0,0,0],[-3448122999742695108,
  118506362865559,-955596431,0],[608570678740943367,21460385847074,0,-62811],[294369609122098138,
  -1783752813472,0,0],[15755626015046780,-928336913471,0,0],[-14000562243184734,-21655425766,
  -20323563,0],[-3564263688078346,27898153031,-1628555,-126],[-142686630341151,5762009034,
  -1051224,-123],[0,0,-31520,0],[0,0,-46806,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_19 : posRW 19 7 102 1000000000 w0 c0_19 = true := by decide +kernel
private def c0_20 : C3Cert :=
  ⟨⟨1000000000000000000000,[0,0,0,0,0,1,0],[[138495120111391783064,0,0,0],[42934473013953007126,
  334349721239776,0,-186309],[6353650048978793801,160145482360144,0,-463036],[-308375541788454718,
  27069559448536,0,0],[-456232911893777876,330418664380,0,0],[-134506223750784010,-868508519194,
  -206395057,0],[-21007943752290546,-119738977906,-13815638,0],[-1739722543447245,70405273502,
  -7957612,-216],[],[0,0,-423351,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_20 : posRW 19 7 102 1000000000 w0 c0_20 = true := by decide +kernel
private def c0_21 : C3Cert :=
  ⟨⟨1000000000000000000000000,[0,0,0,0,0,-1,0],[[-138495119991231218429208,0,0,0],
  [-42934473662508000899936,-334267122135622646,-7392387095634,-106083674],
  [-6353650206109027163016,-160062740771470129,-2574741298855,-197761207],[308375616531071789633,
  -26987014978221082,-301326367528,0],[456233017373299502160,-247851561308532,0,0],
  [134506302280654923663,951075684047929,-57811195759,-1244797],[21008024353947819352,
  202306220465812,0,-191395],[1739803815870188733,12161838983341,-4723474675,-86593],[0,0,
  -407799865,0],[0,0,-286771694,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_21 : posRW 19 7 102 1000000000 w0 c0_21 = true := by decide +kernel
private def c0_22 : C3Cert :=
  ⟨⟨10000000000000000000000,[0,0,0,0,0,0,1],[[446797499538910187359,0,0,0],[183624702672645293741,
  125392395505115,0,0],[54840880467273460365,-280728412085842,0,-1433614],[13595780046974720904,
  -111996511794075,0,0],[2858507865332273098,-28857935506970,0,0],[492124528966922534,
  -5451879861073,-488138870,0],[62113793746558201,-641245536356,-11899497,0],[7042916671314228,
  13686460564,-28346732,-803],[0,0,-1444317,0],[0,0,-1727399,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_22 : posRW 19 7 102 1000000000 w0 c0_22 = true := by decide +kernel
private def c0_23 : C3Cert :=
  ⟨⟨1000000000000000000000000,[0,0,0,0,0,0,-1],[[-44679749936279816051330,0,0,0],
  [-18362470249810682188051,-12527589908087771,0,0],[-5484088054863842710218,28084566350137510,
  -250881207197,-4351933],[-1359578005570949627039,11211348862058908,-179673013116,-2490054],
  [-285850772699309613777,2897490392833237,-35481981478,-640328],[-49212441360026728532,
  556884301657147,-9190261308,-129029],[-6211367852433795939,75821016996082,-988075306,-19181],
  [-704280178193411475,10327834875130,-179212602,-3627]],0⟩,0,0,[],[],[]⟩
private theorem p0_23 : posRW 19 7 102 1000000000 w0 c0_23 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7,c0_8,c0_9,c0_10,c0_11,c0_12,c0_13,c0_14,c0_15,c0_16,
  c0_17,c0_18,c0_19,c0_20,c0_21,c0_22,c0_23]
private theorem p0 : ∀ c ∈ l0, posRW 19 7 102 1000000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, p0_8, p0_9, p0_10, p0_11, p0_12, p0_13, p0_14,
     p0_15, p0_16, p0_17, p0_18, p0_19, p0_20, p0_21, p0_22, p0_23, fun _ h => nomatch h⟩
set_option maxHeartbeats 40000000 in
private theorem n0_70 : npW 19 7 70 (l0.map (cutW 19 7 102 70))
    [(25915267, 25915268), (84411674, 84411678), (138726297, 138726304), (162900008, 162900014), (146954683, 146954689), (94766925, 94766929), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals decide +kernel
private theorem x0_70 : ¬ Excess G 19 7 70 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_70
set_option maxHeartbeats 40000000 in
private theorem n0_72 : npW 19 7 72 (l0.map (cutW 19 7 102 72))
    [(25915267, 25915268), (84411674, 84411678), (138726298, 138726305), (162900008, 162900014), (146954683, 146954689), (94766926, 94766930), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals decide +kernel
private theorem x0_72 : ¬ Excess G 19 7 72 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_72
set_option maxHeartbeats 40000000 in
private theorem n0_74 : npW 19 7 74 (l0.map (cutW 19 7 102 74))
    [(25915267, 25915268), (84411674, 84411678), (138726298, 138726305), (162900009, 162900015), (146954683, 146954690), (94766926, 94766930), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals decide +kernel
private theorem x0_74 : ¬ Excess G 19 7 74 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_74
set_option maxHeartbeats 40000000 in
private theorem n0_76 : npW 19 7 76 (l0.map (cutW 19 7 102 76))
    [(25915267, 25915268), (84411674, 84411679), (138726298, 138726306), (162900009, 162900016), (146954684, 146954690), (94766926, 94766930), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_76 : ¬ Excess G 19 7 76 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_76
set_option maxHeartbeats 40000000 in
private theorem n0_78 : npW 19 7 78 (l0.map (cutW 19 7 102 78))
    [(25915267, 25915268), (84411674, 84411679), (138726298, 138726306), (162900009, 162900016), (146954684, 146954691), (94766926, 94766931), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_78 : ¬ Excess G 19 7 78 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_78
set_option maxHeartbeats 40000000 in
private theorem n0_80 : npW 19 7 80 (l0.map (cutW 19 7 102 80))
    [(25915267, 25915268), (84411674, 84411679), (138726299, 138726307), (162900010, 162900017), (146954684, 146954692), (94766926, 94766931), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_80 : ¬ Excess G 19 7 80 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_80
set_option maxHeartbeats 40000000 in
private theorem n0_82 : npW 19 7 82 (l0.map (cutW 19 7 102 82))
    [(25915268, 25915268), (84411675, 84411680), (138726299, 138726308), (162900010, 162900018), (146954685, 146954692), (94766927, 94766931), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 1 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_82 : ¬ Excess G 19 7 82 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_82
set_option maxHeartbeats 40000000 in
private theorem n0_84 : npW 19 7 84 (l0.map (cutW 19 7 102 84))
    [(25915268, 25915268), (84411675, 84411680), (138726299, 138726308), (162900011, 162900018), (146954685, 146954693), (94766927, 94766932), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 1 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_84 : ¬ Excess G 19 7 84 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_84
set_option maxHeartbeats 40000000 in
private theorem n0_86 : npW 19 7 86 (l0.map (cutW 19 7 102 86))
    [(25915268, 25915268), (84411675, 84411680), (138726300, 138726309), (162900011, 162900019), (146954685, 146954693), (94766927, 94766932), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 1 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_86 : ¬ Excess G 19 7 86 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_86
set_option maxHeartbeats 40000000 in
private theorem n0_88 : npW 19 7 88 (l0.map (cutW 19 7 102 88))
    [(25915268, 25915268), (84411675, 84411681), (138726300, 138726309), (162900011, 162900019), (146954686, 146954694), (94766927, 94766933), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 1 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_88 : ¬ Excess G 19 7 88 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_88
set_option maxHeartbeats 40000000 in
private theorem n0_90 : npW 19 7 90 (l0.map (cutW 19 7 102 90))
    [(25915268, 25915269), (84411675, 84411681), (138726300, 138726310), (162900012, 162900020), (146954686, 146954694), (94766928, 94766933), (30571121, 30571121)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_90 : ¬ Excess G 19 7 90 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_90
set_option maxHeartbeats 40000000 in
private theorem n0_92 : npW 19 7 92 (l0.map (cutW 19 7 102 92))
    [(25915268, 25915269), (84411675, 84411681), (138726301, 138726310), (162900012, 162900021), (146954686, 146954695), (94766928, 94766933), (30571122, 30571122)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_92 : ¬ Excess G 19 7 92 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_92
set_option maxHeartbeats 40000000 in
private theorem n0_94 : npW 19 7 94 (l0.map (cutW 19 7 102 94))
    [(25915268, 25915269), (84411676, 84411682), (138726301, 138726311), (162900012, 162900021), (146954686, 146954695), (94766928, 94766934), (30571122, 30571122)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_94 : ¬ Excess G 19 7 94 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_94
set_option maxHeartbeats 40000000 in
private theorem n0_96 : npW 19 7 96 (l0.map (cutW 19 7 102 96))
    [(25915268, 25915269), (84411676, 84411682), (138726301, 138726312), (162900013, 162900022), (146954687, 146954696), (94766928, 94766934), (30571122, 30571122)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_96 : ¬ Excess G 19 7 96 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_96
set_option maxHeartbeats 40000000 in
private theorem n0_98 : npW 19 7 98 (l0.map (cutW 19 7 102 98))
    [(25915268, 25915269), (84411676, 84411683), (138726302, 138726312), (162900013, 162900023), (146954687, 146954696), (94766928, 94766935), (30571122, 30571122)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 8 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_98 : ¬ Excess G 19 7 98 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_98
set_option maxHeartbeats 40000000 in
private theorem n0_100 : npW 19 7 100 (l0.map (cutW 19 7 102 100))
    [(25915268, 25915269), (84411676, 84411683), (138726302, 138726313), (162900014, 162900023), (146954687, 146954697), (94766929, 94766935), (30571122, 30571122)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 8 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_100 : ¬ Excess G 19 7 100 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_100
set_option maxHeartbeats 40000000 in
private theorem n0_102 : npW 19 7 102 (l0.map (cutW 19 7 102 102))
    [(25915268, 25915269), (84411676, 84411683), (138726302, 138726313), (162900014, 162900024), (146954688, 146954697), (94766929, 94766935), (30571122, 30571122)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 8 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_102 : ¬ Excess G 19 7 102 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_102
private theorem r0_0 : rangeW 19 7 102 1000000000 w0 l0
    [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38] = true := by decide +kernel
private theorem r0_1 : rangeW 19 7 102 1000000000 w0 l0
    [40,42,44,46,48,50,52,54,56,58] = true := by decide +kernel
private theorem r0_2 : rangeW 19 7 102 1000000000 w0 l0
    [60,62,64] = true := by decide +kernel
private theorem r0_3 : rangeW 19 7 102 1000000000 w0 l0
    [66] = true := by decide +kernel
private theorem r0_4 : rangeW 19 7 102 1000000000 w0 l0
    [68] = true := by decide +kernel

/-- `n(19, 15) ≥ M(19, 7) + 104 = 684246022`. -/
theorem lower_19_15 : Cage.LowerBound 19 15 684246022 := by
  refine lower_of_no_excess_odd 19 7 104 684246022 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun e he ev m G _ h => ?_
  interval_cases e
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_1 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_2 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_2 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_2 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_3 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_4 (by decide) h
  · exact absurd ev (by decide)
  · exact x0_70 h
  · exact absurd ev (by decide)
  · exact x0_72 h
  · exact absurd ev (by decide)
  · exact x0_74 h
  · exact absurd ev (by decide)
  · exact x0_76 h
  · exact absurd ev (by decide)
  · exact x0_78 h
  · exact absurd ev (by decide)
  · exact x0_80 h
  · exact absurd ev (by decide)
  · exact x0_82 h
  · exact absurd ev (by decide)
  · exact x0_84 h
  · exact absurd ev (by decide)
  · exact x0_86 h
  · exact absurd ev (by decide)
  · exact x0_88 h
  · exact absurd ev (by decide)
  · exact x0_90 h
  · exact absurd ev (by decide)
  · exact x0_92 h
  · exact absurd ev (by decide)
  · exact x0_94 h
  · exact absurd ev (by decide)
  · exact x0_96 h
  · exact absurd ev (by decide)
  · exact x0_98 h
  · exact absurd ev (by decide)
  · exact x0_100 h
  · exact absurd ev (by decide)
  · exact x0_102 h
  · exact absurd ev (by decide)

end LeapsInBounds.Proofs.CageWalk
