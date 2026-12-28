module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(17, 15) ≥ M(17, 7) + 90 = 304226940`

Every even excess from the Moore order `M(17, 7) = 304226850` up to the bound is excluded by window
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
  [(-7436870426,-7435045112),(-5804458226,-5798497045),(-3294544665,-3284958735),(-251932948,
  -241375939),(2861180455,2869714886),(5545737403,5550534483),(7359573137,7360942733)]
private def c0_0 : C3Cert :=
  ⟨⟨10000000000000000000000,[-97,108,26,102,25,128,-128],[[564323204282648940665910,0,0,0],
  [-911907998010107523201,2889743489500372598,-119161299671,-4361372631],
  [-13922745069499489496862,-18919267866976270,2628280135,0],[-848999394559136995205,
  81349986603561671,7167463858,0],[-1231565512969601365445,-938187018223955,7167463861,-3849686],
  [-101891473877973447583,3153811391296302,1522344155,-4304481],[-125280533071727424539,
  -102662145995750,-144086594699,0],[1106422421325038580,77586527348836,7167463860,-551428],[],[0,
  0,-26671614,0]],0⟩,7167463861,0,[],[],[]⟩
private theorem p0_0 : posRW 17 7 88 1000000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨100000000000000000000,[-752,-3278,-2099,-3267,-1689,-4096,4096],[[-237835874310282409676508,0,
  0,0],[7727371456591234774987,-535301849109739501,-2923146419,-684946161],
  [3716347234721683145430,-46624887302988646,0,0],[713296576740763118602,-19118056183582941,0,0],
  [324011265900891491045,-1712415491530539,0,-20029],[61278993850194196739,-732309855348224,
  -38882706,0],[25183965451934042664,-52391157372358,0,-207324],[535715256530000986,
  -15840601536064,-1735302056,-223885],[0,0,-1585429779,0],[0,0,-75778,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_1 : posRW 17 7 88 1000000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨10000000000000000000000,[24,17,16,19,11,24,-24],[[153619614990348293725421,0,0,0],
  [-7915397165080752411742,221808739195916124,1,-480338958],[-1515613759755166605601,
  57713319850847256,-13977286683,-23615157],[-615022126059906175863,5670701833051503,-15375549041,
  0],[-132402179127135658904,2002506520404232,0,-147889],[-55535990189589664177,225113158497922,
  -36136624873,0],[-9819875436847635886,72394439557129,-9861414578,-163139],[-793631419071012218,
  3521234966478,-938278876,-63385],[],[0,0,-5124862,0]],0⟩,1,0,[],[],[]⟩
private theorem p0_2 : posRW 17 7 88 1000000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨100000000000000000000000,[-4,-2,3,-4,4,-3,-4],[[-48451917904224376451355,0,0,0],
  [-2322299710855120584998,-2691687088999949674,-451530163952,-1305295011],
  [-6526727763016619020599,5384353435506448,-29807079942,-178916847],[-487009194919756979228,
  49358856319675971,-122663233474,-118812581],[-582353546110953516081,-167197142705928,
  -973999070833,0],[77107438850980194315,1462531556732476,-39780427167,-6565503],
  [67195468434951356988,-28095873610363,0,-5851146],[-223302057281659136,35269333833738,
  -7553665296,-5949736],[-121307738960,0,-6065386948,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_3 : posRW 17 7 88 1000000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨100000000000000000000,[32,14,9,-4,-10,-32,-32],[[-424422451647530808905,0,0,0],
  [-391411073471846820292,-1783733256195923,-146012208615,0],[-6037652747084627557,
  -183223441967557,0,0],[-2394179675086143912,-52718230403572,0,-189418],[642242459256102805,
  -4068291106948,-57496861,0],[95305499273810906,2273793773077,0,0],[72492978976376822,
  4169177908028,-66208,-12028],[-114803754608015,-58293037115,-10256792,-7673],[-9505608,0,
  -4752804,0],[-12804,0,-6402,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_4 : posRW 17 7 88 1000000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨100000000000000000000,[-6,-6,6,1,5,6,-6],[[211325657611579330537,0,0,0],[45126796803089993684,
  -1830690575841990,-1068110583,0],[-14955107065073734242,446248550413928,14064054,-1076303],
  [45899189161278398,23495061659178,14064054,0],[-761800458887508950,52643129071,-310763384,
  -10258],[-193708898743854554,3465053725063,-348996689,0],[39568798499119009,-556208227230,
  14064054,0],[-4434324337715641,144890064204,-14908353,-1623],[-86876680,0,-4343834,0]],0⟩,
  14064054,0,[],[],[]⟩
private theorem p0_5 : posRW 17 7 88 1000000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨10000000000000000000000,[1,1,0,0,1,-1,-1],[[1910962580775982021520,0,0,0],
  [-880513771719697791901,-18986846957604964,-28143463944,0],[-72644411106410688408,
  -8470894808394845,0,-9239126],[-62902651408363295606,494550356323043,-66869585408,-1055573],
  [-598431475116528436,251349507086117,-6354167293,0],[4025613418177020893,3635932230560,0,0],
  [502900146106346847,9081366156675,-246648167,-52869],[58239544518661295,115115075834,-289847076,
  -13447],[-366631430,0,-36663143,0],[-149601110,0,-14960111,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_6 : posRW 17 7 88 1000000000 w0 c0_6 = true := by decide +kernel
private def c0_7 : C3Cert :=
  ⟨⟨10000000000000000000000,[1,-1,0,-1,0,-1,1],[[-4161219975115746672010,0,0,0],
  [30747072122579494570,-36154806391539004,0,-39878493],[117075917859813650438,1153877419820820,0,
  -5629152],[2429071800947612701,-498079866581316,0,0],[8065749938963824725,19712531185586,
  -4723971136,0],[571298092591981330,-27500302647476,-2143041688,0],[1370447537799750386,
  900850883737,0,0],[-22171605623395087,-376923713050,-179778005,-2241],[0,0,-99159602,0]],0⟩,0,0,
  [],[],[]⟩
private theorem p0_7 : posRW 17 7 88 1000000000 w0 c0_7 = true := by decide +kernel
private def c0_8 : C3Cert :=
  ⟨⟨1000000000000000000,[2,1,0,-2,0,2,-2],[[-85160420887542097,0,0,0],[-17096025272352149,
  -3704256776093,-3569774,-1241],[49499339331787152,556964734383,0,-100],[-7964009969845450,
  379840749962,-1297291,-270],[-3470400724596316,13285004026,-107444,-26],[-375327186382154,
  -12774786308,-250927,0],[28995908511367,1434846958,-88523,-18],[-7765780866925,548652223,0,
  -17]],0⟩,0,0,[],[],[]⟩
private theorem p0_8 : posRW 17 7 88 1000000000 w0 c0_8 = true := by decide +kernel
private def c0_9 : C3Cert :=
  ⟨⟨10000000000000000000,[-1,0,1,-1,-1,0,1],[[-2417996977615672458,0,0,0],[-353347925579749685,
  -27470245538800,-47286372,0],[179244025256942336,7981183458970,298151,-15763],
  [95293759243795783,898813000908,298151,0],[-11095326839235386,-533797863349,-22776067,0],
  [-1387094441295188,-8652414695,-664360,0],[598162255499956,10365161544,298151,-125],
  [-35515867924134,4554660901,-85662,-83],[-745176,0,-124196,0]],0⟩,298151,0,[],[],[]⟩
private theorem p0_9 : posRW 17 7 88 1000000000 w0 c0_9 = true := by decide +kernel
private def c0_10 : C3Cert :=
  ⟨⟨10000000000000000000000,[1,0,0,0,0,0,0],[[382234953931727002816,0,0,0],
  [-167208616241386676902,698684457114411,0,0],[53803644936010498024,505023477789978,0,-9982715],
  [-14571011799885819194,-243610478668850,-7262595654,0],[3392667858505656542,72098700849207,0,0],
  [-682489968372442877,-16192871795179,-3053283510,0],[88699134216756861,2467111977110,-100333725,
  -33234],[-15011647264059044,-186963388104,-155500252,-22062],[0,0,-10728107,0],[0,0,-8851507,
  0]],0⟩,0,0,[],[],[]⟩
private theorem p0_10 : posRW 17 7 88 1000000000 w0 c0_10 = true := by decide +kernel
private def c0_11 : C3Cert :=
  ⟨⟨1000000000000000000000,[-1,0,0,0,0,0,0],[[-38223495318529216328,0,0,0],[16720861148807406701,
  -69819063291779,-6245367508,0],[-5380364419347929766,-50452841080601,0,-142545],
  [1457101190326900660,24410492532935,0,0],[-339266725659274870,-7160450072796,-159741149,0],
  [68249044216772945,1668711702361,0,-556],[-8869863634944667,-197286212438,-9222477,0],
  [1501213965829359,68121059723,-836802,-101],[0,0,-505832,0],[0,0,-125466,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_11 : posRW 17 7 88 1000000000 w0 c0_11 = true := by decide +kernel
private def c0_12 : C3Cert :=
  ⟨⟨1000000000000000000000,[0,1,0,0,0,0,0],[[123637845184655080871,0,0,0],[-42190096097362495272,
  477959412735827,-25698170202,-1490726],[7573625077511395528,-316074093013892,0,-473579],
  [-106079522853431306,68891315874358,-1162278360,-44012],[-431708686370451522,-4810166407237,0,
  0],[166343562195398344,-1457583553114,-95872470,0],[-30153886224573493,667131983426,-76222624,
  -4017],[3716346098760835,103152975888,-9981889,-2516],[],[0,0,-1022445,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_12 : posRW 17 7 88 1000000000 w0 c0_12 = true := by decide +kernel
private def c0_13 : C3Cert :=
  ⟨⟨10000000000000000000000,[0,-1,0,0,0,0,0],[[-1236378449299306216705,0,0,0],
  [421900940921925430005,-4777488205670545,247996166,-22036464],[-75736252109297728840,
  3162829654004326,-44034777281,-7532331],[1060796768355641383,-686824411178134,247996166,
  -376353],[4317089426326976795,50190041802568,247996166,0],[-1663433607033799659,16664293754866,
  -5017180307,0],[301540848950776708,-4582831419534,247996166,0],[-37161436406418341,
  1056944354594,-345392429,-737],[],[0,0,-12362658,0]],0⟩,247996166,0,[],[],[]⟩
private theorem p0_13 : posRW 17 7 88 1000000000 w0 c0_13 = true := by decide +kernel
private def c0_14 : C3Cert :=
  ⟨⟨100000000000000000000,[0,0,1,0,0,0,0],[[20192380720013077766,0,0,0],[-3907611479207773383,
  -189940088120432,-3280164103,-130331],[-458671815792150839,47009572603645,0,-116093],
  [338442751509153148,676203130630,0,0],[-41010344203397501,-1893131751483,-54649044,0],
  [-12810817071996240,239294365041,-27706935,0],[5106911509253027,57423677058,0,-455],
  [-339615887488438,22534846464,-1574698,-358],[0,0,-760214,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_14 : posRW 17 7 88 1000000000 w0 c0_14 = true := by decide +kernel
private def c0_15 : C3Cert :=
  ⟨⟨10000000000000000000000,[0,0,-1,0,0,0,0],[[-2019238067694049354538,0,0,0],
  [390761123030942366827,18997525453563595,0,0],[45867185554787492172,-4697422439339833,0,
  -6407950],[-33844273131350445201,-64084520635319,-22227248873,-971801],[4101037914969663580,
  192847029795592,0,0],[1281085282646310909,-20395374109937,-1775832805,0],[-510687507233234384,
  -2208278005293,-728666192,0],[33965167342402651,1280599636946,-28565378,-4197],[0,0,-16012058,
  0],[0,0,-11884145,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_15 : posRW 17 7 88 1000000000 w0 c0_15 = true := by decide +kernel
private def c0_16 : C3Cert :=
  ⟨⟨10000000000000000000000,[0,0,0,1,0,0,0],[[2366651384210145611416,0,0,0],
  [-34366851879718149263,26844300776250056,0,-71601632],[-147416734998802357391,-671684429437380,
  -152518156000,-31683820],[4389678608474849359,-1113948437118155,-10910239778,0],
  [9115069624312377626,43507877279803,0,-97677],[-445677594968042545,35590797976098,-13388561706,
  0],[-593627363364828910,-785636158717,-1155181889,-13313],[6200128106667498,824593367461,
  -918096032,0],[],[0,0,-49940169,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_16 : posRW 17 7 88 1000000000 w0 c0_16 = true := by decide +kernel
private def c0_17 : C3Cert :=
  ⟨⟨10000000000000000000,[0,0,0,-1,0,0,0],[[-2366651380267358815,0,0,0],[34366849416672962,
  -26841796342310,-68962328,-1326],[147416725185066974,674180740191,0,0],[-4389675961495447,
  1116439498805,0,-1251],[-9115066449191328,-41016710805,-4910550,0],[445680007382053,
  -33099573615,-188685,0],[593629743875836,3276899252,0,-42],[-6197695757553,1666651302,-12734,
  -39],[0,0,-27144,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_17 : posRW 17 7 88 1000000000 w0 c0_17 = true := by decide +kernel
private def c0_18 : C3Cert :=
  ⟨⟨100000000000000000000,[0,0,0,0,1,0,0],[[21439231619998650787,0,0,0],[3614166604450067105,
  -188928347886867,191381,0],[-692201446867576273,-35903487776522,191381,0],[-349364921856509629,
  3291530970351,-275876681,-10488],[-18818097006158664,1785953605218,-45760328,-1413],
  [18952446414837168,68417630730,191381,0],[5057619474739255,-30608575145,191381,0],
  [208527069836812,16891902359,191381,-65],[0,0,-623729,0]],0⟩,191381,0,[],[],[]⟩
private theorem p0_18 : posRW 17 7 88 1000000000 w0 c0_18 = true := by decide +kernel
private def c0_19 : C3Cert :=
  ⟨⟨100000000000000000000,[0,0,0,0,-1,0,0],[[-21439231581921280482,0,0,0],[-3614166774074413942,
  188957975617898,-2322646684,0],[692201481635546580,35933238553434,0,-227504],
  [349364932330434485,-3261770448649,0,0],[18818127730033477,-1756210447579,0,0],
  [-18952416798765104,-38673130136,-58540324,0],[-5057588916155555,60353404780,-5197229,-568],
  [-208497147366040,12852893064,-3366435,-556],[0,0,-109016,0],[0,0,-166534,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_19 : posRW 17 7 88 1000000000 w0 c0_19 = true := by decide +kernel
private def c0_20 : C3Cert :=
  ⟨⟨1000000000000000000000,[0,0,0,0,0,1,0],[[139599954187136336899,0,0,0],[45556649050974161171,
  540216004274478,0,-706236],[7068618203413820701,270540523346370,0,-1614812],
  [-399730693248580146,48090574709214,0,0],[-583942929178965427,531244039350,0,0],
  [-181048350558514086,-1743412034984,-584861966,0],[-29827895660113661,-246052472521,-43623695,
  0],[-2571819026457822,157731533530,-24487144,-1028],[],[0,0,-1464368,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_20 : posRW 17 7 88 1000000000 w0 c0_20 = true := by decide +kernel
private def c0_21 : C3Cert :=
  ⟨⟨1000000000000000000000000,[0,0,0,0,0,-1,0],[[-139599953945912785535493,0,0,0],
  [-45556650376034739631624,-540031540513677980,-17791221239530,-346944816],
  [-7068618536012035253280,-270355949619453817,-6514277052581,-701028987],[399730862618342900301,
  -47906267497316652,-809488765523,0],[583943169790693535593,-346971020351740,2,0],
  [181048525458518493846,1927702244963922,-161830248453,-5655744],[29828075964688270866,
  430342600991274,0,-929455],[2572001146772726106,26557780856621,-15274200004,-437566],[0,0,
  -1458215969,0],[0,0,-1042101707,0]],0⟩,2,0,[],[],[]⟩
private theorem p0_21 : posRW 17 7 88 1000000000 w0 c0_21 = true := by decide +kernel
private def c0_22 : C3Cert :=
  ⟨⟨1000000000000000000000,[0,0,0,0,0,0,1],[[45557444423408677624,0,0,0],[19725438400525595870,
  16932820782102,0,0],[6227797952418572846,-48138699841140,0,-508043],[1633165676117531483,
  -20181381944856,0,0],[363163133390225992,-5488228826367,0,0],[66105952782039188,-1094153056432,
  -137086392,0],[8830013197752838,-135607248606,-3856445,0],[1048229455962949,2852882945,-8977175,
  -381],[0,0,-519966,0],[0,0,-617505,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_22 : posRW 17 7 88 1000000000 w0 c0_22 = true := by decide +kernel
private def c0_23 : C3Cert :=
  ⟨⟨100000000000000000000000,[0,0,0,0,0,0,-1],[[-4555744438341187612148,0,0,0],
  [-1972543836059033154950,-1690705476091517,0,0],[-622779797149976849177,4816448567853201,
  -67062554661,-1715384],[-163316567830329470895,2020713053639936,-47862425998,-999567],
  [-36316310246921134923,551396963443205,-10240766260,-272940],[-6610592732423305519,
  111989501008720,-2740324079,-57298],[-882998779524955440,16134905432345,-318032088,-8398],
  [-104820413890015770,2288897548081,-59113742,-1021]],0⟩,0,0,[],[],[]⟩
private theorem p0_23 : posRW 17 7 88 1000000000 w0 c0_23 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7,c0_8,c0_9,c0_10,c0_11,c0_12,c0_13,c0_14,c0_15,c0_16,
  c0_17,c0_18,c0_19,c0_20,c0_21,c0_22,c0_23]
private theorem p0 : ∀ c ∈ l0, posRW 17 7 88 1000000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, p0_8, p0_9, p0_10, p0_11, p0_12, p0_13, p0_14,
     p0_15, p0_16, p0_17, p0_18, p0_19, p0_20, p0_21, p0_22, p0_23, fun _ h => nomatch h⟩
set_option maxHeartbeats 40000000 in
private theorem n0_70 : npW 17 7 70 (l0.map (cutW 17 7 88 70))
    [(11628943, 11628944), (37613280, 37613285), (61430872, 61430879), (72000772, 72000779), (65222233, 65222239), (42471569, 42471573), (13859236, 13859236)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals decide +kernel
private theorem x0_70 : ¬ Excess G 17 7 70 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_70
set_option maxHeartbeats 40000000 in
private theorem n0_72 : npW 17 7 72 (l0.map (cutW 17 7 88 72))
    [(11628943, 11628944), (37613281, 37613285), (61430873, 61430880), (72000773, 72000779), (65222233, 65222239), (42471570, 42471574), (13859236, 13859236)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals decide +kernel
private theorem x0_72 : ¬ Excess G 17 7 72 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_72
set_option maxHeartbeats 40000000 in
private theorem n0_74 : npW 17 7 74 (l0.map (cutW 17 7 88 74))
    [(11628943, 11628944), (37613281, 37613285), (61430873, 61430881), (72000773, 72000780), (65222233, 65222240), (42471570, 42471574), (13859236, 13859236)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals decide +kernel
private theorem x0_74 : ¬ Excess G 17 7 74 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_74
set_option maxHeartbeats 40000000 in
private theorem n0_76 : npW 17 7 76 (l0.map (cutW 17 7 88 76))
    [(11628943, 11628944), (37613281, 37613286), (61430873, 61430881), (72000774, 72000781), (65222233, 65222240), (42471570, 42471575), (13859236, 13859236)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_76 : ¬ Excess G 17 7 76 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_76
set_option maxHeartbeats 40000000 in
private theorem n0_78 : npW 17 7 78 (l0.map (cutW 17 7 88 78))
    [(11628943, 11628944), (37613281, 37613286), (61430874, 61430882), (72000774, 72000781), (65222234, 65222241), (42471570, 42471575), (13859236, 13859236)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_78 : ¬ Excess G 17 7 78 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_78
set_option maxHeartbeats 40000000 in
private theorem n0_80 : npW 17 7 80 (l0.map (cutW 17 7 88 80))
    [(11628943, 11628944), (37613281, 37613287), (61430874, 61430882), (72000774, 72000782), (65222234, 65222241), (42471571, 42471575), (13859237, 13859237)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_80 : ¬ Excess G 17 7 80 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_80
set_option maxHeartbeats 40000000 in
private theorem n0_82 : npW 17 7 82 (l0.map (cutW 17 7 88 82))
    [(11628943, 11628944), (37613281, 37613287), (61430874, 61430883), (72000775, 72000783), (65222234, 65222242), (42471571, 42471576), (13859237, 13859237)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_82 : ¬ Excess G 17 7 82 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_82
set_option maxHeartbeats 40000000 in
private theorem n0_84 : npW 17 7 84 (l0.map (cutW 17 7 88 84))
    [(11628943, 11628944), (37613282, 37613287), (61430874, 61430883), (72000775, 72000783), (65222235, 65222242), (42471571, 42471576), (13859237, 13859237)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_84 : ¬ Excess G 17 7 84 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_84
set_option maxHeartbeats 40000000 in
private theorem n0_86 : npW 17 7 86 (l0.map (cutW 17 7 88 86))
    [(11628943, 11628944), (37613282, 37613288), (61430875, 61430884), (72000775, 72000784), (65222235, 65222243), (42471571, 42471577), (13859237, 13859237)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_86 : ¬ Excess G 17 7 86 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_86
set_option maxHeartbeats 40000000 in
private theorem n0_88 : npW 17 7 88 (l0.map (cutW 17 7 88 88))
    [(11628943, 11628944), (37613282, 37613288), (61430875, 61430885), (72000776, 72000785), (65222235, 65222243), (42471571, 42471577), (13859237, 13859237)] = true := by
  unfold npW
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel
private theorem x0_88 : ¬ Excess G 17 7 88 :=
  no_excess_of_cutsW p0 _ _ (by decide +kernel) rfl (by decide +kernel) n0_88
private theorem r0_0 : rangeW 17 7 88 1000000000 w0 l0
    [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38] = true := by decide +kernel
private theorem r0_1 : rangeW 17 7 88 1000000000 w0 l0
    [40,42,44,46,48,50,52,54,56] = true := by decide +kernel
private theorem r0_2 : rangeW 17 7 88 1000000000 w0 l0
    [58,60,62] = true := by decide +kernel
private theorem r0_3 : rangeW 17 7 88 1000000000 w0 l0
    [64] = true := by decide +kernel
private theorem r0_4 : rangeW 17 7 88 1000000000 w0 l0
    [66] = true := by decide +kernel
private theorem r0_5 : rangeW 17 7 88 1000000000 w0 l0
    [68] = true := by decide +kernel

/-- `n(17, 15) ≥ M(17, 7) + 90 = 304226940`. -/
theorem lower_17_15 : Cage.LowerBound 17 15 304226940 := by
  refine lower_of_no_excess_odd 17 7 90 304226940 (by decide) (by decide) (by decide +kernel)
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
  · exact no_excess_of_rangeW p0 r0_5 (by decide) h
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

end LeapsInBounds.Proofs.CageWalk
