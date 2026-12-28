module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(17, 11) ≥ M(17, 5) + 32 = 1188418`

Every even excess from the Moore order `M(17, 5) = 1188386` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 14 certificates in 1 group(s),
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
  [(-703801822,-701632564),(-430375804,-424206265),(-36809875,-29103783),(374572293,380030461),
  (684787501,686539860)]
private def c0_0 : C3Cert :=
  ⟨⟨10000000000000000000,[-1,-10,-4,-12,12],[[-56240587085087993865,0,0,0],[4502216462052662201,
  -4995169034718436,15831106881,0],[2271671332764749372,-390818412689754,19323813339,-17392662],
  [449433873174992025,-151463381525029,22822432911,0],[194280621294206904,-9894223576399,
  23157240848,-9524331],[2249805152004047,-2908570329759,-2472405683,-10312422],[-20157752680,0,
  -2015775268,0]],0⟩,23157240848,0,[],[],[]⟩
private theorem p0_0 : posRW 17 5 30 100000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨10000000000000000000,[-1,1,0,1,-1],[[3128207082627176920,0,0,0],[-82051632330478165,
  671498938984992,-23963049277,-230976040],[-228951579839633253,-20128593383740,-2225025691,0],
  [-10516468307717239,18113071669511,258967383,0],[-25507918495595277,-356354486261,-8042774184,
  -1058816],[405330310730523,390021769917,258967383,-754441],[],[0,0,-8908169,0]],0⟩,258967383,0,
  [],[],[]⟩
private theorem p0_1 : posRW 17 5 30 100000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨1000000000000000000,[4,3,4,4,-4],[[2942774681399872482,0,0,0],[-272295871079202470,
  7813184813961,0,0],[-92143656064908988,31430291555375,-11238308413,-6946600],
  [-22005444707632672,5786962631584,-3959477196,-2017869],[-1592425199699859,729775483675,
  -51837803,-72674],[-284199923087543,97648528395,-96833363,-142282]],0⟩,0,0,[],[],[]⟩
private theorem p0_2 : posRW 17 5 30 100000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨100000000000000000,[3,-3,-1,-2,-3],[[-160794545283682008,0,0,0],[-15979530121044322,
  -9221126343253,113590712,-2502760],[1719621243359322,2827687799610,113590712,0],
  [-1600112758236446,-270803274399,-453445231,0],[352002275518427,65078766449,113590712,-22142],
  [-30784890986969,-5350831256,-33429718,0]],0⟩,113590712,0,[],[],[]⟩
private theorem p0_3 : posRW 17 5 30 100000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨100000000000000000,[4,0,1,1,-4],[[49953258510204017,0,0,0],[-25088863623981278,-1590986990593,
  25897624,0],[-2845687920078234,3205720081423,-220933266,-955355],[-2169558699177741,61858585809,
  -482989207,0],[33135274025608,83824400229,25897624,-19823],[-32110031319931,-474511416,
  -12819863,-6891],[-5146290,0,-857715,0]],0⟩,25897624,0,[],[],[]⟩
private theorem p0_4 : posRW 17 5 30 100000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨1000000000000000000,[2,1,1,2,-2],[[1037452642942384414,0,0,0],[-100453065584477828,
  40830386088775,0,-3829198],[-27065142241911513,18243072600191,0,-6405239],[-13564875424938829,
  1114952319927,-2479057402,0],[-1584940206842919,313182930375,-370900244,-79585],
  [-160692485032618,41801347776,0,-123654]],0⟩,0,0,[],[],[]⟩
private theorem p0_5 : posRW 17 5 30 100000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨100000000000000000,[1,0,0,0,0],[[8291466788930632,0,0,0],[-3430839139003481,-329857092709,
  -199596369,0],[984995386284790,313711805532,12372305,0],[-221808955913295,-93320529264,
  -58281584,0],[32235328731479,17961420744,12372305,-30464],[-3916308180531,265336370,150575,
  -13906],[0,0,-564936,0]],0⟩,12372305,0,[],[],[]⟩
private theorem p0_6 : posRW 17 5 30 100000000 w0 c0_6 = true := by decide +kernel
private def c0_7 : C3Cert :=
  ⟨⟨1000000000000000000,[-1,0,0,0,0],[[-82914635017074960,0,0,0],[34308377626086196,3325733901753,
  448939131,0],[-9849964826723432,-3109549700494,-1577080481,-558415],[2218118161963760,
  960705757703,448939131,0],[-322321624739540,-152092143290,-155564012,0],[39191356243322,
  24860561283,22497884,-9093],[0,0,-4898864,0]],0⟩,448939131,0,[],[],[]⟩
private theorem p0_7 : posRW 17 5 30 100000000 w0 c0_7 = true := by decide +kernel
private def c0_8 : C3Cert :=
  ⟨⟨1000000000000000000,[0,1,0,0,0],[[235854741002961824,0,0,0],[-59257403683975595,
  28879662806905,-16932626705,-10858934],[1112076330417852,-8185973938700,487168627,0],
  [3434231447241953,348055396077,487168627,0],[-959032370238744,236284525558,-352778004,-48318],
  [69111123125223,15060491654,-32579163,0],[],[0,0,-2185901,0]],0⟩,487168627,0,[],[],[]⟩
private theorem p0_8 : posRW 17 5 30 100000000 w0 c0_8 = true := by decide +kernel
private def c0_9 : C3Cert :=
  ⟨⟨100000000000000000,[0,-1,0,0,0],[[-23585466007159128,0,0,0],[5925698359058789,-2881353303283,
  23674771,-1216490],[-111197383460894,825056919296,23674771,0],[-343416877831381,-28343681415,
  -109064627,0],[95909287500771,-17164777894,23674771,0],[-6905019559224,4957325738,-10433059,
  -3768]],0⟩,23674771,0,[],[],[]⟩
private theorem p0_9 : posRW 17 5 30 100000000 w0 c0_9 = true := by decide +kernel
private def c0_10 : C3Cert :=
  ⟨⟨1000000000000000000,[0,0,1,0,0],[[316007384008466576,0,0,0],[-6066365429460202,
  -51331630925480,0,0],[-19562678700025828,1597720042743,-6242809941,-3363060],[845075139325012,
  1636764558595,-372973873,-383464],[1268276409951553,-34126526009,0,0],[-15929476043581,
  31801469219,-28070213,-304],[0,0,-31964853,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_10 : posRW 17 5 30 100000000 w0 c0_10 = true := by decide +kernel
private def c0_11 : C3Cert :=
  ⟨⟨10000000000000000,[0,0,-1,0,0],[[-3160072694457590,0,0,0],[60663779918745,514291960257,
  -33792884,-94361],[195626053668240,-14994909725,0,0],[-8449724236414,-15387974845,0,0],
  [-12681676772770,1320930236,-1404586,-3476],[160261831209,661679726,-37676,-3061],[],[0,0,-1246,
  0]],0⟩,0,0,[],[],[]⟩
private theorem p0_11 : posRW 17 5 30 100000000 w0 c0_11 = true := by decide +kernel
private def c0_12 : C3Cert :=
  ⟨⟨1000000000000000,[0,0,0,1,0],[[262552032548705,0,0,0],[58187644462901,30452117426,15251,
  -14691],[-2778279976276,6471159888,15251,0],[-4382477015312,-170357817,-147600,0],
  [-950414939329,-146604639,-416830,0],[-40790190977,78971769,15251,-74]],0⟩,15251,0,[],[],[]⟩
private theorem p0_12 : posRW 17 5 30 100000000 w0 c0_12 = true := by decide +kernel
private def c0_13 : C3Cert :=
  ⟨⟨100000000000000000000,[0,0,0,-1,0],[[-26255193271898730003,0,0,0],[-5818799822306126341,
  -3037599251532483,-1512888969408,0],[277832418881868791,-639584921068384,-186194676440,0],
  [438257805590236809,24576951736752,19558969871,-32595863],[95048590894751648,22202293417356,
  4403807032,-14374214],[4086584544408741,-356291260319,-3637086011,0],[0,0,-1449016582,0],[0,0,
  -227153147,0]],0⟩,19558969871,0,[],[],[]⟩
private theorem p0_13 : posRW 17 5 30 100000000 w0 c0_13 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7,c0_8,c0_9,c0_10,c0_11,c0_12,c0_13]
private theorem p0 : ∀ c ∈ l0, posRW 17 5 30 100000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, p0_8, p0_9, p0_10, p0_11, p0_12, p0_13, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 17 5 30 100000000 w0 l0
    [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30] = true := by decide +kernel

/-- `n(17, 11) ≥ M(17, 5) + 32 = 1188418`. -/
theorem lower_17_11 : Cage.LowerBound 17 11 1188418 := by
  refine lower_of_no_excess_odd 17 5 32 1188418 (by decide) (by decide) (by decide +kernel)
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

end LeapsInBounds.Proofs.CageWalk
