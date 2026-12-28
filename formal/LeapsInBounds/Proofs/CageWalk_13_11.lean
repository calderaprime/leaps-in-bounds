module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(13, 11) ≥ M(13, 5) + 32 = 294106`

Every even excess from the Moore order `M(13, 5) = 294074` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 12 certificates in 1 group(s),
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
  [(-612120783,-608204303),(-379531669,-368496326),(-39663555,-26021188),(319237634,328825524),
  (591455139,594519527)]
private def c0_0 : C3Cert :=
  ⟨⟨100000000000000000,[-3,-13,-6,-16,16],[[-764587627341363305,0,0,0],[78107802311757407,
  -146584577194974,315945159,0],[41233347125822654,-16075342958525,1823685526,0],
  [10100916201592953,-6156029226469,1823685526,0],[4270277523998647,-508647379543,1823685526,
  -889850],[66811711775156,-145370614569,-335033825,-527609],[0,0,-258660166,0],[0,0,-1535126,0]],
  0⟩,1823685526,0,[],[],[]⟩
private theorem p0_0 : posRW 13 5 30 100000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨10000000000000000,[-43,40,-5,48,-48],[[116413304365541837,0,0,0],[-1722712871902976,
  76374576383375,-213475733,-136035457],[-13270121085371999,-1015519240325,0,0],
  [-1548155797835781,2297834216662,0,-1464656],[-2109751817099209,-96911404638,-2923392894,0],
  [31690727649870,72235953278,-9225677,-1111797],[],[0,0,-65819,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_1 : posRW 13 5 30 100000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨100000000000000000,[4,1,1,2,-4],[[97715480494597487,0,0,0],[-29962647562938502,10459991737250,
  26529160,-7637531],[-4238941091022625,8258440744093,26529160,-3043774],[-3503219015966279,
  178740874004,-2790027208,0],[-277028494649357,304675581111,-66315598,-1183700],[-57719011939677,
  -2657484220,26529160,-261176]],0⟩,26529160,0,[],[],[]⟩
private theorem p0_2 : posRW 13 5 30 100000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨100000000000000000,[6,4,2,-1,-6],[[115366086757286670,0,0,0],[-88322861327932149,
  -1948532623101,-45275800750,0],[-5472511343529131,257851811191,-651321813,0],[-1145209786608035,
  1176383835411,801841,-1250976],[-58408219350125,963633970655,19426052,-2487369],
  [-22461335144263,-4057441092,19426052,-362633],[-14728416,0,-3682104,0]],0⟩,19426052,0,[],[],[]⟩
private theorem p0_3 : posRW 13 5 30 100000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨100000000000000000,[1,0,0,0,0],[[8429210734006679,0,0,0],[-3963355338597407,-803763007356,
  -1065327594,0],[1305496428160391,872605957430,90840649,0],[-340968671431391,-298408613816,
  -399731003,0],[57187963320838,67848433908,90840649,-426720],[-8065534611620,839403508,518828,
  -144376],[0,0,-6205804,0]],0⟩,90840649,0,[],[],[]⟩
private theorem p0_4 : posRW 13 5 30 100000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨1000000000000000,[-1,0,0,0,0],[[-84291886845000,0,0,0],[39632639868666,8210651804,-27073019,
  0],[-13054700109839,-8545516060,634234,-4428],[3409803508412,3162636341,634234,0],
  [-571652088756,-499335846,-578353,0],[80842636915,170574461,103805,-94],[0,0,-31321,0]],0⟩,
  634234,0,[],[],[]⟩
private theorem p0_5 : posRW 13 5 30 100000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨100000000000000000,[0,1,0,0,0],[[23404814973880720,0,0,0],[-6730411438580004,6771946793743,
  -8107660092,-11412746],[151903740008192,-2243974699337,336639156,0],[517959717214044,
  127663862198,336639156,0],[-169676419645242,83607650136,-284015066,-34554],[14160104063843,
  5042560662,-28405759,0],[],[0,0,-2279412,0]],0⟩,336639156,0,[],[],[]⟩
private theorem p0_6 : posRW 13 5 30 100000000 w0 c0_6 = true := by decide +kernel
private def c0_7 : C3Cert :=
  ⟨⟨10000000000000000,[0,-1,0,0,0],[[-2340478115751177,0,0,0],[673020724056600,-674569093209,
  17850229,-1267102],[-15185460135787,226860853447,17850229,0],[-51793897119378,-10304577975,
  -76759372,0],[16969708251439,-5894934496,17850229,0],[-1413913563321,1960960324,-9426897,
  -5817]],0⟩,17850229,0,[],[],[]⟩
private theorem p0_7 : posRW 13 5 30 100000000 w0 c0_7 = true := by decide +kernel
private def c0_8 : C3Cert :=
  ⟨⟨1000000000000000,[0,0,1,0,0],[[310746538051206,0,0,0],[-7709720291630,-119470856155,0,0],
  [-25536326441064,4948976682,-34995181,-40292],[1490344682788,5108561775,-2651939,-4352],
  [2236506336039,-145326742,0,0],[-36166604307,126213969,-294239,0],[0,0,-307608,0]],0⟩,0,0,[],[],
  []⟩
private theorem p0_8 : posRW 13 5 30 100000000 w0 c0_8 = true := by decide +kernel
private def c0_9 : C3Cert :=
  ⟨⟨10000000000000000,[0,0,-1,0,0],[[-3107460245802969,0,0,0],[77097021052291,1198691612364,
  -176003019,-695457],[255357858984960,-45426991429,0,0],[-14899152541874,-47059229509,0,0],
  [-22360333878251,5479294104,-12008433,-28190],[365516656967,2764565380,-1446640,-16262]],0⟩,0,0,
  [],[],[]⟩
private theorem p0_9 : posRW 13 5 30 100000000 w0 c0_9 = true := by decide +kernel
private def c0_10 : C3Cert :=
  ⟨⟨10000000000000000,[0,0,0,1,0],[[2631414433434458,0,0,0],[654167587120192,717581640339,1302645,
  -1439477],[-44571775606618,171840417133,1302645,0],[-68500833796928,-5664721072,-11238736,0],
  [-16735234014840,-4945423961,-30538879,0],[-760418162076,3150516210,1302645,-11518]],0⟩,1302645,
  0,[],[],[]⟩
private theorem p0_10 : posRW 13 5 30 100000000 w0 c0_10 = true := by decide +kernel
private def c0_11 : C3Cert :=
  ⟨⟨1000000000000000,[0,0,0,-1,0],[[-263140973654628,0,0,0],[-65419213254092,-71399131159,
  -97530573,0],[4457674471860,-16826334650,867886,0],[6850542397405,923669984,867886,0],
  [1673873305901,852225685,489145,-3007],[76414047091,42443262,-164582,0],[0,0,-158033,0],[0,0,
  -9214,0]],0⟩,867886,0,[],[],[]⟩
private theorem p0_11 : posRW 13 5 30 100000000 w0 c0_11 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7,c0_8,c0_9,c0_10,c0_11]
private theorem p0 : ∀ c ∈ l0, posRW 13 5 30 100000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, p0_8, p0_9, p0_10, p0_11, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 13 5 30 100000000 w0 l0
    [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30] = true := by decide +kernel

/-- `n(13, 11) ≥ M(13, 5) + 32 = 294106`. -/
theorem lower_13_11 : Cage.LowerBound 13 11 294106 := by
  refine lower_of_no_excess_odd 13 5 32 294106 (by decide) (by decide) (by decide +kernel)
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
