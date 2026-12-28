module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(16, 9) ≥ M(16, 4) + 16 = 57873`

Every excess from the Moore order `M(16, 4) = 57857` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 8 certificates in 1 group(s),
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
  [(-646541690,-638840660),(-286776649,-267698203),(196373400,214289396),(611327914,617866494)]
private def c0_0 : C3Cert :=
  ⟨⟨10000000000000000,[-16,-3,-12,16],[[-47699989154098337,0,0,0],[15208612342656815,
  -38645411779346,2980377215,0],[2794145039826931,-2849293103904,2848545364,-4353710],
  [1290128323791476,-1100024800968,3279798295,0],[5350833318640,-24975618392,-399402098,-4914760],
  [-1549531990,0,-309906398,0]],0⟩,3279798295,0,[],[],[[-644616433,-642691175,-640765918]]⟩
private theorem p0_0 : posRW 16 4 15 100000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨100000000000000000,[3,-1,1,-3],[[-8197519892897384,0,0,0],[-25207236434334772,77953809220860,
  -7147497497,-652562547],[-1147038845378200,-2348732817807,0,0],[-2613302380939470,2061392780053,
  -18397646528,-30938731],[42701464440149,-96852926276,-174023260,-13508436],[],[0,0,-18487027,
  0]],0⟩,0,0,[],[],[]⟩
private theorem p0_1 : posRW 16 4 15 100000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨1000000000000000000,[1,0,0,0],[[133208895655564115,0,0,0],[-53369626195945528,50784034416886,
  -194951650518,-169464282],[14144281005244648,-27786303628875,22857105080,0],[-2347653455035175,
  5494538180593,-16874934797,-64716762],[218197922848761,-708253277148,-1606773708,0],[],[0,0,
  -268513415,0]],0⟩,22857105080,0,[],[],[]⟩
private theorem p0_2 : posRW 16 4 15 100000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨100000000000000,[-1,0,0,0],[[-13320776181409,0,0,0],[5336797692251,-5050825618,963006,-53594],
  [-1414359576620,2802488392,-5250162,0],[234776829451,-524789169,963006,0],[-21799434107,
  95299486,-374814,-1033]],0⟩,963006,0,[],[],[]⟩
private theorem p0_3 : posRW 16 4 15 100000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨100000000000000000,[0,1,0,0],[[33518361152536697,0,0,0],[-5801056787449457,-21671051501729,
  -42129967412,0],[-1153640555587010,3431990287513,-9745991461,-35033704],[608780727851427,
  415206972663,1351232143,-5705503],[-26851235648045,45974915290,-499385153,0],[0,0,-228060012,
  0]],0⟩,1351232143,0,[],[],[]⟩
private theorem p0_4 : posRW 16 4 15 100000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨100000000000000,[0,-1,0,0],[[-33518085673266,0,0,0],[5800706406257,21871857520,493263,0],
  [1153775583930,-3225050961,493263,0],[-608503809449,-208403013,-1139771,0],[27073564490,
  160508063,493263,-3163]],0⟩,493263,0,[],[],[]⟩
private theorem p0_5 : posRW 16 4 15 100000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨1000000000000000,[0,0,1,0],[[362103503325731,0,0,0],[46036968819874,228020470543,10661609,0],
  [-18313416548227,19647588001,10661609,0],[-6054684419235,-4159370121,-44626928,-18605],
  [-85117679077,1591540717,10661609,0]],0⟩,10661609,0,[],[],[]⟩
private theorem p0_6 : posRW 16 4 15 100000000 w0 c0_6 = true := by decide +kernel
private def c0_7 : C3Cert :=
  ⟨⟨100000000000000000,[0,0,-1,0],[[-36210165822205585,0,0,0],[-4604154517188454,-22698462671177,
  -43848180209,0],[1831585284301059,-1858923714698,2912551134,0],[605572766649046,522567463772,
  792871280,-9492669],[8633834889030,-52926215287,-291403502,0],[0,0,-224694375,0],[0,0,-7270435,
  0]],0⟩,2912551134,0,[],[],[]⟩
private theorem p0_7 : posRW 16 4 15 100000000 w0 c0_7 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7]
private theorem p0 : ∀ c ∈ l0, posRW 16 4 15 100000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 16 4 15 100000000 w0 l0
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] = true := by decide +kernel

/-- `n(16, 9) ≥ M(16, 4) + 16 = 57873`. -/
theorem lower_16_9 : Cage.LowerBound 16 9 57873 := by
  refine lower_of_no_excess 16 4 16 57873 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h

end LeapsInBounds.Proofs.CageWalk
