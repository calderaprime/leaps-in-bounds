module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(6, 11) ≥ M(6, 5) + 15 = 4702`

Every excess from the Moore order `M(6, 5) = 4687` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 13 certificates in 1 group(s),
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
  [(-404042633,-392818639),(-267392659,-236983039),(-50376230,-14334728),(189965175,214544559),
  (376857343,384580851)]
private def c0_0 : C3Cert :=
  ⟨⟨10000000000000,[-11,-19,-11,-24,24],[[-114029709734485,0,0,0],[26990253427352,-265042965636,
  77600666,0],[16142649289462,-62450795326,77600666,0],[6820140633009,-26223088997,77600666,0],
  [3028087539494,-4712582080,69177557,0],[66422241728,-1173639454,-38419851,-41673],[0,0,
  -32275104,0],[0,0,-105377,0]],0⟩,77600666,0,[],[],[]⟩
private theorem p0_0 : posRW 6 5 14 100000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨100000000000000,[-4,3,-1,4,4],[[159376535290189,0,0,0],[66667283658052,772847261634,32300398,
  -72310349],[2221997827387,-180147284295,32300398,0],[4181285078456,4783597050,32300398,0],
  [-7857821108152,-21260453554,-872897208,0],[641313568548,4300458946,32300398,-1965817],[],[0,0,
  -21853107,0]],0⟩,32300398,0,[],[],[]⟩
private theorem p0_1 : posRW 6 5 14 100000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨1000000000000,[8,6,3,0,-8],[[1881934392916,0,0,0],[-1813688209701,1416478712,-65020075,
  -249354],[-217254210176,552492406,0,0],[-78578859628,580113313,-1237904,-53494],[-18640885293,
  592207925,-847249,-119374],[-2160307398,-6141458,0,-39109]],0⟩,0,0,[],[],[]⟩
private theorem p0_2 : posRW 6 5 14 100000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨100000000000000,[1,-1,0,1,-1],[[-1169952765746,0,0,0],[3114591107868,13113116741,9644305,0],
  [-3067053722403,117613240735,9644305,-6530180],[-7054429682016,-11021573582,-320142099,0],
  [68562339876,724126130,2416692,-441880],[-256940290115,2371533475,9644305,-687204]],0⟩,9644305,
  0,[],[],[]⟩
private theorem p0_3 : posRW 6 5 14 100000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨10000000000000,[1,0,0,0,0],[[938291667043,0,0,0],[-628796953869,-1335592965,-21453041,0],
  [307943638135,2033168199,4094962,0],[-125879744607,-1023903714,-15171667,0],[32934424544,
  400241744,4094962,-172061],[-6939303244,1113442,-271775,-2914],[0,0,-847098,0]],0⟩,4094962,0,[],
  [],[]⟩
private theorem p0_4 : posRW 6 5 14 100000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨10000000000000,[-1,0,0,0,0],[[-937989191554,0,0,0],[628396545449,1494672200,-27470736,0],
  [-307580068896,-1830775045,1597985,-43972],[125969926346,1205957772,1597985,0],[-32612298583,
  -207516506,-1085331,0],[7178068659,187797265,1597985,-29944]],0⟩,1597985,0,[],[],[]⟩
private theorem p0_5 : posRW 6 5 14 100000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨1000000000000,[0,1,0,0,0],[[227024833803,0,0,0],[-95676983532,924037953,-3595399,-139436],
  [2802268827,-452853532,3579,0],[17619339716,85474576,3579,0],[-9578149767,56337960,-2006458,
  -4960],[1208769782,22103335,3579,0]],0⟩,3579,0,[],[],[]⟩
private theorem p0_6 : posRW 6 5 14 100000000 w0 c0_6 = true := by decide +kernel
private def c0_7 : C3Cert :=
  ⟨⟨10000000000000,[0,-1,0,0,0],[[-2269788390607,0,0,0],[956727609897,-8806927699,1410761,0],
  [-27811503889,4904565053,-16499361,-530654],[-175897153536,-486734211,-10213409,0],[95959414622,
  -189615057,1410761,0],[-11724098670,152523746,-1976756,-49168],[0,0,-685544,0]],0⟩,1410761,0,[],
  [],[]⟩
private theorem p0_7 : posRW 6 5 14 100000000 w0 c0_7 = true := by decide +kernel
private def c0_8 : C3Cert :=
  ⟨⟨1000000000000000,[0,0,1,0,0],[[285781658637834,0,0,0],[-13582323756622,-1496244480178,
  228355816,0],[-54293937374108,146398258115,-6526478766,-39241903],[8275471817310,157363014982,
  -552108515,-22746149],[12391767696750,-12287846572,311841314,0],[-392786622321,6914540780,
  -341163046,-4024660],[0,0,-203370722,0]],0⟩,311841314,0,[],[],[[-398430636],[-252187849],
  [-32355479],[202254867]]⟩
private theorem p0_8 : posRW 6 5 14 100000000 w0 c0_8 = true := by decide +kernel
private def c0_9 : C3Cert :=
  ⟨⟨100000000000000,[0,0,-1,0,0],[[-28574349835886,0,0,0],[1358016137617,152222349976,-291850157,
  -9894669],[5423792729197,-11782014486,0,0],[-824833011952,-13090684794,0,0],[-1235958296649,
  3831103349,-50215158,-1156624],[40826911029,1949857899,-1954632,-669802]],0⟩,0,0,[],[],[]⟩
private theorem p0_9 : posRW 6 5 14 100000000 w0 c0_9 = true := by decide +kernel
private def c0_10 : C3Cert :=
  ⟨⟨10000000000000,[0,0,0,1,0],[[2574561272644,0,0,0],[852408463019,9582846156,1289433,-1363144],
  [-189975132723,3212187776,1289433,0],[-268089233931,-215761564,-5603498,0],[-91328915500,
  -202427627,-12547573,0],[-3856663408,180581700,1289433,-44620]],0⟩,1289433,0,[],[],[]⟩
private theorem p0_10 : posRW 6 5 14 100000000 w0 c0_10 = true := by decide +kernel
private def c0_11 : C3Cert :=
  ⟨⟨10000000000000,[0,0,0,-1,0],[[-2574165623935,0,0,0],[-853171044161,-9312976981,-83215965,0],
  [190392078559,-2958528272,1336826,0],[268405835565,463371025,1336826,0],[91547250077,456741781,
  1336826,-95526],[4158012154,71932882,-684990,0],[0,0,-1172687,0]],0⟩,1336826,0,[],[],[]⟩
private theorem p0_11 : posRW 6 5 14 100000000 w0 c0_11 = true := by decide +kernel
private def c0_12 : C3Cert :=
  ⟨⟨1000000000000000,[0,0,0,0,-1],[[-135984263924316,0,0,0],[-86914252382690,202825007594,
  -1341510168,-7680062],[-39699739641727,173494759689,-1175929331,-13793014],[-13544294389444,
  74295116234,-541265772,-3777679],[-3063229812106,18999708780,-117274819,-1710498],
  [-311369260394,2491359749,0,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_12 : posRW 6 5 14 100000000 w0 c0_12 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7,c0_8,c0_9,c0_10,c0_11,c0_12]
private theorem p0 : ∀ c ∈ l0, posRW 6 5 14 100000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, p0_8, p0_9, p0_10, p0_11, p0_12, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 6 5 14 100000000 w0 l0
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel

/-- `n(6, 11) ≥ M(6, 5) + 15 = 4702`. -/
theorem lower_6_11 : Cage.LowerBound 6 11 4702 := by
  refine lower_of_no_excess 6 5 15 4702 (by decide +kernel) (by decide +kernel)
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

end LeapsInBounds.Proofs.CageWalk
