module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(8, 9) ≥ M(8, 4) + 11 = 3212`

Every excess from the Moore order `M(8, 4) = 3201` up to the bound is excluded by window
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
  [(-45327651,-43664080),(-22186408,-18171608),(11191490,14856717),(40993772,42307769)]
private def c0_0 : C3Cert :=
  ⟨⟨1000000000000000,[-2,-1,-2,2],[[-902950128211325,0,0,0],[329123509399662,-3130351244159,
  2752614535,0],[115643199501953,-595061868340,2752614535,-4174894],[46727307925003,-184983690912,
  1447908733,0],[510223186270,-10536858696,-788941081,-3959515],[0,0,-505815533,0]],0⟩,2752614535,
  0,[],[],[[-44495866],[-20179008],[13024103]]⟩
private theorem p0_0 : posRW 8 4 10 10000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨10000000000000,[1,0,0,0],[[1385666812475,0,0,0],[-766979696089,3486824078,-70863907,-547613],
  [295689926236,-2748462214,0,0],[-73154448767,844605425,-13252379,-113747],[9711270865,
  -115321960,-1191814,0],[],[0,0,-724464,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_1 : posRW 8 4 10 10000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨10000000000000,[-1,0,0,0],[[-1385240882131,0,0,0],[766756357391,-3361574441,6267751,-932066],
  [-295557403412,2819524179,-29005395,0],[73151825052,-759909015,6267751,0],[-9648584887,
  197892591,-4332399,-35119]],0⟩,6267751,0,[],[],[]⟩
private theorem p0_2 : posRW 8 4 10 10000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨1000000000000000,[0,1,0,0],[[320022474466979,0,0,0],[-79961851011765,-1366485625947,
  -12432660376,0],[-21623897320520,366475903176,-5029758056,-80053835],[18745446034214,
  49686000086,937017785,-10051430],[-1245671607782,8508725143,-565726994,0],[0,0,-293965053,0]],
  0⟩,937017785,0,[],[],[[-44495866],[-20179008],[],[41650770]]⟩
private theorem p0_3 : posRW 8 4 10 10000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨1000000000000,[0,-1,0,0],[[-319956488795,0,0,0],[79902482868,1402053229,71273,-154327],
  [21637714586,-328892045,71273,0],[-18684062213,-12843413,-1103161,0],[1283127499,28225888,71273,
  -16834]],0⟩,71273,0,[],[],[]⟩
private theorem p0_4 : posRW 8 4 10 10000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨10000000000000,[0,0,1,0],[[3472348858283,0,0,0],[543135935977,14821393723,3315977,-2650363],
  [-422121550239,1671303915,1526689,0],[-184184825440,-564847744,-33682059,0],[-1444818965,
  266302343,3315977,-155513]],0⟩,3315977,0,[],[],[]⟩
private theorem p0_5 : posRW 8 4 10 10000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨100000000000000,[0,0,-1,0],[[-34718477409982,0,0,0],[-5435283365181,-144402665802,-915493245,
  0],[4226423040240,-13442031608,19336700,0],[1843516780589,9037651453,19336700,-2262389],
  [18024768127,709301807,-18930896,0],[0,0,-20055024,0]],0⟩,19336700,0,[],[],[]⟩
private theorem p0_6 : posRW 8 4 10 10000000 w0 c0_6 = true := by decide +kernel
private def c0_7 : C3Cert :=
  ⟨⟨1000000000000000,[0,0,0,-1],[[-194252554006556,0,0,0],[-102270639075033,441681914375,
  -4053766535,-61522763],[-34318152825502,240839518214,-2427236390,-26663543],[-6996646991056,
  58992967150,-581444969,-5397914],[-439844444100,5031931720,0,0]],0⟩,0,0,[],[],[[],[],
  [13024103]]⟩
private theorem p0_7 : posRW 8 4 10 10000000 w0 c0_7 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7]
private theorem p0 : ∀ c ∈ l0, posRW 8 4 10 10000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 8 4 10 10000000 w0 l0
    [0,1,2,3,4,5,6,7,8,9,10] = true := by decide +kernel

/-- `n(8, 9) ≥ M(8, 4) + 11 = 3212`. -/
theorem lower_8_9 : Cage.LowerBound 8 9 3212 := by
  refine lower_of_no_excess 8 4 11 3212 (by decide +kernel) (by decide +kernel)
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

end LeapsInBounds.Proofs.CageWalk
