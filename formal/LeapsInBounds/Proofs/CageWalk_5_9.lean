module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(5, 9) ≥ M(5, 4) + 8 = 434`

Every even excess from the Moore order `M(5, 4) = 426` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 6 certificates in 1 group(s),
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
  [(-35300607,-32904956),(-19025306,-13395419),(6585983,11578221),(30352041,32110042)]
private def c0_0 : C3Cert :=
  ⟨⟨1000000000000,[-11,-6,-12,12],[[-4585309230424,0,0,0],[2808724038159,-75530090219,128871970,
  0],[1315795316772,-18841917798,132242462,-3780504],[606216620421,-6786352997,132242462,0],
  [-2681848165,-418083630,-150698697,-1410420],[0,0,-102502005,0]],0⟩,132242462,0,[],[],
  [[-34102782],[-16210363],[9082102]]⟩
private theorem p0_0 : posRW 5 4 6 10000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨10000000000000,[1,0,0,0],[[1484813746620,0,0,0],[-1011363982613,15040233107,-1172023194,
  -26943671],[503940296976,-15037513355,0,0],[-170228885163,6003739885,-261825397,-2566388],
  [27416493509,-1163852739,-35265279,-2671359],[],[0,0,-40474404,0]],0⟩,0,0,[],[],[[],[-16210363],
  [9082102]]⟩
private theorem p0_1 : posRW 5 4 6 10000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨10000000000000,[-1,0,0,0],[[-1480489428556,0,0,0],[1009362472037,-13596902412,131339182,
  -42962046],[-503310689722,15202696224,-604459256,0],[169802611808,-5546632152,131339182,0],
  [-27182257285,1662544325,-147319348,-3001045]],0⟩,131339182,0,[],[],[[-34102782],[-16210363],
  [9082102],[31231041]]⟩
private theorem p0_2 : posRW 5 4 6 10000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨1000000000000,[0,1,0,0],[[305843159726,0,0,0],[-95325958351,-5137626658,-147978471,0],
  [-32471963048,2104483125,-91852513,-3893265],[42898184278,276950501,23961386,-127376],
  [-3539581884,73538038,-17162515,0],[0,0,-9562670,0]],0⟩,23961386,0,[],[],[[-34102782],
  [-16210363],[9082102]]⟩
private theorem p0_3 : posRW 5 4 6 10000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨100000000000,[0,-1,0,0],[[-30521795883,0,0,0],[9504009458,533080841,0,-724544],[3250870547,
  -190444149,0,0],[-4254056052,-10211714,-4099081,0],[369392347,10692576,0,-104083],[],[0,0,
  -122752,0]],0⟩,0,0,[],[],[[],[-16210363]]⟩
private theorem p0_4 : posRW 5 4 6 10000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨10000000000000,[0,0,0,-1],[[-2262635358637,0,0,0],[-1450884207538,19270146424,-522246680,
  -20384663],[-608655407640,12486557954,-362218851,-13044456],[-152675979246,3731683600,
  -106709894,-3773004],[-6816909127,249312162,0,0]],0⟩,0,0,[],[],[[],[],[9082102]]⟩
private theorem p0_5 : posRW 5 4 6 10000000 w0 c0_5 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5]
private theorem p0 : ∀ c ∈ l0, posRW 5 4 6 10000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 5 4 6 10000000 w0 l0
    [0,2,4,6] = true := by decide +kernel

/-- `n(5, 9) ≥ M(5, 4) + 8 = 434`. -/
theorem lower_5_9 : Cage.LowerBound 5 9 434 := by
  refine lower_of_no_excess_odd 5 4 8 434 (by decide) (by decide) (by decide +kernel)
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

end LeapsInBounds.Proofs.CageWalk
