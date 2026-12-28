module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(6, 7) ≥ M(6, 3) + 6 = 193`

Every excess from the Moore order `M(6, 3) = 187` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 5 certificates in 1 group(s),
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
  [(-37015622,-31622776),(-10000001,1),(27015621,31622777)]
private def c0_0 : C3Cert :=
  ⟨⟨100000000000,[-1,-3,3],[[-44136531807,0,0,0],[81164269136,-4075393185,11635732,0],
  [37221314974,-673018103,11635732,-623819],[-868735781,-120016721,-18744137,0],[0,0,-14647695,
  0]],0⟩,11635732,0,[],[],[[],[-5000000]]⟩
private theorem p0_0 : posRW 6 3 5 10000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨1000000000000,[1,0,0],[[234707512247,0,0,0],[-134176662337,-4058656111,-368707680,0],
  [49081131660,2615478143,50666576,0],[-3830281030,-65681969,21423878,0],[0,0,-21008457,0]],0⟩,
  50666576,0,[],[],[[],[-5000000]]⟩
private theorem p0_1 : posRW 6 3 5 10000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨10000000000,[-1,0,0],[[-2332244788,0,0,0],[1340026520,45429690,462020,0],[-476224472,
  -19199306,-434750,0],[50559119,7628172,462020,-30846]],0⟩,462020,0,[],[],[]⟩
private theorem p0_2 : posRW 6 3 5 10000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨100000000000,[0,1,0],[[41843043393,0,0,0],[-4567417654,969894737,819601,-3076368],
  [-9451575642,-53963910,-25553502,0],[439771307,38556565,3961906,-526582]],0⟩,3961906,0,[],[],
  [[-34319199],[-5000000]]⟩
private theorem p0_3 : posRW 6 3 5 10000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨1000000000000,[0,0,-1],[[-347805452918,0,0,0],[-180299821230,5351213072,-275848406,-15899817],
  [-45825370810,1916210586,-104210299,-5961825],[-96377711,34452062,0,0]],0⟩,0,0,[],[],
  [[-34319199],[-5000000]]⟩
private theorem p0_4 : posRW 6 3 5 10000000 w0 c0_4 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4]
private theorem p0 : ∀ c ∈ l0, posRW 6 3 5 10000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 6 3 5 10000000 w0 l0
    [0,1,2,3,4,5] = true := by decide +kernel

/-- `n(6, 7) ≥ M(6, 3) + 6 = 193`. -/
theorem lower_6_7 : Cage.LowerBound 6 7 193 := by
  refine lower_of_no_excess 6 3 6 193 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h

end LeapsInBounds.Proofs.CageWalk
