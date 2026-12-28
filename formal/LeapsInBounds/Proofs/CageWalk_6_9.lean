module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(6, 9) ≥ M(6, 4) + 8 = 945`

Every excess from the Moore order `M(6, 4) = 937` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 7 certificates in 1 group(s),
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
  [(-38895791,-36931330),(-20000001,-15329614),(8434668,12630493),(34300837,35790736)]
private def c0_0 : C3Cert :=
  ⟨⟨10000000000000,[-2,-1,-2,2],[[-8418747297253,0,0,0],[4138976279662,-73014876337,91876515,0],
  [1659588209561,-15459403909,91876515,0],[757236784865,-5763769087,91876515,0],[1296257289,
  -258912925,-52139517,-583778],[0,0,-44575552,0]],0⟩,91876515,0,[],[],[[-37913561],[-17664808],
  [10532580]]⟩
private theorem p0_0 : posRW 6 4 7 10000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨1000000000000,[1,-1,1,-1],[[-46155519887,0,0,0],[-72571390511,8288705286,9159845,-2658495],
  [-41128370374,-708296703,9159845,0],[-83887862714,157712630,-38229036,0],[3591865776,47878189,
  9159845,-218114]],0⟩,9159845,0,[],[],[[-37913561]]⟩
private theorem p0_1 : posRW 6 4 7 10000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨100000000000000,[1,0,0,0],[[14365311889097,0,0,0],[-9037820763844,81533113419,-4056421957,
  -30081931],[4077703057023,-77222475329,0,0],[-1212704238958,26471058336,-704191172,-11548484],
  [181785995296,-5820928688,-81393228,0],[],[0,0,-89825517,0]],0⟩,0,0,[],[],[[-37913561],
  [-17664808],[10532580]]⟩
private theorem p0_2 : posRW 6 4 7 10000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨1000000000000,[-1,0,0,0],[[-143490398346,0,0,0],[90282166786,-775593390,3895554,-926981],
  [-40740683351,777283547,-17750974,0],[12108183130,-249086902,3895554,0],[-1814114738,72358004,
  -3589264,-48132]],0⟩,3895554,0,[],[],[]⟩
private theorem p0_3 : posRW 6 4 7 10000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨10000000000000,[0,1,0,0],[[3116252374263,0,0,0],[-896894861986,-30396967235,-550358618,0],
  [-278266620189,10444516078,-289370614,-8592084],[307798341420,1399247169,62380653,-690281],
  [-23670770291,292649325,-44665054,0],[0,0,-24427025,0]],0⟩,62380653,0,[],[],[[-37913561],
  [-17664808],[10532580]]⟩
private theorem p0_4 : posRW 6 4 7 10000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨10000000000000,[0,-1,0,0],[[-3113769725655,0,0,0],[895442712805,31473983147,0,-16770742],
  [278593052549,-9302446027,0,0],[-305885953592,-327116513,-94138010,0],[24669915493,786766123,0,
  -2125874],[],[0,0,-1085001,0]],0⟩,0,0,[],[],[[],[-17664808]]⟩
private theorem p0_5 : posRW 6 4 7 10000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨100000000000,[0,0,1,0],[[33342055125,0,0,0],[5394936038,336019228,275038,-206960],
  [-6123268566,42119678,-196077,0],[-2986735164,-17560702,-1909020,0],[-1038527,9227998,275038,
  -17491]],0⟩,275038,0,[],[],[]⟩
private theorem p0_6 : posRW 6 4 7 10000000 w0 c0_6 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6]
private theorem p0 : ∀ c ∈ l0, posRW 6 4 7 10000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 6 4 7 10000000 w0 l0
    [0,1,2,3,4,5,6,7] = true := by decide +kernel

/-- `n(6, 9) ≥ M(6, 4) + 8 = 945`. -/
theorem lower_6_9 : Cage.LowerBound 6 9 945 := by
  refine lower_of_no_excess 6 4 8 945 (by decide +kernel) (by decide +kernel)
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

end LeapsInBounds.Proofs.CageWalk
