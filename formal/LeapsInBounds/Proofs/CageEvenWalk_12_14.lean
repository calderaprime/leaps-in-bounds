module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEven_12_14
public import LeapsInBounds.Proofs.CageEvenWalk
import Mathlib.Tactic

/-!
# `n(12, 14) ≥ M + 26 = 3897460`

`CageEven.lower_12_14` gives `n(12, 14) ≥ M + 24 = 3897458`, `M = 3897434`. A graph of this kind with at most
`M + 25` vertices is bipartite (`lower_of_no_evenExcess`); the even excesses 24 to 24 (`eps = 12 … 12`)
are excluded by window certificates with walk rows (`CageEvenWalk`, Theorem CEW):
0 pair(s) of certificates and 1 list(s) of cuts. Chained by `lower_of_prior_even`.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEvenWalkCells

open LeapsInBounds.Proofs.CageEven LeapsInBounds.Proofs.CageEvenThree
  LeapsInBounds.Proofs.CageEvenWalk

-- eps = 12 (e = 24), cagew_d12_g14_e24.json
private def w12 : List (ℤ × ℤ) := [(21547682, 22027129), (170613182, 171477112), (356975205, 357359690)]
private theorem hw12 : winOK 12 7 12 10000000 w12 = true := by decide +kernel
private def c12_0 : TCert := ⟨⟨1000000000, [0, 0, 1], [96713665, 13804281, 350614, -75593, -10313, -596, -14], [0, 0, 0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp12_0 : posOKW 12 7 12 10000000 w12 c12_0 = true := by decide +kernel
private def c12_1 : TCert := ⟨⟨10000000, [0, 0, -1], [-989822, -140105, -3694, 739, 102, 6, 0], [0, 0, 0]⟩, [0, 0]⟩
private theorem hp12_1 : posOKW 12 7 12 10000000 w12 c12_1 = true := by decide +kernel
private def c12_2 : TCert := ⟨⟨100000000000000000000, [0, 1, 0], [33787442399399815819, 836011180102473925, -242912966943873650, 2011591014053212, 902980812396060, -47785581611714, -1116381723418], [0, -210092321677, -14515181639, -1176145029, -16823017]⟩, [0, -1327914672]⟩
private theorem hp12_2 : posOKW 12 7 12 10000000 w12 c12_2 = true := by decide +kernel
private def c12_3 : TCert := ⟨⟨10000000, [0, -1, 0], [-3467617, -91680, 23557, -268, -96, 4, 0], [0, 0, 0, 0]⟩, [0, 0, 0]⟩
private theorem hp12_3 : posOKW 12 7 12 10000000 w12 c12_3 = true := by decide +kernel
private def c12_4 : TCert := ⟨⟨1000000000000000, [1, 0, 0], [554458993979060, -23160062183613, 1988018521488, 47250761670, 536048106, 1006305313, 19465898], [-5624345, 0, -23337, -3118]⟩, [0, -202, -227]⟩
private theorem hp12_4 : posOKW 12 7 12 10000000 w12 c12_4 = true := by decide +kernel
private def c12_5 : TCert := ⟨⟨100000000000000000000, [-1, 0, 0], [-56541226367577176870, 2216436101954679332, -207853649862622168, -5547915986562502, -128357332585830, -107375136864391, -2508672432819], [0, -49323259752, -2129347288, -94030032, -35045482]⟩, [0, 0, -12304230]⟩
private theorem hp12_5 : posOKW 12 7 12 10000000 w12 c12_5 = true := by decide +kernel
private def c12_6 : TCert := ⟨⟨10000000000000000, [-319, -512, 512], [-3038402464899854515, 98578981860173995, 7601903423658062, -666997236605049, -103129775346743, -4029596888237, -94149317680], [0, 0, -129492296, -18218172, -138]⟩, [0, -8082757, 0, -163946]⟩
private theorem hp12_6 : posOKW 12 7 12 10000000 w12 c12_6 = true := by decide +kernel
private def s12 : List TCert := [c12_0, c12_1, c12_2, c12_3, c12_4, c12_5, c12_6]
private theorem ha12 : AllPosW 12 7 12 10000000 w12 s12 := by
  simp only [s12, AllPosW]
  exact ⟨hp12_0, hp12_1, hp12_2, hp12_3, hp12_4, hp12_5, hp12_6, trivial⟩
private theorem hn12 : cutsNo3 12 7 12 1 s12 = true := by decide +kernel

/-- `n(12, 14) ≥ 3897460`. -/
public theorem lower_12_14 : Cage.LowerBound 12 14 3897460 :=
  lower_of_prior_even 12 7 24 24 3897458 3897460 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) CageEven.lower_12_14
    fun eps h1 h2 m G _ sg h => by
    have key : eps = 12 := by omega
    subst key
    exact not_cutsW (r := 1) (by decide) hw12 rfl ha12 hn12 h

end LeapsInBounds.Proofs.CageEvenWalkCells
