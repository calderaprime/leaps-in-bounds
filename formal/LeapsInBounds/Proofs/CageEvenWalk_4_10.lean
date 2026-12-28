module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEven_4_10
public import LeapsInBounds.Proofs.CageEvenWalk
import Mathlib.Tactic

/-!
# `n(4, 10) ≥ M + 8 = 250`

`CageEven.lower_4_10` gives `n(4, 10) ≥ M + 4 = 246`, `M = 242`. A graph of this kind with at most
`M + 7` vertices is bipartite (`lower_of_no_evenExcess`); the even excesses 4 to 6 (`eps = 2 … 3`)
are excluded by window certificates with walk rows (`CageEvenWalk`, Theorem CEW):
2 pair(s) of certificates and 0 list(s) of cuts. Chained by `lower_of_prior_even`.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEvenWalkCells

open LeapsInBounds.Proofs.CageEven LeapsInBounds.Proofs.CageEvenThree
  LeapsInBounds.Proofs.CageEvenWalk

-- eps = 2 (e = 4), cagew_d4_g10_e4.json
private def w2 : List (ℤ × ℤ) := [(858, 1460), (7540, 8142)]
private theorem hw2 : winOK 4 5 2 1000 w2 = true := by decide +kernel
private def c2_0 : TCert := ⟨⟨10000, [1, 0], [6792, -636, 198, 76, 2], [-5, 0]⟩, []⟩
private theorem hp2_0 : posOKW 4 5 2 1000 w2 c2_0 = true := by decide +kernel
private def c2_1 : TCert := ⟨⟨10000000, [-1, 0], [-7236170, 489083, -245646, -91021, -6024], [696, -825, -332]⟩, []⟩
private theorem hp2_1 : posOKW 4 5 2 1000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo3 4 5 2 c2_0 c2_1 = true := by decide +kernel

-- eps = 3 (e = 6), cagew_d4_g10_e6.json
private def w3 : List (ℤ × ℤ) := [(7250826, 16277188), (73722812, 82749174)]
private theorem hw3 : winOK 4 5 3 10000000 w3 = true := by decide +kernel
private def c3_0 : TCert := ⟨⟨100000, [1, 0], [68336, -6216, 2026, 781, 25], [-46, 0]⟩, [0, -4]⟩
private theorem hp3_0 : posOKW 4 5 3 10000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : TCert := ⟨⟨100000, [-1, 0], [-73011, 4679, -2538, -936, -66], [0, -10, -4]⟩, [0, -1]⟩
private theorem hp3_1 : posOKW 4 5 3 10000000 w3 c3_1 = true := by decide +kernel
private theorem hn3 : pairNo3 4 5 3 c3_0 c3_1 = true := by decide +kernel

/-- `n(4, 10) ≥ 250`. -/
public theorem lower_4_10 : Cage.LowerBound 4 10 250 :=
  lower_of_prior_even 4 5 4 6 246 250 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) CageEven.lower_4_10
    fun eps h1 h2 m G _ sg h => by
    have key : eps = 2 ∨ eps = 3 := by omega
    rcases key with rfl | rfl
    · exact not_pairW (by decide) hw2 hp2_0 hp2_1 hn2 h
    · exact not_pairW (by decide) hw3 hp3_0 hp3_1 hn3 h

end LeapsInBounds.Proofs.CageEvenWalkCells
