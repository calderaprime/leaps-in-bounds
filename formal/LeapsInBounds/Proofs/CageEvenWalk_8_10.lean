module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEven_8_10
public import LeapsInBounds.Proofs.CageEvenWalk
import Mathlib.Tactic

/-!
# `n(8, 10) ≥ M + 12 = 5614`

`CageEven.lower_8_10` gives `n(8, 10) ≥ M + 6 = 5608`, `M = 5602`. A graph of this kind with at most
`M + 11` vertices is bipartite (`lower_of_no_evenExcess`); the even excesses 6 to 10 (`eps = 3 … 5`)
are excluded by window certificates with walk rows (`CageEvenWalk`, Theorem CEW):
3 pair(s) of certificates and 0 list(s) of cuts. Chained by `lower_of_prior_even`.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEvenWalkCells

open LeapsInBounds.Proofs.CageEven LeapsInBounds.Proofs.CageEvenThree
  LeapsInBounds.Proofs.CageEvenWalk

-- eps = 3 (e = 6), cagew_d8_g10_e6.json
private def w3 : List (ℤ × ℤ) := [(2483, 2869), (18131, 18517)]
private theorem hw3 : winOK 8 5 3 1000 w3 = true := by decide +kernel
private def c3_0 : TCert := ⟨⟨1000000000, [1, 0], [733025141, -29500698, 3272364, 651587, 16201], [-6411, 0]⟩, [0, -69]⟩
private theorem hp3_0 : posOKW 8 5 3 1000 w3 c3_0 = true := by decide +kernel
private def c3_1 : TCert := ⟨⟨10000000, [-1, 0], [-7502338, 270498, -36222, -7006, -224], [0, -6, -1]⟩, [0, 0]⟩
private theorem hp3_1 : posOKW 8 5 3 1000 w3 c3_1 = true := by decide +kernel
private theorem hn3 : pairNo3 8 5 3 c3_0 c3_1 = true := by decide +kernel

-- eps = 4 (e = 8), cagew_d8_g10_e8.json
private def w4 : List (ℤ × ℤ) := [(242224, 293364), (1806636, 1857776)]
private theorem hw4 : winOK 8 5 4 100000 w4 = true := by decide +kernel
private def c4_0 : TCert := ⟨⟨10000000, [1, 0], [7336931, -294033, 32866, 6537, 164], [-64, 0]⟩, [0, -1]⟩
private theorem hp4_0 : posOKW 8 5 4 100000 w4 c4_0 = true := by decide +kernel
private def c4_1 : TCert := ⟨⟨100000000, [-1, 0], [-75020596, 2705844, -362168, -70058, -2235], [0, -61, -12]⟩, [0, -3]⟩
private theorem hp4_1 : posOKW 8 5 4 100000 w4 c4_1 = true := by decide +kernel
private theorem hn4 : pairNo3 8 5 4 c4_0 c4_1 = true := by decide +kernel

-- eps = 5 (e = 10), cagew_d8_g10_e10.json
private def w5 : List (ℤ × ℤ) := [(23604, 30002), (179998, 186396)]
private theorem hw5 : winOK 8 5 5 10000 w5 = true := by decide +kernel
private def c5_0 : TCert := ⟨⟨10000000000, [1, 0], [7343776235, -293032356, 33011740, 6557702, 166766], [-64503, 0]⟩, [0, -735]⟩
private theorem hp5_0 : posOKW 8 5 5 10000 w5 c5_0 = true := by decide +kernel
private def c5_1 : TCert := ⟨⟨1000000000, [-1, 0], [-745264482, 27762542, -3521903, -686605, -20580], [1748, -393, -87]⟩, []⟩
private theorem hp5_1 : posOKW 8 5 5 10000 w5 c5_1 = true := by decide +kernel
private theorem hn5 : pairNo3 8 5 5 c5_0 c5_1 = true := by decide +kernel

/-- `n(8, 10) ≥ 5614`. -/
public theorem lower_8_10 : Cage.LowerBound 8 10 5614 :=
  lower_of_prior_even 8 5 6 10 5608 5614 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) CageEven.lower_8_10
    fun eps h1 h2 m G _ sg h => by
    have key : eps = 3 ∨ eps = 4 ∨ eps = 5 := by omega
    rcases key with rfl | rfl | rfl
    · exact not_pairW (by decide) hw3 hp3_0 hp3_1 hn3 h
    · exact not_pairW (by decide) hw4 hp4_0 hp4_1 hn4 h
    · exact not_pairW (by decide) hw5 hp5_0 hp5_1 hn5 h

end LeapsInBounds.Proofs.CageEvenWalkCells
