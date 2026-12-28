module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEven_16_16
public import LeapsInBounds.Proofs.CageEvenWalk_16_16_1
public import LeapsInBounds.Proofs.CageEvenWalk_16_16_2
import Mathlib.Tactic

/-!
# `n(16, 16) ≥ M + 112 = 366127344`

`CageEven.lower_16_16` gives `n(16, 16) ≥ M + 84 = 366127316`, `M = 366127232`. A graph of this kind with at most
`M + 111` vertices is bipartite (`lower_of_no_evenExcess`); the even excesses 84 to 110 (`eps = 42 … 55`)
are excluded by window certificates with walk rows (`CageEvenWalk`, Theorem CEW):
5 pair(s) of certificates and 9 list(s) of cuts. Chained by `lower_of_prior_even`.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEvenWalkCells

open LeapsInBounds.Proofs.CageEven LeapsInBounds.Proofs.CageEvenThree
  LeapsInBounds.Proofs.CageEvenWalk

/-- `n(16, 16) ≥ 366127344`. -/
public theorem lower_16_16 : Cage.LowerBound 16 16 366127344 :=
  lower_of_prior_even 16 8 84 110 366127316 366127344 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) CageEven.lower_16_16
    fun eps h1 h2 m G _ sg h => by
    have key : eps = 42 ∨ eps = 43 ∨ eps = 44 ∨ eps = 45 ∨ eps = 46 ∨ eps = 47 ∨ eps = 48 ∨ eps = 49 ∨ eps = 50 ∨ eps = 51 ∨ eps = 52 ∨ eps = 53 ∨ eps = 54 ∨ eps = 55 := by omega
    rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_16_16_1 42 (by decide) m G sg h
    · exact no_16_16_2 43 (by decide) m G sg h
    · exact no_16_16_1 44 (by decide) m G sg h
    · exact no_16_16_2 45 (by decide) m G sg h
    · exact no_16_16_1 46 (by decide) m G sg h
    · exact no_16_16_2 47 (by decide) m G sg h
    · exact no_16_16_1 48 (by decide) m G sg h
    · exact no_16_16_2 49 (by decide) m G sg h
    · exact no_16_16_1 50 (by decide) m G sg h
    · exact no_16_16_2 51 (by decide) m G sg h
    · exact no_16_16_1 52 (by decide) m G sg h
    · exact no_16_16_2 53 (by decide) m G sg h
    · exact no_16_16_1 54 (by decide) m G sg h
    · exact no_16_16_2 55 (by decide) m G sg h

end LeapsInBounds.Proofs.CageEvenWalkCells
