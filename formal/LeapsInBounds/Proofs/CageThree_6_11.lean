module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowThree
public import LeapsInBounds.Proofs.CageRange_6_11
public import LeapsInBounds.Proofs.CageThree_6_11_1
public import LeapsInBounds.Proofs.CageThree_6_11_2
public import LeapsInBounds.Proofs.CageThree_6_11_3
import Mathlib.Tactic

/-!
# `n(6, 11) ≥ M(6, 5) + 14 = 4701`

`CageRange_6_11` proves `n(6, 11) ≥ M(6, 5) + 9`. The orders `M(6, 5) + e`, `9 ≤ e < 14`, are excluded
by window certificates with a fourth column (Theorem CW3, `CageWindowThree`).
-/

public section

set_option maxHeartbeats 2000000
-- one declaration at a time: the kernel checks are large, and run in parallel they need too much memory
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageThree

open LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `n(6, 11) ≥ M(6, 5) + 14 = 4701`. -/
theorem lower_6_11 : Cage.LowerBound 6 11 4701 := by
  refine lower_of_prior 6 5 9 14 4696 4701 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_6_11 fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact no_excess_6_5_9 h
  · exact no_excess_6_5_10 h
  · exact no_excess_6_5_11 h
  · exact no_excess_6_5_12 h
  · exact no_excess_6_5_13 h

end LeapsInBounds.Proofs.CageThree
