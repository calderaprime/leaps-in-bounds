module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowThree
public import LeapsInBounds.Proofs.CageRange_12_13
public import LeapsInBounds.Proofs.CageThree_12_13_1
public import LeapsInBounds.Proofs.CageThree_12_13_2
import Mathlib.Tactic

/-!
# `n(12, 13) ≥ M(12, 6) + 39 = 2125912`

`CageRange_12_13` proves `n(12, 13) ≥ M(12, 6) + 37`. The orders `M(12, 6) + e`, `37 ≤ e < 39`, are excluded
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

/-- `n(12, 13) ≥ M(12, 6) + 39 = 2125912`. -/
theorem lower_12_13 : Cage.LowerBound 12 13 2125912 := by
  refine lower_of_prior 12 6 37 39 2125910 2125912 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_12_13 fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact no_excess_12_6_37 h
  · exact no_excess_12_6_38 h

end LeapsInBounds.Proofs.CageThree
