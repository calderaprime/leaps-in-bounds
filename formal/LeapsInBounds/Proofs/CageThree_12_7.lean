module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowThree
public import LeapsInBounds.Proofs.CageRange_12_7
public import LeapsInBounds.Proofs.CageThree_12_7_1
public import LeapsInBounds.Proofs.CageThree_12_7_2
import Mathlib.Tactic

/-!
# `n(12, 7) ≥ M(12, 3) + 8 = 1605`

`CageRange_12_7` proves `n(12, 7) ≥ M(12, 3) + 5`. The orders `M(12, 3) + e`, `5 ≤ e < 8`, are excluded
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

/-- `n(12, 7) ≥ M(12, 3) + 8 = 1605`. -/
theorem lower_12_7 : Cage.LowerBound 12 7 1605 := by
  refine lower_of_prior 12 3 5 8 1602 1605 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_12_7 fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact no_excess_12_3_5 h
  · exact no_excess_12_3_6 h
  · exact no_excess_12_3_7 h

end LeapsInBounds.Proofs.CageThree
