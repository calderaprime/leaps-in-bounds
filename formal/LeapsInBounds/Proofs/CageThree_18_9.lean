module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowThree
public import LeapsInBounds.Proofs.CageRange_18_9
public import LeapsInBounds.Proofs.CageThree_18_9_1
public import LeapsInBounds.Proofs.CageThree_18_9_2
public import LeapsInBounds.Proofs.CageThree_18_9_3
public import LeapsInBounds.Proofs.CageThree_18_9_4
public import LeapsInBounds.Proofs.CageThree_18_9_5
public import LeapsInBounds.Proofs.CageThree_18_9_6
public import LeapsInBounds.Proofs.CageThree_18_9_7
import Mathlib.Tactic

/-!
# `n(18, 9) ≥ M(18, 4) + 18 = 93979`

`CageRange_18_9` proves `n(18, 9) ≥ M(18, 4) + 11`. The orders `M(18, 4) + e`, `11 ≤ e < 18`, are excluded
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

/-- `n(18, 9) ≥ M(18, 4) + 18 = 93979`. -/
theorem lower_18_9 : Cage.LowerBound 18 9 93979 := by
  refine lower_of_prior 18 4 11 18 93972 93979 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_18_9 fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact no_excess_18_4_11 h
  · exact no_excess_18_4_12 h
  · exact no_excess_18_4_13 h
  · exact no_excess_18_4_14 h
  · exact no_excess_18_4_15 h
  · exact no_excess_18_4_16 h
  · exact no_excess_18_4_17 h

end LeapsInBounds.Proofs.CageThree
