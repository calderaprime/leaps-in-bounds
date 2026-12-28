module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowThree
public import LeapsInBounds.Proofs.CageRange_16_11
public import LeapsInBounds.Proofs.CageThree_16_11_1
public import LeapsInBounds.Proofs.CageThree_16_11_2
public import LeapsInBounds.Proofs.CageThree_16_11_3
public import LeapsInBounds.Proofs.CageThree_16_11_4
public import LeapsInBounds.Proofs.CageThree_16_11_5
public import LeapsInBounds.Proofs.CageThree_16_11_6
import Mathlib.Tactic

/-!
# `n(16, 11) ≥ M(16, 5) + 26 = 867883`

`CageRange_16_11` proves `n(16, 11) ≥ M(16, 5) + 18`. The orders `M(16, 5) + e`, `18 ≤ e < 26`, are excluded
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

/-- `n(16, 11) ≥ M(16, 5) + 26 = 867883`. -/
theorem lower_16_11 : Cage.LowerBound 16 11 867883 := by
  refine lower_of_prior 16 5 18 26 867875 867883 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_16_11 fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact no_excess_16_5_18 h
  · exact no_excess_16_5_19 h
  · exact no_excess_16_5_20 h
  · exact no_excess_16_5_21 h
  · exact no_excess_16_5_22 h
  · exact no_excess_16_5_23 h
  · exact no_excess_16_5_24 h
  · exact no_excess_16_5_25 h

end LeapsInBounds.Proofs.CageThree
