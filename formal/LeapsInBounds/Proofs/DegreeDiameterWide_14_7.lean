module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_14_7
public import LeapsInBounds.Proofs.DegreeDiameterWide_14_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWide_14_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWide_14_7_3
public import LeapsInBounds.Proofs.DegreeDiameterWide_14_7_4
public import LeapsInBounds.Proofs.DegreeDiameterWide_14_7_5
public import LeapsInBounds.Proofs.DegreeDiameterWide_14_7_6
import Mathlib.Tactic

/-!
# `N(14, 7) ≤ M(14, 7) - 18 = 73206585`

Every order from `M(14, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`).
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(14, 7) ≤ M(14, 7) - 18 = 73206585`. -/
theorem upper_14_7 : DegreeDiameter.UpperBound 14 7 73206585 := by
  have ht : 18 ≤ ∑ j ∈ Finset.range 7, (14 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 14 7 18 73206585 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_14_7_0 (h.toDefE (by omega))
  · exact no_defE_14_7_1 (h.toDefE (by omega))
  · exact no_defE_14_7_2 (h.toDefE (by omega))
  · exact no_defE_14_7_3 (h.toDefE (by omega))
  · exact no_defE_14_7_4 (h.toDefE (by omega))
  · exact no_defE_14_7_5 (h.toDefE (by omega))
  · exact no_defE_14_7_6 (h.toDefE (by omega))
  · exact no_defE_14_7_7 (h.toDefE (by omega))
  · exact no_defE_14_7_8 (h.toDefE (by omega))
  · exact no_defE_14_7_9 (h.toDefE (by omega))
  · exact no_defE_14_7_10 (h.toDefE (by omega))
  · exact no_defE_14_7_11 (h.toDefE (by omega))
  · exact no_defE_14_7_12 (h.toDefE (by omega))
  · exact no_defE_14_7_13 (h.toDefE (by omega))
  · exact no_defE_14_7_14 (h.toDefE (by omega))
  · exact no_reg_14_7_15 h
  · exact no_reg_14_7_16 h
  · exact no_reg_14_7_17 h

end LeapsInBounds.Proofs.DegreeDiameterWide
