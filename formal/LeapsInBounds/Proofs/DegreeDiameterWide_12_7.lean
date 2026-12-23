module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_12_7
public import LeapsInBounds.Proofs.DegreeDiameterWide_12_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWide_12_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWide_12_7_3
public import LeapsInBounds.Proofs.DegreeDiameterWide_12_7_4
import Mathlib.Tactic

/-!
# `N(12, 7) ≤ M(12, 7) - 18 = 23384587`

Every order from `M(12, 7)` down to the bound is excluded by a window certificate (see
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

/-- `N(12, 7) ≤ M(12, 7) - 18 = 23384587`. -/
theorem upper_12_7 : DegreeDiameter.UpperBound 12 7 23384587 := by
  have ht : 18 ≤ ∑ j ∈ Finset.range 7, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 7 18 23384587 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_12_7_0 (h.toDefE (by omega))
  · exact no_defE_12_7_1 (h.toDefE (by omega))
  · exact no_defE_12_7_2 (h.toDefE (by omega))
  · exact no_defE_12_7_3 (h.toDefE (by omega))
  · exact no_defE_12_7_4 (h.toDefE (by omega))
  · exact no_defE_12_7_5 (h.toDefE (by omega))
  · exact no_defE_12_7_6 (h.toDefE (by omega))
  · exact no_defE_12_7_7 (h.toDefE (by omega))
  · exact no_defE_12_7_8 (h.toDefE (by omega))
  · exact no_defE_12_7_9 (h.toDefE (by omega))
  · exact no_defE_12_7_10 (h.toDefE (by omega))
  · exact no_defE_12_7_11 (h.toDefE (by omega))
  · exact no_defE_12_7_12 (h.toDefE (by omega))
  · exact no_reg_12_7_13 h
  · exact no_reg_12_7_14 h
  · exact no_reg_12_7_15 h
  · exact no_reg_12_7_16 h
  · exact no_reg_12_7_17 h

end LeapsInBounds.Proofs.DegreeDiameterWide
