module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_8_7
public import LeapsInBounds.Proofs.DegreeDiameterWide_8_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWide_8_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWide_8_7_3
public import LeapsInBounds.Proofs.DegreeDiameterWide_8_7_4
import Mathlib.Tactic

/-!
# `N(8, 7) ≤ M(8, 7) - 16 = 1098041`

Every order from `M(8, 7)` down to the bound is excluded by a window certificate (see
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

/-- `N(8, 7) ≤ M(8, 7) - 16 = 1098041`. -/
theorem upper_8_7 : DegreeDiameter.UpperBound 8 7 1098041 := by
  have ht : 16 ≤ ∑ j ∈ Finset.range 7, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 7 16 1098041 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_8_7_0 (h.toDefE (by omega))
  · exact no_defE_8_7_1 (h.toDefE (by omega))
  · exact no_defE_8_7_2 (h.toDefE (by omega))
  · exact no_defE_8_7_3 (h.toDefE (by omega))
  · exact no_defE_8_7_4 (h.toDefE (by omega))
  · exact no_defE_8_7_5 (h.toDefE (by omega))
  · exact no_defE_8_7_6 (h.toDefE (by omega))
  · exact no_defE_8_7_7 (h.toDefE (by omega))
  · exact no_defE_8_7_8 (h.toDefE (by omega))
  · exact no_reg_8_7_9 h
  · exact no_reg_8_7_10 h
  · exact no_reg_8_7_11 h
  · exact no_reg_8_7_12 h
  · exact no_reg_8_7_13 h
  · exact no_reg_8_7_14 h
  · exact no_reg_8_7_15 h

end LeapsInBounds.Proofs.DegreeDiameterWide
