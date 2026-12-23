module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_7
public import LeapsInBounds.Proofs.DegreeDiameterWide_10_7_1
public import LeapsInBounds.Proofs.DegreeDiameterWide_10_7_2
public import LeapsInBounds.Proofs.DegreeDiameterWide_10_7_3
public import LeapsInBounds.Proofs.DegreeDiameterWide_10_7_4
public import LeapsInBounds.Proofs.DegreeDiameterWide_10_7_5
public import LeapsInBounds.Proofs.DegreeDiameterWide_10_7_6
import Mathlib.Tactic

/-!
# `N(10, 7) ≤ M(10, 7) - 18 = 5978693`

Every order from `M(10, 7)` down to the bound is excluded by a window certificate (see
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

/-- `N(10, 7) ≤ M(10, 7) - 18 = 5978693`. -/
theorem upper_10_7 : DegreeDiameter.UpperBound 10 7 5978693 := by
  have ht : 18 ≤ ∑ j ∈ Finset.range 7, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 7 18 5978693 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_7_0 (h.toDefE (by omega))
  · exact no_defE_10_7_1 (h.toDefE (by omega))
  · exact no_defE_10_7_2 (h.toDefE (by omega))
  · exact no_defE_10_7_3 (h.toDefE (by omega))
  · exact no_defE_10_7_4 (h.toDefE (by omega))
  · exact no_defE_10_7_5 (h.toDefE (by omega))
  · exact no_defE_10_7_6 (h.toDefE (by omega))
  · exact no_defE_10_7_7 (h.toDefE (by omega))
  · exact no_defE_10_7_8 (h.toDefE (by omega))
  · exact no_defE_10_7_9 (h.toDefE (by omega))
  · exact no_defE_10_7_10 (h.toDefE (by omega))
  · exact no_reg_10_7_11 h
  · exact no_reg_10_7_12 h
  · exact no_reg_10_7_13 h
  · exact no_reg_10_7_14 h
  · exact no_reg_10_7_15 h
  · exact no_reg_10_7_16 h
  · exact no_reg_10_7_17 h

end LeapsInBounds.Proofs.DegreeDiameterWide
