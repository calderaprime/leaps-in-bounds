module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_18_6
public import LeapsInBounds.Proofs.DegreeDiameterWide_18_6_1
public import LeapsInBounds.Proofs.DegreeDiameterWide_18_6_2
public import LeapsInBounds.Proofs.DegreeDiameterWide_18_6_3
public import LeapsInBounds.Proofs.DegreeDiameterWide_18_6_4
public import LeapsInBounds.Proofs.DegreeDiameterWide_18_6_5
public import LeapsInBounds.Proofs.DegreeDiameterWide_18_6_6
import Mathlib.Tactic

/-!
# `N(18, 6) ≤ M(18, 6) - 17 = 27154748`

Every order from `M(18, 6)` down to the bound is excluded by a window certificate (see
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

/-- `N(18, 6) ≤ M(18, 6) - 17 = 27154748`. -/
theorem upper_18_6 : DegreeDiameter.UpperBound 18 6 27154748 := by
  have ht : 17 ≤ ∑ j ∈ Finset.range 6, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 6 17 27154748 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_18_6_0 (h.toDefE (by omega))
  · exact no_defE_18_6_1 (h.toDefE (by omega))
  · exact no_defE_18_6_2 (h.toDefE (by omega))
  · exact no_defE_18_6_3 (h.toDefE (by omega))
  · exact no_defE_18_6_4 (h.toDefE (by omega))
  · exact no_defE_18_6_5 (h.toDefE (by omega))
  · exact no_defE_18_6_6 (h.toDefE (by omega))
  · exact no_defE_18_6_7 (h.toDefE (by omega))
  · exact no_defE_18_6_8 (h.toDefE (by omega))
  · exact no_defE_18_6_9 (h.toDefE (by omega))
  · exact no_defE_18_6_10 (h.toDefE (by omega))
  · exact no_defE_18_6_11 (h.toDefE (by omega))
  · exact no_defE_18_6_12 (h.toDefE (by omega))
  · exact no_defE_18_6_13 (h.toDefE (by omega))
  · exact no_defE_18_6_14 (h.toDefE (by omega))
  · exact no_defE_18_6_15 (h.toDefE (by omega))
  · exact no_defE_18_6_16 (h.toDefE (by omega))

end LeapsInBounds.Proofs.DegreeDiameterWide
