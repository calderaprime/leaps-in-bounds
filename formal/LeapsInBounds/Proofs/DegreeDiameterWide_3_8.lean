module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWide_3_8_1
public import LeapsInBounds.Proofs.DegreeDiameterWide_3_8_2
import Mathlib.Tactic

/-!
# `N(3, 8) ≤ M(3, 8) - 8 = 758`

Every order from `M(3, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(3, 8) ≤ M(3, 8) - 8 = 758`. -/
theorem upper_3_8 : DegreeDiameter.UpperBound 3 8 758 := by
  have ht : 8 ≤ ∑ j ∈ Finset.range 8, (3 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 3 8 8 758 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_3_8_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_3_8_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_3_8_4 h
  · exact absurd even (by decide)
  · exact no_reg_3_8_6 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWide
