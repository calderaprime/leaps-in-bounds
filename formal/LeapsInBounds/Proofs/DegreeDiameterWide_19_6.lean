module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_6
public import LeapsInBounds.Proofs.DegreeDiameterWide_19_6_1
public import LeapsInBounds.Proofs.DegreeDiameterWide_19_6_2
import Mathlib.Tactic

/-!
# `N(19, 6) ≤ M(19, 6) - 18 = 38013644`

Every order from `M(19, 6)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(19, 6) ≤ M(19, 6) - 18 = 38013644`. -/
theorem upper_19_6 : DegreeDiameter.UpperBound 19 6 38013644 := by
  have ht : 18 ≤ ∑ j ∈ Finset.range 6, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 6 18 38013644 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_19_6_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_6_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_6_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_6_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_6_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_6_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_6_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_6_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_6_16 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWide
