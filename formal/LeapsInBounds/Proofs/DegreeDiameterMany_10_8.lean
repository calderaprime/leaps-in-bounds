module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_10_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_10_8_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_10_8_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_10_8_4
import Mathlib.Tactic

/-!
# `N(10, 8) ≤ M(10, 8) - 24 = 53808377`

2 pairs of window certificates, made for the defects 24, 23, exclude all defects from 0 to 23
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 23`. -/
theorem no_reg_10_8_range {e : ℕ} (hhi : e ≤ 23) :
    ¬ Reg G 10 8 e := by
  have hg : girthOK 10 8 23 = true := by decide +kernel
  rcases Nat.lt_or_ge e 23 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_10_8 bounds_10_8_0_22 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 23) _ _ _ _ pos_10_8b bounds_10_8_23_23 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(10, 8) ≤ M(10, 8) - 24 = 53808377`. -/
theorem upper_10_8 : DegreeDiameter.UpperBound 10 8 53808377 := by
  have ht : 24 ≤ ∑ j ∈ Finset.range 8, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 8 24 53808377 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_10_8_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
