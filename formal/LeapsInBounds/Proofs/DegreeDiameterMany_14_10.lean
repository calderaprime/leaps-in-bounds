module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_14_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_14_10_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_14_10_3
import Mathlib.Tactic

/-!
# `N(14, 10) ≤ M(14, 10) - 96 = 160834907061`

One pair of window certificates, made for the defect 95, excludes all defects from 0 to 95
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 95`. -/
theorem no_reg_14_10_range {e : ℕ} (hhi : e ≤ 95) :
    ¬ Reg G 14 10 e := by
  have hg : girthOK 14 10 95 = true := by decide +kernel
  rcases Nat.lt_or_ge e 60 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_14_10 bounds_14_10_0_59 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 60) _ _ _ _ pos_14_10 bounds_14_10_60_95 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(14, 10) ≤ M(14, 10) - 96 = 160834907061`. -/
theorem upper_14_10 : DegreeDiameter.UpperBound 14 10 160834907061 := by
  have ht : 96 ≤ ∑ j ∈ Finset.range 10, (14 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 14 10 96 160834907061 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_14_10_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
