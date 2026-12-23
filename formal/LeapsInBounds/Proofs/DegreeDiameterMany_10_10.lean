module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_10_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_10_10_2
import Mathlib.Tactic

/-!
# `N(10, 10) ≤ M(10, 10) - 47 = 4358480454`

One pair of window certificates, made for the defect 47, excludes all defects from 0 to 46
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 46`. -/
theorem no_reg_10_10_range {e : ℕ} (hhi : e ≤ 46) :
    ¬ Reg G 10 10 e := by
  have hg : girthOK 10 10 46 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_10_10 bounds_10_10_0_46 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(10, 10) ≤ M(10, 10) - 47 = 4358480454`. -/
theorem upper_10_10 : DegreeDiameter.UpperBound 10 10 4358480454 := by
  have ht : 47 ≤ ∑ j ∈ Finset.range 10, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 10 47 4358480454 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_10_10_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
