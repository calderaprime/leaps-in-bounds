module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_10_2
import Mathlib.Tactic

/-!
# `N(12, 10) ≤ M(12, 10) - 55 = 31124909466`

One pair of window certificates, made for the defect 55, excludes all defects from 0 to 54
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 54`. -/
theorem no_reg_12_10_range {e : ℕ} (hhi : e ≤ 54) :
    ¬ Reg G 12 10 e := by
  have hg : girthOK 12 10 54 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_12_10 bounds_12_10_0_54 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(12, 10) ≤ M(12, 10) - 55 = 31124909466`. -/
theorem upper_12_10 : DegreeDiameter.UpperBound 12 10 31124909466 := by
  have ht : 55 ≤ ∑ j ∈ Finset.range 10, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 10 55 31124909466 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_12_10_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
