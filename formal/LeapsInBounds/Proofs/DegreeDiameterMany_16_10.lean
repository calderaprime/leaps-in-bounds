module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_10_2
import Mathlib.Tactic

/-!
# `N(16, 10) ≤ M(16, 10) - 60 = 659029017797`

One pair of window certificates, made for the defect 61, excludes all defects from 0 to 59
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 59`. -/
theorem no_reg_16_10_range {e : ℕ} (hhi : e ≤ 59) :
    ¬ Reg G 16 10 e := by
  have hg : girthOK 16 10 59 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_16_10 bounds_16_10_0_59 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(16, 10) ≤ M(16, 10) - 60 = 659029017797`. -/
theorem upper_16_10 : DegreeDiameter.UpperBound 16 10 659029017797 := by
  have ht : 60 ≤ ∑ j ∈ Finset.range 10, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 10 60 659029017797 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_16_10_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
