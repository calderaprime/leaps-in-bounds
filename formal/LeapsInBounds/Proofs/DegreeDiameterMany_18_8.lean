module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_18_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_18_8_2
import Mathlib.Tactic

/-!
# `N(18, 8) ≤ M(18, 8) - 44 = 7847727077`

One pair of window certificates, made for the defect 43, excludes all defects from 0 to 43
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 43`. -/
theorem no_reg_18_8_range {e : ℕ} (hhi : e ≤ 43) :
    ¬ Reg G 18 8 e := by
  have hg : girthOK 18 8 43 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_18_8 bounds_18_8_0_43 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(18, 8) ≤ M(18, 8) - 44 = 7847727077`. -/
theorem upper_18_8 : DegreeDiameter.UpperBound 18 8 7847727077 := by
  have ht : 44 ≤ ∑ j ∈ Finset.range 8, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 8 44 7847727077 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_18_8_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
