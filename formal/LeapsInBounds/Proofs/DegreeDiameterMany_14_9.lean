module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_14_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_14_9_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_14_9_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_14_9_4
import Mathlib.Tactic

/-!
# `N(14, 9) ≤ M(14, 9) - 52 = 12371915883`

2 pairs of window certificates, made for the defects 50, 51, exclude all defects from 0 to 51
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 51`. -/
theorem no_reg_14_9_range {e : ℕ} (hhi : e ≤ 51) :
    ¬ Reg G 14 9 e := by
  have hg : girthOK 14 9 51 = true := by decide +kernel
  rcases Nat.lt_or_ge e 51 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_14_9 bounds_14_9_0_50 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 51) _ _ _ _ pos_14_9b bounds_14_9_51_51 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(14, 9) ≤ M(14, 9) - 52 = 12371915883`. -/
theorem upper_14_9 : DegreeDiameter.UpperBound 14 9 12371915883 := by
  have ht : 52 ≤ ∑ j ∈ Finset.range 9, (14 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 14 9 52 12371915883 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_14_9_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
