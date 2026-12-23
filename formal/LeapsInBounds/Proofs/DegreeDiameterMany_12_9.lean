module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_6
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_7
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_8
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_9
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_10
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_11
public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_12
import Mathlib.Tactic

/-!
# `N(12, 9) ≤ M(12, 9) - 37 = 2829537192`

6 pairs of window certificates, made for the defects 31, 32, 33, 34, 35, 36, exclude all defects from 0 to 36
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 36`. -/
theorem no_reg_12_9_range {e : ℕ} (hhi : e ≤ 36) :
    ¬ Reg G 12 9 e := by
  have hg : girthOK 12 9 36 = true := by decide +kernel
  rcases Nat.lt_or_ge e 32 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_12_9 bounds_12_9_0_31 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 33 with g1 | g1
  · exact no_reg_of_pos_bounds (j := e - 32) _ _ _ _ pos_12_9b bounds_12_9_32_32 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 34 with g2 | g2
  · exact no_reg_of_pos_bounds (j := e - 33) _ _ _ _ pos_12_9c bounds_12_9_33_33 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 35 with g3 | g3
  · exact no_reg_of_pos_bounds (j := e - 34) _ _ _ _ pos_12_9d bounds_12_9_34_34 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 36 with g4 | g4
  · exact no_reg_of_pos_bounds (j := e - 35) _ _ _ _ pos_12_9e bounds_12_9_35_35 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 36) _ _ _ _ pos_12_9f bounds_12_9_36_36 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(12, 9) ≤ M(12, 9) - 37 = 2829537192`. -/
theorem upper_12_9 : DegreeDiameter.UpperBound 12 9 2829537192 := by
  have ht : 37 ≤ ∑ j ∈ Finset.range 9, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 9 37 2829537192 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_12_9_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
