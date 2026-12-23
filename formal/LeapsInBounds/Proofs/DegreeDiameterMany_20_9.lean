module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_6
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_7
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_8
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_9
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_10
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_11
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_12
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_13
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_14
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_15
import Mathlib.Tactic

/-!
# `N(20, 9) ≤ M(20, 9) - 46 = 358541886375`

6 pairs of window certificates, made for the defects 43, 38, 40, 42, 44, 45, exclude all defects from 0 to 45
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 45`. -/
theorem no_reg_20_9_range {e : ℕ} (hhi : e ≤ 45) :
    ¬ Reg G 20 9 e := by
  have hg : girthOK 20 9 45 = true := by decide +kernel
  rcases Nat.lt_or_ge e 38 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_20_9 bounds_20_9_0_37 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 39 with g1 | g1
  · exact no_reg_of_pos_bounds (j := e - 38) _ _ _ _ pos_20_9b bounds_20_9_38_38 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 40 with g2 | g2
  · exact no_reg_of_pos_bounds (j := e - 39) _ _ _ _ pos_20_9 bounds_20_9_39_39 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 41 with g3 | g3
  · exact no_reg_of_pos_bounds (j := e - 40) _ _ _ _ pos_20_9c bounds_20_9_40_40 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 42 with g4 | g4
  · exact no_reg_of_pos_bounds (j := e - 41) _ _ _ _ pos_20_9 bounds_20_9_41_41 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 43 with g5 | g5
  · exact no_reg_of_pos_bounds (j := e - 42) _ _ _ _ pos_20_9d bounds_20_9_42_42 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 44 with g6 | g6
  · exact no_reg_of_pos_bounds (j := e - 43) _ _ _ _ pos_20_9 bounds_20_9_43_43 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 45 with g7 | g7
  · exact no_reg_of_pos_bounds (j := e - 44) _ _ _ _ pos_20_9e bounds_20_9_44_44 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 45) _ _ _ _ pos_20_9f bounds_20_9_45_45 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(20, 9) ≤ M(20, 9) - 46 = 358541886375`. -/
theorem upper_20_9 : DegreeDiameter.UpperBound 20 9 358541886375 := by
  have ht : 46 ≤ ∑ j ∈ Finset.range 9, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 9 46 358541886375 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_20_9_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
