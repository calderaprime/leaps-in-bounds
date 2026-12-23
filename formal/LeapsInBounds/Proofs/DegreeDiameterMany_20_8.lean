module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_6
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_7
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_8
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_9
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_10
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_11
public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_12
import Mathlib.Tactic

/-!
# `N(20, 8) ≤ M(20, 8) - 45 = 18870625556`

5 pairs of window certificates, made for the defects 42, 39, 41, 43, 44, exclude all defects from 0 to 44
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 44`. -/
theorem no_reg_20_8_range {e : ℕ} (hhi : e ≤ 44) :
    ¬ Reg G 20 8 e := by
  have hg : girthOK 20 8 44 = true := by decide +kernel
  rcases Nat.lt_or_ge e 39 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_20_8 bounds_20_8_0_38 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 40 with g1 | g1
  · exact no_reg_of_pos_bounds (j := e - 39) _ _ _ _ pos_20_8b bounds_20_8_39_39 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 41 with g2 | g2
  · exact no_reg_of_pos_bounds (j := e - 40) _ _ _ _ pos_20_8 bounds_20_8_40_40 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 42 with g3 | g3
  · exact no_reg_of_pos_bounds (j := e - 41) _ _ _ _ pos_20_8c bounds_20_8_41_41 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 43 with g4 | g4
  · exact no_reg_of_pos_bounds (j := e - 42) _ _ _ _ pos_20_8 bounds_20_8_42_42 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 44 with g5 | g5
  · exact no_reg_of_pos_bounds (j := e - 43) _ _ _ _ pos_20_8d bounds_20_8_43_43 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 44) _ _ _ _ pos_20_8e bounds_20_8_44_44 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(20, 8) ≤ M(20, 8) - 45 = 18870625556`. -/
theorem upper_20_8 : DegreeDiameter.UpperBound 20 8 18870625556 := by
  have ht : 45 ≤ ∑ j ∈ Finset.range 8, (20 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 20 8 45 18870625556 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_20_8_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
