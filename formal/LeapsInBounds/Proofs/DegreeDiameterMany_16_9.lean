module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_6
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_7
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_8
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_9
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_10
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_11
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_12
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_13
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_14
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_15
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_16
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_17
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_18
public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_19
import Mathlib.Tactic

/-!
# `N(16, 9) ≤ M(16, 9) - 69 = 43935267788`

9 pairs of window certificates, made for the defects 60, 61, 62, 63, 64, 65, 66, 67, 68, exclude all defects from 0 to 68
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 68`. -/
theorem no_reg_16_9_range {e : ℕ} (hhi : e ≤ 68) :
    ¬ Reg G 16 9 e := by
  have hg : girthOK 16 9 68 = true := by decide +kernel
  rcases Nat.lt_or_ge e 60 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_16_9 bounds_16_9_0_59 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 61 with g1 | g1
  · exact no_reg_of_pos_bounds (j := e - 60) _ _ _ _ pos_16_9 bounds_16_9_60_60 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 62 with g2 | g2
  · exact no_reg_of_pos_bounds (j := e - 61) _ _ _ _ pos_16_9b bounds_16_9_61_61 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 63 with g3 | g3
  · exact no_reg_of_pos_bounds (j := e - 62) _ _ _ _ pos_16_9c bounds_16_9_62_62 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 64 with g4 | g4
  · exact no_reg_of_pos_bounds (j := e - 63) _ _ _ _ pos_16_9d bounds_16_9_63_63 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 65 with g5 | g5
  · exact no_reg_of_pos_bounds (j := e - 64) _ _ _ _ pos_16_9e bounds_16_9_64_64 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 66 with g6 | g6
  · exact no_reg_of_pos_bounds (j := e - 65) _ _ _ _ pos_16_9f bounds_16_9_65_65 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 67 with g7 | g7
  · exact no_reg_of_pos_bounds (j := e - 66) _ _ _ _ pos_16_9g bounds_16_9_66_66 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 68 with g8 | g8
  · exact no_reg_of_pos_bounds (j := e - 67) _ _ _ _ pos_16_9h bounds_16_9_67_67 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 68) _ _ _ _ pos_16_9i bounds_16_9_68_68 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(16, 9) ≤ M(16, 9) - 69 = 43935267788`. -/
theorem upper_16_9 : DegreeDiameter.UpperBound 16 9 43935267788 := by
  have ht : 69 ≤ ∑ j ∈ Finset.range 9, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 9 69 43935267788 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_16_9_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
