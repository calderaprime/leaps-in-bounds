module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_6
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_7
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_8
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_9
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_10
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_11
public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_12
import Mathlib.Tactic

/-!
# `N(8, 10) ≤ M(8, 10) - 28 = 376633637`

6 pairs of window certificates, made for the defects 22, 23, 24, 25, 26, 27, exclude all defects from 0 to 27
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 27`. -/
theorem no_reg_8_10_range {e : ℕ} (hhi : e ≤ 27) :
    ¬ Reg G 8 10 e := by
  have hg : girthOK 8 10 27 = true := by decide +kernel
  rcases Nat.lt_or_ge e 23 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_8_10 bounds_8_10_0_22 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 24 with g1 | g1
  · exact no_reg_of_pos_bounds (j := e - 23) _ _ _ _ pos_8_10b bounds_8_10_23_23 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 25 with g2 | g2
  · exact no_reg_of_pos_bounds (j := e - 24) _ _ _ _ pos_8_10c bounds_8_10_24_24 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 26 with g3 | g3
  · exact no_reg_of_pos_bounds (j := e - 25) _ _ _ _ pos_8_10d bounds_8_10_25_25 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 27 with g4 | g4
  · exact no_reg_of_pos_bounds (j := e - 26) _ _ _ _ pos_8_10e bounds_8_10_26_26 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 27) _ _ _ _ pos_8_10f bounds_8_10_27_27 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(8, 10) ≤ M(8, 10) - 28 = 376633637`. -/
theorem upper_8_10 : DegreeDiameter.UpperBound 8 10 376633637 := by
  have ht : 28 ≤ ∑ j ∈ Finset.range 10, (8 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 8 10 28 376633637 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_8_10_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
