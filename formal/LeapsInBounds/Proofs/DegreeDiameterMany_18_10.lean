module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_6
import Mathlib.Tactic

/-!
# `N(18, 10) ≤ M(18, 10) - 142 = 2267993137863`

2 pairs of window certificates, made for the defects 143, 145, exclude all defects from 0 to 141
(`RegularWindowMany`, `RegularWindowManyGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `0 ≤ e ≤ 141`. -/
theorem no_reg_18_10_range {e : ℕ} (hhi : e ≤ 141) :
    ¬ Reg G 18 10 e := by
  have hg : girthOK 18 10 141 = true := by decide +kernel
  rcases Nat.lt_or_ge e 60 with g0 | g0
  · exact no_reg_of_pos_bounds (j := e - 0) _ _ _ _ pos_18_10 bounds_18_10_0_59 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 120 with g1 | g1
  · exact no_reg_of_pos_bounds (j := e - 60) _ _ _ _ pos_18_10 bounds_18_10_60_119 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 141 with g2 | g2
  · exact no_reg_of_pos_bounds (j := e - 120) _ _ _ _ pos_18_10 bounds_18_10_120_140 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := e - 141) _ _ _ _ pos_18_10b bounds_18_10_141_141 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(18, 10) ≤ M(18, 10) - 142 = 2267993137863`. -/
theorem upper_18_10 : DegreeDiameter.UpperBound 18 10 2267993137863 := by
  have ht : 142 ≤ ∑ j ∈ Finset.range 10, (18 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 18 10 142 2267993137863 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  exact no_reg_18_10_range (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
