module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_6
import Mathlib.Tactic

/-!
# `N(7, 10) ≤ M(7, 10) - 38 = 84652608`

3 pairs of window certificates, made for the defects 32, 34, 36, exclude all even defects from 0 to 36
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 36`. -/
theorem no_reg_7_10_range {e : ℕ} (hhi : e ≤ 36) (hpar : e % 2 = 0) :
    ¬ Reg G 7 10 e := by
  have hg : girthOK 7 10 36 = true := by decide +kernel
  rcases Nat.lt_or_ge e 34 with g0 | g0
  · exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_7_10 bounds_7_10_0_32 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 36 with g1 | g1
  · exact no_reg_of_pos_bounds (j := (e - 34) / 2) _ _ _ _ pos_7_10b bounds_7_10_34_34 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := (e - 36) / 2) _ _ _ _ pos_7_10c bounds_7_10_36_36 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(7, 10) ≤ M(7, 10) - 38 = 84652608`. -/
theorem upper_7_10 : DegreeDiameter.UpperBound 7 10 84652608 := by
  have ht : 38 ≤ ∑ j ∈ Finset.range 10, (7 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 7 10 38 84652608 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_7_10_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
