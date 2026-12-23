module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_6
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_7
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_8
import Mathlib.Tactic

/-!
# `N(11, 9) ≤ M(11, 9) - 36 = 1222222186`

4 pairs of window certificates, made for the defects 28, 30, 32, 34, exclude all even defects from 0 to 34
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 34`. -/
theorem no_reg_11_9_range {e : ℕ} (hhi : e ≤ 34) (hpar : e % 2 = 0) :
    ¬ Reg G 11 9 e := by
  have hg : girthOK 11 9 34 = true := by decide +kernel
  rcases Nat.lt_or_ge e 30 with g0 | g0
  · exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_11_9 bounds_11_9_0_28 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 32 with g1 | g1
  · exact no_reg_of_pos_bounds (j := (e - 30) / 2) _ _ _ _ pos_11_9b bounds_11_9_30_30 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 34 with g2 | g2
  · exact no_reg_of_pos_bounds (j := (e - 32) / 2) _ _ _ _ pos_11_9c bounds_11_9_32_32 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := (e - 34) / 2) _ _ _ _ pos_11_9d bounds_11_9_34_34 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(11, 9) ≤ M(11, 9) - 36 = 1222222186`. -/
theorem upper_11_9 : DegreeDiameter.UpperBound 11 9 1222222186 := by
  have ht : 36 ≤ ∑ j ∈ Finset.range 9, (11 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 11 9 36 1222222186 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_11_9_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
