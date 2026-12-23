module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_6
import Mathlib.Tactic

/-!
# `N(13, 9) ≤ M(13, 9) - 30 = 6097922204`

3 pairs of window certificates, made for the defects 24, 26, 28, exclude all even defects from 0 to 28
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 28`. -/
theorem no_reg_13_9_range {e : ℕ} (hhi : e ≤ 28) (hpar : e % 2 = 0) :
    ¬ Reg G 13 9 e := by
  have hg : girthOK 13 9 28 = true := by decide +kernel
  rcases Nat.lt_or_ge e 26 with g0 | g0
  · exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_13_9 bounds_13_9_0_24 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 28 with g1 | g1
  · exact no_reg_of_pos_bounds (j := (e - 26) / 2) _ _ _ _ pos_13_9b bounds_13_9_26_26 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := (e - 28) / 2) _ _ _ _ pos_13_9c bounds_13_9_28_28 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(13, 9) ≤ M(13, 9) - 30 = 6097922204`. -/
theorem upper_13_9 : DegreeDiameter.UpperBound 13 9 6097922204 := by
  have ht : 30 ≤ ∑ j ∈ Finset.range 9, (13 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 13 9 30 6097922204 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_13_9_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
