module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_6
import Mathlib.Tactic

/-!
# `N(9, 9) ≤ M(9, 9) - 44 = 172565606`

3 pairs of window certificates, made for the defects 38, 40, 42, exclude all even defects from 0 to 42
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 42`. -/
theorem no_reg_9_9_range {e : ℕ} (hhi : e ≤ 42) (hpar : e % 2 = 0) :
    ¬ Reg G 9 9 e := by
  have hg : girthOK 9 9 42 = true := by decide +kernel
  rcases Nat.lt_or_ge e 40 with g0 | g0
  · exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_9_9 bounds_9_9_0_38 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 42 with g1 | g1
  · exact no_reg_of_pos_bounds (j := (e - 40) / 2) _ _ _ _ pos_9_9b bounds_9_9_40_40 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := (e - 42) / 2) _ _ _ _ pos_9_9c bounds_9_9_42_42 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(9, 9) ≤ M(9, 9) - 44 = 172565606`. -/
theorem upper_9_9 : DegreeDiameter.UpperBound 9 9 172565606 := by
  have ht : 44 ≤ ∑ j ∈ Finset.range 9, (9 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 9 9 44 172565606 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_9_9_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
