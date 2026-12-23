module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_8_2
import Mathlib.Tactic

/-!
# `N(9, 8) ≤ M(9, 8) - 28 = 21570678`

One pair of window certificates, made for the defect 26, excludes all even defects from 0 to 26
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 26`. -/
theorem no_reg_9_8_range {e : ℕ} (hhi : e ≤ 26) (hpar : e % 2 = 0) :
    ¬ Reg G 9 8 e := by
  have hg : girthOK 9 8 26 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_9_8 bounds_9_8_0_26 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(9, 8) ≤ M(9, 8) - 28 = 21570678`. -/
theorem upper_9_8 : DegreeDiameter.UpperBound 9 8 21570678 := by
  have ht : 28 ≤ ∑ j ∈ Finset.range 8, (9 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 9 8 28 21570678 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_9_8_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
