module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_9_10_2
import Mathlib.Tactic

/-!
# `N(9, 10) ≤ M(9, 10) - 52 = 1380525150`

One pair of window certificates, made for the defect 50, excludes all even defects from 0 to 50
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 50`. -/
theorem no_reg_9_10_range {e : ℕ} (hhi : e ≤ 50) (hpar : e % 2 = 0) :
    ¬ Reg G 9 10 e := by
  have hg : girthOK 9 10 50 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_9_10 bounds_9_10_0_50 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(9, 10) ≤ M(9, 10) - 52 = 1380525150`. -/
theorem upper_9_10 : DegreeDiameter.UpperBound 9 10 1380525150 := by
  have ht : 52 ≤ ∑ j ∈ Finset.range 10, (9 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 9 10 52 1380525150 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_9_10_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
