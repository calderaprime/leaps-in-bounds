module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_15_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_15_9_2
import Mathlib.Tactic

/-!
# `N(15, 9) ≤ M(15, 9) - 70 = 23839669296`

One pair of window certificates, made for the defect 68, excludes all even defects from 0 to 68
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 68`. -/
theorem no_reg_15_9_range {e : ℕ} (hhi : e ≤ 68) (hpar : e % 2 = 0) :
    ¬ Reg G 15 9 e := by
  have hg : girthOK 15 9 68 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_15_9 bounds_15_9_0_68 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(15, 9) ≤ M(15, 9) - 70 = 23839669296`. -/
theorem upper_15_9 : DegreeDiameter.UpperBound 15 9 23839669296 := by
  have ht : 70 ≤ ∑ j ∈ Finset.range 9, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 9 70 23839669296 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_15_9_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
