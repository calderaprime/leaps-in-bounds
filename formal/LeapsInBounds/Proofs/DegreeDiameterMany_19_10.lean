module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_19_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_19_10_2
import Mathlib.Tactic

/-!
# `N(19, 10) ≤ M(19, 10) - 102 = 3990522194360`

One pair of window certificates, made for the defect 102, excludes all even defects from 0 to 100
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 100`. -/
theorem no_reg_19_10_range {e : ℕ} (hhi : e ≤ 100) (hpar : e % 2 = 0) :
    ¬ Reg G 19 10 e := by
  have hg : girthOK 19 10 100 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_19_10 bounds_19_10_0_100 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(19, 10) ≤ M(19, 10) - 102 = 3990522194360`. -/
theorem upper_19_10 : DegreeDiameter.UpperBound 19 10 3990522194360 := by
  have ht : 102 ≤ ∑ j ∈ Finset.range 10, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 10 102 3990522194360 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_19_10_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
