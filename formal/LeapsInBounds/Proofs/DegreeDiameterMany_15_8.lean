module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_15_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_15_8_2
import Mathlib.Tactic

/-!
# `N(15, 8) ≤ M(15, 8) - 38 = 1702833488`

One pair of window certificates, made for the defect 36, excludes all even defects from 0 to 36
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 36`. -/
theorem no_reg_15_8_range {e : ℕ} (hhi : e ≤ 36) (hpar : e % 2 = 0) :
    ¬ Reg G 15 8 e := by
  have hg : girthOK 15 8 36 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_15_8 bounds_15_8_0_36 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(15, 8) ≤ M(15, 8) - 38 = 1702833488`. -/
theorem upper_15_8 : DegreeDiameter.UpperBound 15 8 1702833488 := by
  have ht : 38 ≤ ∑ j ∈ Finset.range 8, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 8 38 1702833488 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_15_8_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
