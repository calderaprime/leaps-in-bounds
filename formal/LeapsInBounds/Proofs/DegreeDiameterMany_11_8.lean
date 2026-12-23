module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_8_2
import Mathlib.Tactic

/-!
# `N(11, 8) ≤ M(11, 8) - 32 = 122222190`

One pair of window certificates, made for the defect 32, excludes all even defects from 0 to 30
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 30`. -/
theorem no_reg_11_8_range {e : ℕ} (hhi : e ≤ 30) (hpar : e % 2 = 0) :
    ¬ Reg G 11 8 e := by
  have hg : girthOK 11 8 30 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_11_8 bounds_11_8_0_30 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(11, 8) ≤ M(11, 8) - 32 = 122222190`. -/
theorem upper_11_8 : DegreeDiameter.UpperBound 11 8 122222190 := by
  have ht : 32 ≤ ∑ j ∈ Finset.range 8, (11 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 11 8 32 122222190 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_11_8_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
