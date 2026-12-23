module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_7_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_7_8_2
import Mathlib.Tactic

/-!
# `N(7, 8) ≤ M(7, 8) - 20 = 2351442`

One pair of window certificates, made for the defect 18, excludes all even defects from 0 to 18
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 18`. -/
theorem no_reg_7_8_range {e : ℕ} (hhi : e ≤ 18) (hpar : e % 2 = 0) :
    ¬ Reg G 7 8 e := by
  have hg : girthOK 7 8 18 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_7_8 bounds_7_8_0_18 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(7, 8) ≤ M(7, 8) - 20 = 2351442`. -/
theorem upper_7_8 : DegreeDiameter.UpperBound 7 8 2351442 := by
  have ht : 20 ≤ ∑ j ∈ Finset.range 8, (7 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 7 8 20 2351442 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_7_8_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
