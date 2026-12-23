module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_5_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_5_10_2
import Mathlib.Tactic

/-!
# `N(5, 10) ≤ M(5, 10) - 20 = 1747606`

One pair of window certificates, made for the defect 18, excludes all even defects from 0 to 18
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 18`. -/
theorem no_reg_5_10_range {e : ℕ} (hhi : e ≤ 18) (hpar : e % 2 = 0) :
    ¬ Reg G 5 10 e := by
  have hg : girthOK 5 10 18 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_5_10 bounds_5_10_0_18 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(5, 10) ≤ M(5, 10) - 20 = 1747606`. -/
theorem upper_5_10 : DegreeDiameter.UpperBound 5 10 1747606 := by
  have ht : 20 ≤ ∑ j ∈ Finset.range 10, (5 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 5 10 20 1747606 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_5_10_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
