module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_8_2
import Mathlib.Tactic

/-!
# `N(17, 8) ≤ M(17, 8) - 46 = 4867629556`

One pair of window certificates, made for the defect 44, excludes all even defects from 0 to 44
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 44`. -/
theorem no_reg_17_8_range {e : ℕ} (hhi : e ≤ 44) (hpar : e % 2 = 0) :
    ¬ Reg G 17 8 e := by
  have hg : girthOK 17 8 44 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_17_8 bounds_17_8_0_44 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(17, 8) ≤ M(17, 8) - 46 = 4867629556`. -/
theorem upper_17_8 : DegreeDiameter.UpperBound 17 8 4867629556 := by
  have ht : 46 ≤ ∑ j ∈ Finset.range 8, (17 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 17 8 46 4867629556 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_17_8_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
