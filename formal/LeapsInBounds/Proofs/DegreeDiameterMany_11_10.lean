module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_11_10_2
import Mathlib.Tactic

/-!
# `N(11, 10) ≤ M(11, 10) - 80 = 12222222142`

One pair of window certificates, made for the defect 80, excludes all even defects from 0 to 78
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 78`. -/
theorem no_reg_11_10_range {e : ℕ} (hhi : e ≤ 78) (hpar : e % 2 = 0) :
    ¬ Reg G 11 10 e := by
  have hg : girthOK 11 10 78 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_11_10 bounds_11_10_0_78 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(11, 10) ≤ M(11, 10) - 80 = 12222222142`. -/
theorem upper_11_10 : DegreeDiameter.UpperBound 11 10 12222222142 := by
  have ht : 80 ≤ ∑ j ∈ Finset.range 10, (11 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 11 10 80 12222222142 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_11_10_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
