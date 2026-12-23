module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_19_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_19_9_2
import Mathlib.Tactic

/-!
# `N(19, 9) ≤ M(19, 9) - 94 = 221695677376`

One pair of window certificates, made for the defect 94, excludes all even defects from 0 to 92
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 92`. -/
theorem no_reg_19_9_range {e : ℕ} (hhi : e ≤ 92) (hpar : e % 2 = 0) :
    ¬ Reg G 19 9 e := by
  have hg : girthOK 19 9 92 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_19_9 bounds_19_9_0_92 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(19, 9) ≤ M(19, 9) - 94 = 221695677376`. -/
theorem upper_19_9 : DegreeDiameter.UpperBound 19 9 221695677376 := by
  have ht : 94 ≤ ∑ j ∈ Finset.range 9, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 9 94 221695677376 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_19_9_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
