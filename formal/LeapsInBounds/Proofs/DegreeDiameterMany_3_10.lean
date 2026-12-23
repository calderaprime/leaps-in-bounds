module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_3_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_3_10_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_3_10_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_3_10_4
import Mathlib.Tactic

/-!
# `N(3, 10) ≤ M(3, 10) - 10 = 3060`

2 pairs of window certificates, made for the defects 6, 8, exclude all even defects from 0 to 8
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 8`. -/
theorem no_reg_3_10_range {e : ℕ} (hhi : e ≤ 8) (hpar : e % 2 = 0) :
    ¬ Reg G 3 10 e := by
  have hg : girthOK 3 10 8 = true := by decide +kernel
  rcases Nat.lt_or_ge e 8 with g0 | g0
  · exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_3_10 bounds_3_10_0_6 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := (e - 8) / 2) _ _ _ _ pos_3_10b bounds_3_10_8_8 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(3, 10) ≤ M(3, 10) - 10 = 3060`. -/
theorem upper_3_10 : DegreeDiameter.UpperBound 3 10 3060 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 10, (3 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 3 10 10 3060 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_3_10_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
