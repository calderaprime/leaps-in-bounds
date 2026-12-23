module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_9_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_9_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_9_4
import Mathlib.Tactic

/-!
# `N(17, 9) ≤ M(17, 9) - 84 = 77882073550`

2 pairs of window certificates, made for the defects 80, 82, exclude all even defects from 0 to 82
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 82`. -/
theorem no_reg_17_9_range {e : ℕ} (hhi : e ≤ 82) (hpar : e % 2 = 0) :
    ¬ Reg G 17 9 e := by
  have hg : girthOK 17 9 82 = true := by decide +kernel
  rcases Nat.lt_or_ge e 82 with g0 | g0
  · exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_17_9 bounds_17_9_0_80 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := (e - 82) / 2) _ _ _ _ pos_17_9b bounds_17_9_82_82 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(17, 9) ≤ M(17, 9) - 84 = 77882073550`. -/
theorem upper_17_9 : DegreeDiameter.UpperBound 17 9 77882073550 := by
  have ht : 84 ≤ ∑ j ∈ Finset.range 9, (17 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 17 9 84 77882073550 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_17_9_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
