module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_10_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_10_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_17_10_3
import Mathlib.Tactic

/-!
# `N(17, 10) ≤ M(17, 10) - 156 = 1246113177990`

One pair of window certificates, made for the defect 154, excludes all even defects from 0 to 154
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 154`. -/
theorem no_reg_17_10_range {e : ℕ} (hhi : e ≤ 154) (hpar : e % 2 = 0) :
    ¬ Reg G 17 10 e := by
  have hg : girthOK 17 10 154 = true := by decide +kernel
  rcases Nat.lt_or_ge e 120 with g0 | g0
  · exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_17_10 bounds_17_10_0_118 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := (e - 120) / 2) _ _ _ _ pos_17_10 bounds_17_10_120_154 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(17, 10) ≤ M(17, 10) - 156 = 1246113177990`. -/
theorem upper_17_10 : DegreeDiameter.UpperBound 17 10 1246113177990 := by
  have ht : 156 ≤ ∑ j ∈ Finset.range 10, (17 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 17 10 156 1246113177990 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_17_10_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
