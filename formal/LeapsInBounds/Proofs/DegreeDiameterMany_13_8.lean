module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_8_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_8_2
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_8_3
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_8_4
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_8_5
public import LeapsInBounds.Proofs.DegreeDiameterMany_13_8_6
import Mathlib.Tactic

/-!
# `N(13, 8) ≤ M(13, 8) - 34 = 508160152`

3 pairs of window certificates, made for the defects 28, 30, 32, exclude all even defects from 0 to 32
(`RegularWindowMany`, `RegularWindowManyGraph`). The odd defects are excluded by parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of even defect `0 ≤ e ≤ 32`. -/
theorem no_reg_13_8_range {e : ℕ} (hhi : e ≤ 32) (hpar : e % 2 = 0) :
    ¬ Reg G 13 8 e := by
  have hg : girthOK 13 8 32 = true := by decide +kernel
  rcases Nat.lt_or_ge e 30 with g0 | g0
  · exact no_reg_of_pos_bounds (j := (e - 0) / 2) _ _ _ _ pos_13_8 bounds_13_8_0_28 hg
      (by omega) (by omega) hhi
  rcases Nat.lt_or_ge e 32 with g1 | g1
  · exact no_reg_of_pos_bounds (j := (e - 30) / 2) _ _ _ _ pos_13_8b bounds_13_8_30_30 hg
      (by omega) (by omega) hhi
  exact no_reg_of_pos_bounds (j := (e - 32) / 2) _ _ _ _ pos_13_8c bounds_13_8_32_32 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(13, 8) ≤ M(13, 8) - 34 = 508160152`. -/
theorem upper_13_8 : DegreeDiameter.UpperBound 13 8 508160152 := by
  have ht : 34 ≤ ∑ j ∈ Finset.range 8, (13 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 13 8 34 508160152 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  obtain ⟨r, rfl⟩ := even
  exact no_reg_13_8_range (by omega) (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
