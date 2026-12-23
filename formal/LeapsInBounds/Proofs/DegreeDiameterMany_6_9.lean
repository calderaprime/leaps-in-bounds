module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowManyBound
public import LeapsInBounds.Proofs.RegularWindowManyGraph
public import LeapsInBounds.Proofs.DegreeDiameterMany_6_9_1
public import LeapsInBounds.Proofs.DegreeDiameterMany_6_9_2
public import LeapsInBounds.Proofs.DegreeDiameterWide_6_9
import Mathlib.Tactic

/-!
# `N(6, 9) ≤ M(6, 9) - 15 = 2929672`

One pair of window certificates, made for the defect 14, excludes all defects from 14 to 14
(`RegularWindowMany`, `RegularWindowManyGraph`). The smaller defects are excluded by
`DegreeDiameterWide.upper_6_9`.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No graph of defect `14 ≤ e ≤ 14`. -/
theorem no_reg_6_9_range {e : ℕ} (hlo : 14 ≤ e) (hhi : e ≤ 14) :
    ¬ Reg G 6 9 e := by
  have hg : girthOK 6 9 14 = true := by decide +kernel
  exact no_reg_of_pos_bounds (j := e - 14) _ _ _ _ pos_6_9 bounds_6_9_14_14 hg
    (by omega) (by omega) hhi

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterMany

open LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks

/-- `N(6, 9) ≤ M(6, 9) - 15 = 2929672`. -/
theorem upper_6_9 : DegreeDiameter.UpperBound 6 9 2929672 := by
  have ht : 15 ≤ ∑ j ∈ Finset.range 9, (6 - 1) ^ j := by decide +kernel
  have hM : moore 6 9 = 2929687 := by decide +kernel
  refine upper_of_no_reg 6 9 15 2929672 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  rcases Nat.lt_or_ge (e) 14 with c | c
  · exact h.false_of_upper DegreeDiameterWide.upper_6_9 (by omega)
  · exact no_reg_6_9_range c (by omega) h

end LeapsInBounds.Proofs.DegreeDiameterMany
