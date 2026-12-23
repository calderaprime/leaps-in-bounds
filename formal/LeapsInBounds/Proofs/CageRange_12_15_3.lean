module

public import LeapsInBounds.Proofs.CageRange_12_15_2
import Mathlib.Tactic

/-!
# Window certificates in range form for the cage cell `(12, 15)`, part 3
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem x_12_15_62 : ¬ Excess G 12 7 62 := by
  intro h
  refine no_excess_of_range_cuts_box 1000000000 w_12_15_11 s_12_15_11 p_12_15_11
    [(929894, 929894), (2920936, 2920941), (4649674, 4649681), (5404321, 5404328), (4969031, 4969037), (3360737, 3360741), (1150060, 1150060)]
    (by decide +kernel) ?_ h
  all_goals refine noPoint_split _ _ _ _ _ _ _ 1 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals decide +kernel

end LeapsInBounds.Proofs.CageRange
