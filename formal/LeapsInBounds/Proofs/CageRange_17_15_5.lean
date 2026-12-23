module

public import LeapsInBounds.Proofs.CageRange_17_15_4
import Mathlib.Tactic

/-!
# Window certificates in range form for the cage cell `(17, 15)`, part 5
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem x_17_15_82 : ¬ Excess G 17 7 82 := by
  intro h
  refine no_excess_of_range_cuts_box 1000000000 w_17_15_9 s_17_15_9 p_17_15_9
    [(11628943, 11628944), (37613281, 37613287), (61430874, 61430883), (72000775, 72000783), (65222234, 65222242), (42471571, 42471576), (13859237, 13859237)]
    (by decide +kernel) ?_ h
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals refine noPoint_split _ _ _ _ _ _ _ 10 (by decide +kernel) fun i2 h2 => ?_
  all_goals interval_cases i2
  all_goals decide +kernel

theorem x_17_15_84 : ¬ Excess G 17 7 84 := by
  intro h
  refine no_excess_of_range_cuts_box 1000000000 w_17_15_9 s_17_15_9 p_17_15_9
    [(11628943, 11628944), (37613282, 37613287), (61430874, 61430884), (72000775, 72000783), (65222235, 65222242), (42471571, 42471576), (13859237, 13859237)]
    (by decide +kernel) ?_ h
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals refine noPoint_split _ _ _ _ _ _ _ 11 (by decide +kernel) fun i2 h2 => ?_
  all_goals interval_cases i2
  all_goals decide +kernel

end LeapsInBounds.Proofs.CageRange
