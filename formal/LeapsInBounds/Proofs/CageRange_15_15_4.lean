module

public import LeapsInBounds.Proofs.CageRange_15_15_3
import Mathlib.Tactic

/-!
# Window certificates in range form for the cage cell `(15, 15)`, part 4
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem x_15_15_76 : ¬ Excess G 15 7 76 := by
  intro h
  refine no_excess_of_range_cuts_box 1000000000 w_15_15_11 s_15_15_11 p_15_15_11
    [(4706104, 4706105), (15083689, 15083694), (24437313, 24437322), (28569754, 28569762), (26009931, 26009939), (17145662, 17145667), (5678572, 5678572)]
    (by decide +kernel) ?_ h
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 6 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals refine noPoint_split _ _ _ _ _ _ _ 10 (by decide +kernel) fun i2 h2 => ?_
  all_goals interval_cases i2
  all_goals decide +kernel

theorem x_15_15_78 : ¬ Excess G 15 7 78 := by
  intro h
  refine no_excess_of_range_cuts_box 1000000000 w_15_15_11 s_15_15_11 p_15_15_11
    [(4706104, 4706105), (15083689, 15083695), (24437314, 24437322), (28569755, 28569763), (26009932, 26009939), (17145662, 17145667), (5678572, 5678572)]
    (by decide +kernel) ?_ h
  all_goals refine noPoint_split _ _ _ _ _ _ _ 2 (by decide +kernel) fun i0 h0 => ?_
  all_goals interval_cases i0
  all_goals refine noPoint_split _ _ _ _ _ _ _ 7 (by decide +kernel) fun i1 h1 => ?_
  all_goals interval_cases i1
  all_goals refine noPoint_split _ _ _ _ _ _ _ 9 (by decide +kernel) fun i2 h2 => ?_
  all_goals interval_cases i2
  all_goals decide +kernel

end LeapsInBounds.Proofs.CageRange
