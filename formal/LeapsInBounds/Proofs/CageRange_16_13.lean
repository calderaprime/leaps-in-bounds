module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange_16_13_2
import Mathlib.Tactic

/-!
# `n(16, 13) ≥ M(16, 6) + 53 = 13017910`

Every order from the Moore order `M(16, 6) = 13017857` up to the bound is excluded by window
certificates in range form (`CageRange`): 3 pair(s) of certificates and 15 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

/-- `n(16, 13) ≥ M(16, 6) + 53 = 13017910`. -/
theorem lower_16_13 : Cage.LowerBound 16 13 13017910 := by
  refine lower_of_no_excess 16 6 53 13017910 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact x_16_13_0 h
  · exact x_16_13_1 h
  · exact x_16_13_2 h
  · exact x_16_13_3 h
  · exact x_16_13_4 h
  · exact x_16_13_5 h
  · exact x_16_13_6 h
  · exact x_16_13_7 h
  · exact x_16_13_8 h
  · exact x_16_13_9 h
  · exact x_16_13_10 h
  · exact x_16_13_11 h
  · exact x_16_13_12 h
  · exact x_16_13_13 h
  · exact x_16_13_14 h
  · exact x_16_13_15 h
  · exact x_16_13_16 h
  · exact x_16_13_17 h
  · exact x_16_13_18 h
  · exact x_16_13_19 h
  · exact x_16_13_20 h
  · exact x_16_13_21 h
  · exact x_16_13_22 h
  · exact x_16_13_23 h
  · exact x_16_13_24 h
  · exact x_16_13_25 h
  · exact x_16_13_26 h
  · exact x_16_13_27 h
  · exact x_16_13_28 h
  · exact x_16_13_29 h
  · exact x_16_13_30 h
  · exact x_16_13_31 h
  · exact x_16_13_32 h
  · exact x_16_13_33 h
  · exact x_16_13_34 h
  · exact x_16_13_35 h
  · exact x_16_13_36 h
  · exact x_16_13_37 h
  · exact x_16_13_38 h
  · exact x_16_13_39 h
  · exact x_16_13_40 h
  · exact x_16_13_41 h
  · exact x_16_13_42 h
  · exact x_16_13_43 h
  · exact x_16_13_44 h
  · exact x_16_13_45 h
  · exact x_16_13_46 h
  · exact x_16_13_47 h
  · exact x_16_13_48 h
  · exact x_16_13_49 h
  · exact x_16_13_50 h
  · exact x_16_13_51 h
  · exact x_16_13_52 h

end LeapsInBounds.Proofs.CageRange
