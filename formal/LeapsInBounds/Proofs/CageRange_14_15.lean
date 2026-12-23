module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange_14_15_2
import Mathlib.Tactic

/-!
# `n(14, 15) ≥ M(14, 7) + 65 = 73206668`

Every order from the Moore order `M(14, 7) = 73206603` up to the bound is excluded by window
certificates in range form (`CageRange`): 3 pair(s) of certificates and 7 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

/-- `n(14, 15) ≥ M(14, 7) + 65 = 73206668`. -/
theorem lower_14_15 : Cage.LowerBound 14 15 73206668 := by
  refine lower_of_no_excess 14 7 65 73206668 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact x_14_15_0 h
  · exact x_14_15_1 h
  · exact x_14_15_2 h
  · exact x_14_15_3 h
  · exact x_14_15_4 h
  · exact x_14_15_5 h
  · exact x_14_15_6 h
  · exact x_14_15_7 h
  · exact x_14_15_8 h
  · exact x_14_15_9 h
  · exact x_14_15_10 h
  · exact x_14_15_11 h
  · exact x_14_15_12 h
  · exact x_14_15_13 h
  · exact x_14_15_14 h
  · exact x_14_15_15 h
  · exact x_14_15_16 h
  · exact x_14_15_17 h
  · exact x_14_15_18 h
  · exact x_14_15_19 h
  · exact x_14_15_20 h
  · exact x_14_15_21 h
  · exact x_14_15_22 h
  · exact x_14_15_23 h
  · exact x_14_15_24 h
  · exact x_14_15_25 h
  · exact x_14_15_26 h
  · exact x_14_15_27 h
  · exact x_14_15_28 h
  · exact x_14_15_29 h
  · exact x_14_15_30 h
  · exact x_14_15_31 h
  · exact x_14_15_32 h
  · exact x_14_15_33 h
  · exact x_14_15_34 h
  · exact x_14_15_35 h
  · exact x_14_15_36 h
  · exact x_14_15_37 h
  · exact x_14_15_38 h
  · exact x_14_15_39 h
  · exact x_14_15_40 h
  · exact x_14_15_41 h
  · exact x_14_15_42 h
  · exact x_14_15_43 h
  · exact x_14_15_44 h
  · exact x_14_15_45 h
  · exact x_14_15_46 h
  · exact x_14_15_47 h
  · exact x_14_15_48 h
  · exact x_14_15_49 h
  · exact x_14_15_50 h
  · exact x_14_15_51 h
  · exact x_14_15_52 h
  · exact x_14_15_53 h
  · exact x_14_15_54 h
  · exact x_14_15_55 h
  · exact x_14_15_56 h
  · exact x_14_15_57 h
  · exact x_14_15_58 h
  · exact x_14_15_59 h
  · exact x_14_15_60 h
  · exact x_14_15_61 h
  · exact x_14_15_62 h
  · exact x_14_15_63 h
  · exact x_14_15_64 h

end LeapsInBounds.Proofs.CageRange
