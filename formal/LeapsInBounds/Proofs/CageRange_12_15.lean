module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange_12_15_3
import Mathlib.Tactic

/-!
# `n(12, 15) ≥ M(12, 7) + 63 = 23384668`

Every order from the Moore order `M(12, 7) = 23384605` up to the bound is excluded by window
certificates in range form (`CageRange`): 3 pair(s) of certificates and 8 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

/-- `n(12, 15) ≥ M(12, 7) + 63 = 23384668`. -/
theorem lower_12_15 : Cage.LowerBound 12 15 23384668 := by
  refine lower_of_no_excess 12 7 63 23384668 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact x_12_15_0 h
  · exact x_12_15_1 h
  · exact x_12_15_2 h
  · exact x_12_15_3 h
  · exact x_12_15_4 h
  · exact x_12_15_5 h
  · exact x_12_15_6 h
  · exact x_12_15_7 h
  · exact x_12_15_8 h
  · exact x_12_15_9 h
  · exact x_12_15_10 h
  · exact x_12_15_11 h
  · exact x_12_15_12 h
  · exact x_12_15_13 h
  · exact x_12_15_14 h
  · exact x_12_15_15 h
  · exact x_12_15_16 h
  · exact x_12_15_17 h
  · exact x_12_15_18 h
  · exact x_12_15_19 h
  · exact x_12_15_20 h
  · exact x_12_15_21 h
  · exact x_12_15_22 h
  · exact x_12_15_23 h
  · exact x_12_15_24 h
  · exact x_12_15_25 h
  · exact x_12_15_26 h
  · exact x_12_15_27 h
  · exact x_12_15_28 h
  · exact x_12_15_29 h
  · exact x_12_15_30 h
  · exact x_12_15_31 h
  · exact x_12_15_32 h
  · exact x_12_15_33 h
  · exact x_12_15_34 h
  · exact x_12_15_35 h
  · exact x_12_15_36 h
  · exact x_12_15_37 h
  · exact x_12_15_38 h
  · exact x_12_15_39 h
  · exact x_12_15_40 h
  · exact x_12_15_41 h
  · exact x_12_15_42 h
  · exact x_12_15_43 h
  · exact x_12_15_44 h
  · exact x_12_15_45 h
  · exact x_12_15_46 h
  · exact x_12_15_47 h
  · exact x_12_15_48 h
  · exact x_12_15_49 h
  · exact x_12_15_50 h
  · exact x_12_15_51 h
  · exact x_12_15_52 h
  · exact x_12_15_53 h
  · exact x_12_15_54 h
  · exact x_12_15_55 h
  · exact x_12_15_56 h
  · exact x_12_15_57 h
  · exact x_12_15_58 h
  · exact x_12_15_59 h
  · exact x_12_15_60 h
  · exact x_12_15_61 h
  · exact x_12_15_62 h

end LeapsInBounds.Proofs.CageRange
