module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange_18_15_2
import Mathlib.Tactic

/-!
# `n(18, 15) ≥ M(18, 7) + 66 = 461631073`

Every order from the Moore order `M(18, 7) = 461631007` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 6 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

/-- `n(18, 15) ≥ M(18, 7) + 66 = 461631073`. -/
theorem lower_18_15 : Cage.LowerBound 18 15 461631073 := by
  refine lower_of_no_excess 18 7 66 461631073 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact x_18_15_0 h
  · exact x_18_15_1 h
  · exact x_18_15_2 h
  · exact x_18_15_3 h
  · exact x_18_15_4 h
  · exact x_18_15_5 h
  · exact x_18_15_6 h
  · exact x_18_15_7 h
  · exact x_18_15_8 h
  · exact x_18_15_9 h
  · exact x_18_15_10 h
  · exact x_18_15_11 h
  · exact x_18_15_12 h
  · exact x_18_15_13 h
  · exact x_18_15_14 h
  · exact x_18_15_15 h
  · exact x_18_15_16 h
  · exact x_18_15_17 h
  · exact x_18_15_18 h
  · exact x_18_15_19 h
  · exact x_18_15_20 h
  · exact x_18_15_21 h
  · exact x_18_15_22 h
  · exact x_18_15_23 h
  · exact x_18_15_24 h
  · exact x_18_15_25 h
  · exact x_18_15_26 h
  · exact x_18_15_27 h
  · exact x_18_15_28 h
  · exact x_18_15_29 h
  · exact x_18_15_30 h
  · exact x_18_15_31 h
  · exact x_18_15_32 h
  · exact x_18_15_33 h
  · exact x_18_15_34 h
  · exact x_18_15_35 h
  · exact x_18_15_36 h
  · exact x_18_15_37 h
  · exact x_18_15_38 h
  · exact x_18_15_39 h
  · exact x_18_15_40 h
  · exact x_18_15_41 h
  · exact x_18_15_42 h
  · exact x_18_15_43 h
  · exact x_18_15_44 h
  · exact x_18_15_45 h
  · exact x_18_15_46 h
  · exact x_18_15_47 h
  · exact x_18_15_48 h
  · exact x_18_15_49 h
  · exact x_18_15_50 h
  · exact x_18_15_51 h
  · exact x_18_15_52 h
  · exact x_18_15_53 h
  · exact x_18_15_54 h
  · exact x_18_15_55 h
  · exact x_18_15_56 h
  · exact x_18_15_57 h
  · exact x_18_15_58 h
  · exact x_18_15_59 h
  · exact x_18_15_60 h
  · exact x_18_15_61 h
  · exact x_18_15_62 h
  · exact x_18_15_63 h
  · exact x_18_15_64 h
  · exact x_18_15_65 h

end LeapsInBounds.Proofs.CageRange
