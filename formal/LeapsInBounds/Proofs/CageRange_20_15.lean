module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange_20_15_4
import Mathlib.Tactic

/-!
# `n(20, 15) ≥ M(20, 7) + 83 = 993190904`

Every order from the Moore order `M(20, 7) = 993190821` up to the bound is excluded by window
certificates in range form (`CageRange`): 4 pair(s) of certificates and 8 list(s) of cuts,
each made for one excess and used for a range of smaller ones.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

/-- `n(20, 15) ≥ M(20, 7) + 83 = 993190904`. -/
theorem lower_20_15 : Cage.LowerBound 20 15 993190904 := by
  refine lower_of_no_excess 20 7 83 993190904 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact x_20_15_0 h
  · exact x_20_15_1 h
  · exact x_20_15_2 h
  · exact x_20_15_3 h
  · exact x_20_15_4 h
  · exact x_20_15_5 h
  · exact x_20_15_6 h
  · exact x_20_15_7 h
  · exact x_20_15_8 h
  · exact x_20_15_9 h
  · exact x_20_15_10 h
  · exact x_20_15_11 h
  · exact x_20_15_12 h
  · exact x_20_15_13 h
  · exact x_20_15_14 h
  · exact x_20_15_15 h
  · exact x_20_15_16 h
  · exact x_20_15_17 h
  · exact x_20_15_18 h
  · exact x_20_15_19 h
  · exact x_20_15_20 h
  · exact x_20_15_21 h
  · exact x_20_15_22 h
  · exact x_20_15_23 h
  · exact x_20_15_24 h
  · exact x_20_15_25 h
  · exact x_20_15_26 h
  · exact x_20_15_27 h
  · exact x_20_15_28 h
  · exact x_20_15_29 h
  · exact x_20_15_30 h
  · exact x_20_15_31 h
  · exact x_20_15_32 h
  · exact x_20_15_33 h
  · exact x_20_15_34 h
  · exact x_20_15_35 h
  · exact x_20_15_36 h
  · exact x_20_15_37 h
  · exact x_20_15_38 h
  · exact x_20_15_39 h
  · exact x_20_15_40 h
  · exact x_20_15_41 h
  · exact x_20_15_42 h
  · exact x_20_15_43 h
  · exact x_20_15_44 h
  · exact x_20_15_45 h
  · exact x_20_15_46 h
  · exact x_20_15_47 h
  · exact x_20_15_48 h
  · exact x_20_15_49 h
  · exact x_20_15_50 h
  · exact x_20_15_51 h
  · exact x_20_15_52 h
  · exact x_20_15_53 h
  · exact x_20_15_54 h
  · exact x_20_15_55 h
  · exact x_20_15_56 h
  · exact x_20_15_57 h
  · exact x_20_15_58 h
  · exact x_20_15_59 h
  · exact x_20_15_60 h
  · exact x_20_15_61 h
  · exact x_20_15_62 h
  · exact x_20_15_63 h
  · exact x_20_15_64 h
  · exact x_20_15_65 h
  · exact x_20_15_66 h
  · exact x_20_15_67 h
  · exact x_20_15_68 h
  · exact x_20_15_69 h
  · exact x_20_15_70 h
  · exact x_20_15_71 h
  · exact x_20_15_72 h
  · exact x_20_15_73 h
  · exact x_20_15_74 h
  · exact x_20_15_75 h
  · exact x_20_15_76 h
  · exact x_20_15_77 h
  · exact x_20_15_78 h
  · exact x_20_15_79 h
  · exact x_20_15_80 h
  · exact x_20_15_81 h
  · exact x_20_15_82 h

end LeapsInBounds.Proofs.CageRange
