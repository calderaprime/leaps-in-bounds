module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange_17_15_6
import Mathlib.Tactic

/-!
# `n(17, 15) ≥ M(17, 7) + 88 = 304226938`

Every order from the Moore order `M(17, 7) = 304226850` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 8 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

/-- `n(17, 15) ≥ M(17, 7) + 88 = 304226938`. -/
theorem lower_17_15 : Cage.LowerBound 17 15 304226938 := by
  refine lower_of_no_excess_odd 17 7 88 304226938 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact x_17_15_0 h
  · exact absurd even (by decide)
  · exact x_17_15_2 h
  · exact absurd even (by decide)
  · exact x_17_15_4 h
  · exact absurd even (by decide)
  · exact x_17_15_6 h
  · exact absurd even (by decide)
  · exact x_17_15_8 h
  · exact absurd even (by decide)
  · exact x_17_15_10 h
  · exact absurd even (by decide)
  · exact x_17_15_12 h
  · exact absurd even (by decide)
  · exact x_17_15_14 h
  · exact absurd even (by decide)
  · exact x_17_15_16 h
  · exact absurd even (by decide)
  · exact x_17_15_18 h
  · exact absurd even (by decide)
  · exact x_17_15_20 h
  · exact absurd even (by decide)
  · exact x_17_15_22 h
  · exact absurd even (by decide)
  · exact x_17_15_24 h
  · exact absurd even (by decide)
  · exact x_17_15_26 h
  · exact absurd even (by decide)
  · exact x_17_15_28 h
  · exact absurd even (by decide)
  · exact x_17_15_30 h
  · exact absurd even (by decide)
  · exact x_17_15_32 h
  · exact absurd even (by decide)
  · exact x_17_15_34 h
  · exact absurd even (by decide)
  · exact x_17_15_36 h
  · exact absurd even (by decide)
  · exact x_17_15_38 h
  · exact absurd even (by decide)
  · exact x_17_15_40 h
  · exact absurd even (by decide)
  · exact x_17_15_42 h
  · exact absurd even (by decide)
  · exact x_17_15_44 h
  · exact absurd even (by decide)
  · exact x_17_15_46 h
  · exact absurd even (by decide)
  · exact x_17_15_48 h
  · exact absurd even (by decide)
  · exact x_17_15_50 h
  · exact absurd even (by decide)
  · exact x_17_15_52 h
  · exact absurd even (by decide)
  · exact x_17_15_54 h
  · exact absurd even (by decide)
  · exact x_17_15_56 h
  · exact absurd even (by decide)
  · exact x_17_15_58 h
  · exact absurd even (by decide)
  · exact x_17_15_60 h
  · exact absurd even (by decide)
  · exact x_17_15_62 h
  · exact absurd even (by decide)
  · exact x_17_15_64 h
  · exact absurd even (by decide)
  · exact x_17_15_66 h
  · exact absurd even (by decide)
  · exact x_17_15_68 h
  · exact absurd even (by decide)
  · exact x_17_15_70 h
  · exact absurd even (by decide)
  · exact x_17_15_72 h
  · exact absurd even (by decide)
  · exact x_17_15_74 h
  · exact absurd even (by decide)
  · exact x_17_15_76 h
  · exact absurd even (by decide)
  · exact x_17_15_78 h
  · exact absurd even (by decide)
  · exact x_17_15_80 h
  · exact absurd even (by decide)
  · exact x_17_15_82 h
  · exact absurd even (by decide)
  · exact x_17_15_84 h
  · exact absurd even (by decide)
  · exact x_17_15_86 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
