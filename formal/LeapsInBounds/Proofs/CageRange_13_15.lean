module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange_13_15_2
import Mathlib.Tactic

/-!
# `n(13, 15) ≥ M(13, 7) + 66 = 42346748`

Every order from the Moore order `M(13, 7) = 42346682` up to the bound is excluded by window
certificates in range form (`CageRange`): 3 pair(s) of certificates and 6 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

/-- `n(13, 15) ≥ M(13, 7) + 66 = 42346748`. -/
theorem lower_13_15 : Cage.LowerBound 13 15 42346748 := by
  refine lower_of_no_excess_odd 13 7 66 42346748 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact x_13_15_0 h
  · exact absurd even (by decide)
  · exact x_13_15_2 h
  · exact absurd even (by decide)
  · exact x_13_15_4 h
  · exact absurd even (by decide)
  · exact x_13_15_6 h
  · exact absurd even (by decide)
  · exact x_13_15_8 h
  · exact absurd even (by decide)
  · exact x_13_15_10 h
  · exact absurd even (by decide)
  · exact x_13_15_12 h
  · exact absurd even (by decide)
  · exact x_13_15_14 h
  · exact absurd even (by decide)
  · exact x_13_15_16 h
  · exact absurd even (by decide)
  · exact x_13_15_18 h
  · exact absurd even (by decide)
  · exact x_13_15_20 h
  · exact absurd even (by decide)
  · exact x_13_15_22 h
  · exact absurd even (by decide)
  · exact x_13_15_24 h
  · exact absurd even (by decide)
  · exact x_13_15_26 h
  · exact absurd even (by decide)
  · exact x_13_15_28 h
  · exact absurd even (by decide)
  · exact x_13_15_30 h
  · exact absurd even (by decide)
  · exact x_13_15_32 h
  · exact absurd even (by decide)
  · exact x_13_15_34 h
  · exact absurd even (by decide)
  · exact x_13_15_36 h
  · exact absurd even (by decide)
  · exact x_13_15_38 h
  · exact absurd even (by decide)
  · exact x_13_15_40 h
  · exact absurd even (by decide)
  · exact x_13_15_42 h
  · exact absurd even (by decide)
  · exact x_13_15_44 h
  · exact absurd even (by decide)
  · exact x_13_15_46 h
  · exact absurd even (by decide)
  · exact x_13_15_48 h
  · exact absurd even (by decide)
  · exact x_13_15_50 h
  · exact absurd even (by decide)
  · exact x_13_15_52 h
  · exact absurd even (by decide)
  · exact x_13_15_54 h
  · exact absurd even (by decide)
  · exact x_13_15_56 h
  · exact absurd even (by decide)
  · exact x_13_15_58 h
  · exact absurd even (by decide)
  · exact x_13_15_60 h
  · exact absurd even (by decide)
  · exact x_13_15_62 h
  · exact absurd even (by decide)
  · exact x_13_15_64 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
