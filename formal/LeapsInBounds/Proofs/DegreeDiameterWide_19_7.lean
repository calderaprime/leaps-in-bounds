module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
public import LeapsInBounds.Proofs.RegularWindowThreeFast
public import LeapsInBounds.Proofs.DegreeDiameterWindow_19_7
import Mathlib.Tactic

/-!
# `N(19, 7) ≤ M(19, 7) - 40 = 684245878`

Every order from `M(19, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_19_7_38 : ¬ Reg G 19 7 38 :=
  no_reg_of_cert3F 10000000000
    [(-78840080428, -78834592368), (-61443164489, -61425184737), (-34761774984, -34732750335), (-2486226452, -2454147965), (30488423917, 30514427910), (58897067104, 58911710955), (78081053242, 78085238630)]
    ⟨10000000000000000000000, [1, 0, 1, 0, 1, 0, 1],
      [[5000694655730517612608, -11109701260028855, -103], [505025699028351909, -23187018892462381, -812479337], [711383014655602033, 630935962284581, -4313662431], [481891653383108536, -26048101689210, 543450], [744544946063711409, 1196430312047, -3401981305], [428680042301375741, -60857016984, -501713258], [851343017010423339, 4, 7], [0, 0, -46443675], [0, -161177183, -26240220], [0, 0, 0], [0, 0, -68963], [0, 0, -4490]], 342167321⟩
    ⟨10000000000000000000000, [-1, 0, -1, 0, -1, 0, -1],
      [[-5000694655220423466164, 11109695648446709, -372], [-505025674313142386, 23187007740512994, -5207364973], [-711382963038771526, -630954322166521, -303], [-481891657066976199, 26028817078676, -5201915195], [-744544944162322047, -1216002427728, -844867736], [-428680042536589426, 41257534503, -709874397], [-851343016977792472, -19599160336, -506459266], [0, 0, -37030163], [0, -927677740, 0], [0, 0, -2686655], [0, 0, -466496], [0, 0, -2626]], -342167320⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(19, 7) ≤ M(19, 7) - 40 = 684245878`. -/
theorem upper_19_7 : DegreeDiameter.UpperBound 19 7 684245878 := by
  have ht : 40 ≤ ∑ j ∈ Finset.range 7, (19 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 19 7 40 684245878 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_19_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_16 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_19_7_18 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_19_7_20 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_22 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_24 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_26 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_28 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_30 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_32 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_34 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_36 h
  · exact absurd even (by decide)
  · exact no_reg_19_7_38 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWide
