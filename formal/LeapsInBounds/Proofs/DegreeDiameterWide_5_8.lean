module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
public import LeapsInBounds.Proofs.RegularWindowThreeFast
public import LeapsInBounds.Proofs.DegreeDiameterWindow_5_8
import Mathlib.Tactic

/-!
# `N(5, 8) ≤ M(5, 8) - 12 = 109214`

Every order from `M(5, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_5_8_10 : ¬ Reg G 5 8 10 :=
  no_reg_of_cert3F 1000000000
    [(-3803521614, -3797833678), (-3201773514, -3183687111), (-2212063284, -2183207848), (-929864348, -896807541), (487748616, 517645541), (1855300930, 1876707709), (2989935421, 3001109659), (3738623259, 3741687804)]
    ⟨10000000000000, [1, 0, 1, 0, 1, 0, 1, 0],
      [[3392226416456, -22887725340, 0], [-1615177811315, 29062764500, 65273], [-1599878344929, -25170551072, -122844], [-1610350807221, -8134816743, 0], [-1600726545663, 8205472755, -173778], [493282439199, 1930068, -27327], [-19542142757, -1930068, -75345], [-37802407443, 0, -185337], [0, 0, 0], [0, -161115, 0], [0, 0, -6407], [0, 0, 0], [-8223011695, 0, 0], [0, 0, 0], [0, 0, 0], [-452305, 0, 0]], 54445⟩
    ⟨10000000000000, [-1, 0, -1, 0, -1, 0, -1, 0],
      [[-4986856012318, -1777850456, 14407], [20541503581, -4398154884, -239344], [26335761124, 504571130, 12977], [31532041057, -93353167, -344206], [21908694571, 20122108, -65990], [32990171222, -7075853, -258522], [19542176680, -648304, -191382], [37802392324, 0, 14404], [0, 0, -60983], [0, -160910, -33442], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [-835134, 0, 0]], -54444⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(5, 8) ≤ M(5, 8) - 12 = 109214`. -/
theorem upper_5_8 : DegreeDiameter.UpperBound 5 8 109214 := by
  have ht : 12 ≤ ∑ j ∈ Finset.range 8, (5 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 5 8 12 109214 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_5_8_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_8_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_5_8_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_5_8_6 h
  · exact absurd even (by decide)
  · exact no_reg_5_8_8 h
  · exact absurd even (by decide)
  · exact no_reg_5_8_10 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWide
