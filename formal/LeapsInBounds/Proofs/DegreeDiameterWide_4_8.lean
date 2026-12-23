module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
public import LeapsInBounds.Proofs.RegularWindowThreeFast
public import LeapsInBounds.Proofs.DegreeDiameterWindow_4_8
import Mathlib.Tactic

/-!
# `N(4, 8) ≤ M(4, 8) - 10 = 13111`

Every order from `M(4, 8)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_4_8_8 : ¬ Reg G 4 8 8 :=
  no_reg_of_cert3F 1000000000
    [(-3307638099, -3294515843), (-2809169294, -2768488745), (-1964462541, -1901174805), (-854223204, -782947556), (382105061, 445892993), (1579674569, 1625056150), (2575806117, 2599404687), (3234110896, 3240569613)]
    ⟨100000000000, [0, 0, 0, 0, 0, 0, 0, 1],
      [[6426535012, 9962496, -10358], [5211489905, -1405644, 8095], [3495092457, -4172282, 8095], [2047947118, -3599368, 8095], [1058421123, -2253286, 7074], [472966939, -1124684, 4217], [171031796, -434387, 1601], [40362352, -106342, 337]], 836⟩
    ⟨10000000000, [0, 0, 0, 0, 0, 0, 0, -1],
      [[-642468178, -997049, 0], [-521110611, 140420, -862], [-349551040, 417300, -483], [-204812897, 360017, -792], [-105833946, 225381, -842], [-47290951, 112506, -449], [-17104945, 43460, -105], [-4038170, 10641, 0]], -835⟩
    (by decide +kernel)

theorem no_reg_4_8_9 : ¬ Reg G 4 8 9 :=
  no_reg_of_cert3F 1000000000
    [(-3308415840, -3293649078), (-2811652431, -2765869684), (-1968400185, -1897172019), (-858707726, -778492644), (378063613, 449845806), (1576786307, 1627850415), (2574299913, 2600851136), (3233698004, 3240964413)]
    ⟨100000000000, [0, 0, 0, 0, 0, 0, 0, 1],
      [[6426565292, 9961402, -6427], [5211497362, -1405786, 7564], [3495098368, -4172650, 7564], [2047951834, -3599684, 7564], [1058433290, -2253630, 7564], [472971358, -1124784, 4210], [171032652, -434421, 1508], [40361810, -106336, 237]], 836⟩
    ⟨100000000000, [0, 0, 0, 0, 0, 0, 0, -1],
      [[-6424174224, -9972212, 0], [-5211634771, 1404321, 0], [-3495097767, 4173672, -12289], [-2047747667, 3600793, -14013], [-1058575906, 2254220, -4922], [-473021667, 1125272, -2780], [-171025653, 434686, -1478], [-40387579, 106432, 0]], -835⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(4, 8) ≤ M(4, 8) - 10 = 13111`. -/
theorem upper_4_8 : DegreeDiameter.UpperBound 4 8 13111 := by
  have ht : 10 ≤ ∑ j ∈ Finset.range 8, (4 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 4 8 10 13111 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_4_8_0 (h.toDefE (by omega))
  · exact no_defE_4_8_1 (h.toDefE (by omega))
  · exact no_defE_4_8_2 (h.toDefE (by omega))
  · exact no_defE_4_8_3 (h.toDefE (by omega))
  · exact no_defE_4_8_4 (h.toDefE (by omega))
  · exact no_reg_4_8_5 h
  · exact no_reg_4_8_6 h
  · exact no_reg_4_8_7 h
  · exact no_reg_4_8_8 h
  · exact no_reg_4_8_9 h

end LeapsInBounds.Proofs.DegreeDiameterWide
