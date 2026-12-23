module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
public import LeapsInBounds.Proofs.RegularWindowThreeFast
public import LeapsInBounds.Proofs.DegreeDiameterWindow_10_9
import Mathlib.Tactic

/-!
# `N(10, 9) ≤ M(10, 9) - 22 = 484275589`

Every order from `M(10, 9)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`).
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_10_9_20 : ¬ Reg G 10 9 20 :=
  no_reg_of_cert3F 100000000000
    [(-573242337321, -573227539082), (-494265242204, -494214432322), (-368046303441, -367956724149), (-204748255707, -204633675758), (-19547720381, -19429940060), (169056972592, 169157036676), (341558565994, 341627455268), (479806417344, 479841500330), (569127366224, 569136855998)]
    ⟨1000000000000000000000, [1, -1, 1, -1, 1, -1, 1, -1, 1],
      [[120692989703389969, -3685082790360986, -7], [92043222251667524, -8043013481017996, -202575952], [122471429563237884, 428958624726179, -573861440], [89676756941490231, -35082500215416, -2], [125509420051788524, 3212666806335, -655114831], [85609448984271210, -310421811482, -55926875], [131346725055774684, 30535071143, -456475258], [76215680376538498, -3419731856, -137777053], [150268432377447568, 0, 2], [0, 0, -26432136], [0, -35629042, -13006770], [0, 0, 0], [0, 0, -65189], [0, 0, -11306]], 50773⟩
    ⟨100000000000000000000, [-1, 1, -1, 1, -1, 1, -1, 1, -1],
      [[-12069295287090188, 368508381301849, -2], [-9204322060315501, 804301334168535, -84301941], [-12247142273843131, -42895964870864, -2], [-8967675787509181, 3508120809932, -86389148], [-12550941941358924, -321403781130, -10602927], [-8560944914302374, 30903837479, -65703658], [-13134672500671585, -3191870244, -18042117], [-7621568038832569, 203567727, -16949384], [-15026843237482156, -138400212, -13805975], [0, 0, -1762919], [0, -11814967, 0], [0, 0, -254741], [0, 0, -40250], [0, 0, 0], [0, 0, -142]], -50772⟩
    (by decide +kernel)

theorem no_reg_10_9_21 : ¬ Reg G 10 9 21 :=
  no_reg_of_cert3F 100000000000
    [(-573242707129, -573227168978), (-494266512088, -494213161711), (-368048542571, -367954484313), (-204751120083, -204630811135), (-19550665035, -19426995696), (169054470687, 169159537977), (341556843461, 341629177200), (479805540084, 479842377219), (569127128924, 569137093187)]
    ⟨1000000000000000000, [1, 0, 1, 0, 1, 0, 1, 0, 1],
      [[500060346499862879, -1842541756279, 136419], [46021612045107, -4021507178396, 70793], [61235713900220, 214479444292, -200745], [44838378866822, -17541089614, 136419], [62754709700191, 1606483933, -207239], [42804724631552, -155049884, 99691], [65673362378055, 15427897, -139968], [38107840190662, -1549540, 338], [75134216259994, 160335, 71719]], 242163181⟩
    ⟨1000000000000000000, [-1, 0, -1, 0, -1, 0, -1, 0, -1],
      [[-500060346428242238, 1842542271976, 256093], [-46021617325075, 4021508440178, -204145], [-61235707974949, -214479623259, 256093], [-44838379874916, 17541091396, -162890], [-62754709521430, -1606489498, 215211], [-42804724664338, 155049340, -102193], [-65673362368002, -15427545, 140739], [-38107840194704, 1549515, -531], [-75134216258904, -160329, -71678]], -242163180⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(10, 9) ≤ M(10, 9) - 22 = 484275589`. -/
theorem upper_10_9 : DegreeDiameter.UpperBound 10 9 484275589 := by
  have ht : 22 ≤ ∑ j ∈ Finset.range 9, (10 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 10 9 22 484275589 (by omega) (by omega) ht (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_defE_10_9_0 (h.toDefE (by omega))
  · exact no_defE_10_9_1 (h.toDefE (by omega))
  · exact no_defE_10_9_2 (h.toDefE (by omega))
  · exact no_defE_10_9_3 (h.toDefE (by omega))
  · exact no_defE_10_9_4 (h.toDefE (by omega))
  · exact no_defE_10_9_5 (h.toDefE (by omega))
  · exact no_defE_10_9_6 (h.toDefE (by omega))
  · exact no_defE_10_9_7 (h.toDefE (by omega))
  · exact no_defE_10_9_8 (h.toDefE (by omega))
  · exact no_defE_10_9_9 (h.toDefE (by omega))
  · exact no_defE_10_9_10 (h.toDefE (by omega))
  · exact no_reg_10_9_11 h
  · exact no_reg_10_9_12 h
  · exact no_reg_10_9_13 h
  · exact no_reg_10_9_14 h
  · exact no_reg_10_9_15 h
  · exact no_reg_10_9_16 h
  · exact no_reg_10_9_17 h
  · exact no_reg_10_9_18 h
  · exact no_reg_10_9_19 h
  · exact no_reg_10_9_20 h
  · exact no_reg_10_9_21 h

end LeapsInBounds.Proofs.DegreeDiameterWide
