module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (14, 7)`, part 6
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_14_7_17 : ¬ Reg G 14 7 17 :=
  no_reg_of_cert2 10000000000
    [(-67085677575, -67078993636), (-52470655021, -52448962521), (-29909442221, -29874821425), (-2477951394, -2440079674), (25639722445, 25670182553), (49910364738, 49927427455), (66317012090, 66321874186)]
    ⟨1000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[499816063681140, 3975896228, 6354], [-133989626133, 8439843349, -4456], [-188291675749, -315508362, 6354], [-127884206682, 17967959, -2779], [-197060610801, -1143204, 4395], [-113797005234, 76216, -7], [-225373226913, -5284, -1334]], 36591051⟩
    ⟨1000000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-499816062070917, -3975886814, 2397], [133989556133, -8439829011, 1008], [188291722119, 315506930, -5146], [127884197612, -17968087, 2397], [197060612080, 1143200, -4301], [113797004976, -76218, -14], [225373226967, 5285, 1337]], -36591050⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
