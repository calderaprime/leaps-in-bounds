module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (14, 7)`, part 4
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_14_7_15 : ¬ Reg G 14 7 15 :=
  no_reg_of_cert2 10000000000
    [(-67085284742, -67079387150), (-52469379691, -52450239253), (-29907406111, -29876858355), (-2475723427, -2442307208), (25641514801, 25668391364), (49911368914, 49926424252), (66317298261, 66321588345)]
    ⟨1000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[499816063505665, 3975893985, 6362], [-133989614875, 8439839699, -4455], [-188291695441, -315508070, 6362], [-127884200361, 17967990, -2779], [-197060619523, -1143209, 4395], [-113797005242, 76217, -7], [-225373224244, -5285, -1334]], 36591052⟩
    ⟨1000000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-499816062079404, -3975886444, 2380], [133989551374, -8439828338, 833], [188291733122, 315506941, -5090], [127884192520, -17968096, 2380], [197060620761, 1143207, -4296], [113797004985, -76218, -15], [225373224295, 5285, 1337]], -36591051⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
