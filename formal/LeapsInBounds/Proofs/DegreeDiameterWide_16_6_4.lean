module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (16, 6)`, part 4
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_16_6_13 : ¬ DefE G 16 6 13 :=
  no_defE_of_cert 1000000000
    [(-7045337712, -7043503583), (-5030159680, -5024502568), (-2008234238, -1999999999), (1462981929, 1470707978), (4673169061, 4677893505), (6932787829, 6934197480)]
    ⟨100000000000000, [1, 0, 1, 0, 1, 0],
      [[49966268590309, 879938626, 3787], [-47540864199, 1852684711, 7041], [-32245874613, -60249178, -3282], [-49752662166, 2978965, 7041], [-28689794852, -163890, 53], [-56895339194, 9566, -1867]], 6505009⟩
    ⟨100000000000000, [-1, 0, -1, 0, -1, 0],
      [[-49966267465194, -879944046, 4429], [47540818173, -1852695965, -10711], [32245901699, 60250231, 4429], [49752655935, -2978849, -7343], [28689795276, 163878, 10], [56895339196, -9566, 1856]], -6505008⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
