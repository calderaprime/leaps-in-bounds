module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (16, 6)`, part 6
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_16_6_15 : ¬ DefE G 16 6 15 :=
  no_defE_of_cert 1000000000
    [(-7045478530, -7043362226), (-5030594379, -5024066938), (-2008867529, -1999366478), (1462387294, 1471301971), (4672805258, 4678256543), (6932679247, 6934305768)]
    ⟨100000000000000, [1, 0, 1, 0, 1, 0],
      [[49966268607889, 879938758, 4417], [-47540850207, 1852684986, 7037], [-32245880891, -60249169, -3264], [-49752648141, 2978957, 7037], [-28689794747, -163887, 53], [-56895342926, 9566, -1867]], 6505008⟩
    ⟨100000000000000, [-1, 0, -1, 0, -1, 0],
      [[-49966267259402, -879946944, 4426], [47540796336, -1852700075, -10707], [32245915459, 60250536, 4426], [49752640441, -2978801, -7343], [28689795171, 163873, 10], [56895342954, -9565, 1856]], -6505007⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
