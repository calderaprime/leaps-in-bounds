module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (20, 6)`, part 2
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_20_6_13 : ¬ DefE G 20 6 13 :=
  no_defE_of_cert 10000000000
    [(-79189813724, -79179805378), (-56321548211, -56290469342), (-22220181377, -22174584440), (16790893900, 16833965920), (52779843062, 52806305748), (78078738383, 78086655461)]
    ⟨100000000000000, [1, 0, 1, 0, 1, 0],
      [[49981306926172, 391507344, 629], [-26377055561, 815240750, 1282], [-17860703122, -21038373, -592], [-27605669512, 823175, 1282], [-15887869154, -35847, 6], [-31564590933, 1652, -251]], 26127669⟩
    ⟨100000000000000, [-1, 0, -1, 0, -1, 0],
      [[-49981306701914, -391507860, 767], [26377046558, -815241972, -1891], [17860706221, 21038464, 767], [27605668901, -823164, -1323], [15887869223, 35846, 1], [31564590921, -1652, 250]], -26127668⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
