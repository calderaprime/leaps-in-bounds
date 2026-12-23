module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (18, 6)`, part 4
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_18_6_14 : ¬ DefE G 18 6 14 :=
  no_defE_of_cert 1000000000
    [(-7495001832, -7493568864), (-5339999505, -5335563279), (-2118342933, -2111857772), (1574091804, 1580198967), (4984391129, 4988135107), (7383199229, 7384317948)]
    ⟨100000000000000, [1, 0, 1, 0, 1, 0],
      [[49975322050933, 573391406, 1544], [-34803966611, 1199800362, 2864], [-23584395091, -34526375, -1326], [-36424282353, 1508282, 2864], [-20981174329, -73327, 17], [-41650340279, 3777, -645]], 13571321⟩
    ⟨100000000000000, [-1, 0, -1, 0, -1, 0],
      [[-49975321535656, -573393333, 1746], [34803947311, -1199804456, -4292], [23584405648, 34526708, 1746], [36424280100, -1508242, -2968], [20981174473, 73323, 3], [41650340277, -3776, 642]], -13571320⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
