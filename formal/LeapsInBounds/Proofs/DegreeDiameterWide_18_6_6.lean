module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (18, 6)`, part 6
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_18_6_16 : ¬ DefE G 18 6 16 :=
  no_defE_of_cert 1000000000
    [(-7495104044, -7493466366), (-5340316128, -5335246154), (-2118806094, -2111394478), (1573655406, 1580635022), (4984123494, 4988402326), (7383119240, 7384397776)]
    ⟨100000000000000, [1, 0, 1, 0, 1, 0],
      [[49975322057412, 573391568, 1735], [-34803960842, 1199800474, 2864], [-23584397669, -34526367, -1322], [-36424276637, 1508280, 2864], [-20981174295, -73327, 17], [-41650341569, 3776, -645]], 13571320⟩
    ⟨100000000000000, [-1, 0, -1, 0, -1, 0],
      [[-49975321453363, -573394326, 1745], [34803938881, -1199805836, -4292], [23584410763, 34526799, 1745], [36424273905, -1508227, -2968], [20981174434, 73322, 3], [41650341574, -3776, 642]], -13571319⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
