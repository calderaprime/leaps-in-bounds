module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (18, 6)`, part 2
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_18_6_12 : ¬ DefE G 18 6 12 :=
  no_defE_of_cert 10000000000
    [(-74948996001, -74936713426), (-53396828483, -53358803706), (-21178797641, -21123210570), (15745281801, 15797628887), (49846587372, 49878678598), (73832792080, 73842381089)]
    ⟨100000000000000, [1, 0, 1, 0, 1, 0],
      [[49975322045243, 573391263, 1341], [-34803972339, 1199800281, 2865], [-23584392499, -34526376, -1331], [-36424288071, 1508285, 2865], [-20981174363, -73328, 17], [-41650338989, 3777, -645]], 13571322⟩
    ⟨100000000000000, [-1, 0, -1, 0, -1, 0],
      [[-49975321605673, -573392442, 1752], [34803954494, -1199803226, -4282], [23584400131, 34526627, 1752], [36424286432, -1508256, -2969], [20981174523, 73325, 3], [41650338969, -3776, 642]], -13571321⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
