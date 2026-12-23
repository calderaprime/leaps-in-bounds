module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (14, 6)`, part 4
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_14_6_15 : ¬ Reg G 14 6 15 :=
  no_reg_of_cert2 1000000000
    [(-6565105023, -6562048776), (-4700310604, -4690927645), (-1892256670, -1878671801), (1342736122, 1355426570), (4339588443, 4347325309), (6450969750, 6453274326)]
    ⟨1000000000000000, [1, 0, 1, 0, 1, 0],
      [[499517853146075, 14336760456, 56099, 0], [-678950319214, 30430725407, 56098, 0], [-461089584614, -1137340924, -203848, 0], [-710509588535, 64808066, 56097, -1238], [-410300837538, -4091125, -135497, 39], [-812595586328, 276790, -202244, -43], [0, 0, -6961, 0], [0, 0, -10176, 0]], 2813255⟩
    ⟨10000000000000, [-1, 0, -1, 0, -1, 0],
      [[-4995178106501, -143357041, 1262], [6789499586, -304308783, -3016], [4610919791, 11376136, 1262], [7105094413, -647802, -2055], [4103009119, 41032, 4], [8125955888, -2763, 625]], -2813254⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
