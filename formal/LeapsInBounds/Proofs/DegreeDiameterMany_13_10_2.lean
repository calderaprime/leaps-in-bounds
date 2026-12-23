module

public import LeapsInBounds.Proofs.DegreeDiameterMany_13_10_1

/-!
# `(d, k) = (13, 10)`: the bounds of the pair for the even defects 0 to 96
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_13_10_0_96 :
    checkBounds 13 10 96 0 2 49 100000000000 win_13_10 c1_13_10 c2_13_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
