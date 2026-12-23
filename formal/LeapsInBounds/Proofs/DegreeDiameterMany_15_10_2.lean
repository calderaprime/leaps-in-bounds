module

public import LeapsInBounds.Proofs.DegreeDiameterMany_15_10_1

/-!
# `(d, k) = (15, 10)`: the bounds of the pair for the even defects 0 to 102
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_15_10_0_102 :
    checkBounds 15 10 102 0 2 52 100000000000 win_15_10 c1_15_10 c2_15_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
