module

public import LeapsInBounds.Proofs.DegreeDiameterMany_5_10_1

/-!
# `(d, k) = (5, 10)`: the bounds of the pair for the even defects 0 to 18
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_5_10_0_18 :
    checkBounds 5 10 18 0 2 10 10000000000 win_5_10 c1_5_10 c2_5_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
