module

public import LeapsInBounds.Proofs.DegreeDiameterMany_17_10_1

/-!
# `(d, k) = (17, 10)`: the bounds of the pair for the even defects 0 to 118
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_17_10_0_118 :
    checkBounds 17 10 154 0 2 60 100000000000 win_17_10 c1_17_10 c2_17_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
