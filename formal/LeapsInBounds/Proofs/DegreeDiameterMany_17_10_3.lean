module

public import LeapsInBounds.Proofs.DegreeDiameterMany_17_10_1

/-!
# `(d, k) = (17, 10)`: the bounds of the pair for the even defects 120 to 154
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_17_10_120_154 :
    checkBounds 17 10 154 120 2 18 100000000000 win_17_10 c1_17_10 c2_17_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
