module

public import LeapsInBounds.Proofs.DegreeDiameterMany_9_10_1

/-!
# `(d, k) = (9, 10)`: the bounds of the pair for the even defects 0 to 50
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_9_10_0_50 :
    checkBounds 9 10 50 0 2 26 100000000000 win_9_10 c1_9_10 c2_9_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
