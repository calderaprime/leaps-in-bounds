module

public import LeapsInBounds.Proofs.DegreeDiameterMany_17_9_1

/-!
# `(d, k) = (17, 9)`: the bounds of the pair for the even defects 0 to 80
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_17_9_0_80 :
    checkBounds 17 9 80 0 2 41 100000000000 win_17_9 c1_17_9 c2_17_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
