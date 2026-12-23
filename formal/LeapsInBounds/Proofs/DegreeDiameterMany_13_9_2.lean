module

public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_1

/-!
# `(d, k) = (13, 9)`: the bounds of the pair for the even defects 0 to 24
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_13_9_0_24 :
    checkBounds 13 9 24 0 2 13 100000000000 win_13_9 c1_13_9 c2_13_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
