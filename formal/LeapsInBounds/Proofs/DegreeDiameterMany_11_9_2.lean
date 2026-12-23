module

public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_1

/-!
# `(d, k) = (11, 9)`: the bounds of the pair for the even defects 0 to 28
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_11_9_0_28 :
    checkBounds 11 9 28 0 2 15 100000000000 win_11_9 c1_11_9 c2_11_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
