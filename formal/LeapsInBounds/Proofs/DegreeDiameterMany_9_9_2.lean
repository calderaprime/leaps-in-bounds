module

public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_1

/-!
# `(d, k) = (9, 9)`: the bounds of the pair for the even defects 0 to 38
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_9_9_0_38 :
    checkBounds 9 9 38 0 2 20 10000000000 win_9_9 c1_9_9 c2_9_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
