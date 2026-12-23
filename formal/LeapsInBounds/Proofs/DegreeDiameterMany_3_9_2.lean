module

public import LeapsInBounds.Proofs.DegreeDiameterMany_3_9_1

/-!
# `(d, k) = (3, 9)`: the bounds of the pair for the even defects 0 to 6
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_3_9_0_6 :
    checkBounds 3 9 6 0 2 4 1000000000 win_3_9 c1_3_9 c2_3_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
