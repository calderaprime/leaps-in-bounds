module

public import LeapsInBounds.Proofs.DegreeDiameterMany_14_9_1

/-!
# `(d, k) = (14, 9)`: the bounds of the pair for the defects 0 to 50
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_14_9_0_50 :
    checkBounds 14 9 50 0 1 51 100000000000 win_14_9 c1_14_9 c2_14_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
