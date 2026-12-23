module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_9_1

/-!
# `(d, k) = (8, 9)`: the bounds of the pair for the defects 0 to 23
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_9_0_23 :
    checkBounds 8 9 23 0 1 24 10000000000 win_8_9 c1_8_9 c2_8_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
