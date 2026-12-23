module

public import LeapsInBounds.Proofs.DegreeDiameterMany_9_8_1

/-!
# `(d, k) = (9, 8)`: the bounds of the pair for the even defects 0 to 26
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_9_8_0_26 :
    checkBounds 9 8 26 0 2 14 10000000000 win_9_8 c1_9_8 c2_9_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
