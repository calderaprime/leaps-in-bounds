module

public import LeapsInBounds.Proofs.DegreeDiameterMany_15_9_1

/-!
# `(d, k) = (15, 9)`: the bounds of the pair for the even defects 0 to 68
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_15_9_0_68 :
    checkBounds 15 9 68 0 2 35 100000000000 win_15_9 c1_15_9 c2_15_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
