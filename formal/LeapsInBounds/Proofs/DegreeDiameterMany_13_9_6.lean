module

public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_5

/-!
# `(d, k) = (13, 9)`: the bounds of the pair for the even defects 28 to 28
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_13_9_28_28 :
    checkBounds 13 9 28 28 2 1 100000000000 win_13_9c c1_13_9c c2_13_9c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
