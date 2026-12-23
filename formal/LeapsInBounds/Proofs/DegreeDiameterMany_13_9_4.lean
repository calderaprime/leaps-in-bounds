module

public import LeapsInBounds.Proofs.DegreeDiameterMany_13_9_3

/-!
# `(d, k) = (13, 9)`: the bounds of the pair for the even defects 26 to 26
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_13_9_26_26 :
    checkBounds 13 9 26 26 2 1 100000000000 win_13_9b c1_13_9b c2_13_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
