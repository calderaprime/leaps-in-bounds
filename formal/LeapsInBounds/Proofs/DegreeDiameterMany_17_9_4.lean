module

public import LeapsInBounds.Proofs.DegreeDiameterMany_17_9_3

/-!
# `(d, k) = (17, 9)`: the bounds of the pair for the even defects 82 to 82
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_17_9_82_82 :
    checkBounds 17 9 82 82 2 1 100000000000 win_17_9b c1_17_9b c2_17_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
