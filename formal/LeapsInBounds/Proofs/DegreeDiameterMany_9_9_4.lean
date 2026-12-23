module

public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_3

/-!
# `(d, k) = (9, 9)`: the bounds of the pair for the even defects 40 to 40
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_9_9_40_40 :
    checkBounds 9 9 40 40 2 1 10000000000 win_9_9b c1_9_9b c2_9_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
