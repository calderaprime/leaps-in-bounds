module

public import LeapsInBounds.Proofs.DegreeDiameterMany_3_9_3

/-!
# `(d, k) = (3, 9)`: the bounds of the pair for the even defects 8 to 8
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_3_9_8_8 :
    checkBounds 3 9 8 8 2 1 100000000 win_3_9b c1_3_9b c2_3_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
