module

public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_3

/-!
# `(d, k) = (11, 9)`: the bounds of the pair for the even defects 30 to 30
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_11_9_30_30 :
    checkBounds 11 9 30 30 2 1 100000000000 win_11_9b c1_11_9b c2_11_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
