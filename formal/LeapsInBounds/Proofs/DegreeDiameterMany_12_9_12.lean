module

public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_11

/-!
# `(d, k) = (12, 9)`: the bounds of the pair for the defects 36 to 36
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_12_9_36_36 :
    checkBounds 12 9 36 36 1 1 100000000000 win_12_9f c1_12_9f c2_12_9f = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
