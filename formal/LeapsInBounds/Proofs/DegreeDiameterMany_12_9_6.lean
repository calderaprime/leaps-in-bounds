module

public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_5

/-!
# `(d, k) = (12, 9)`: the bounds of the pair for the defects 33 to 33
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_12_9_33_33 :
    checkBounds 12 9 33 33 1 1 100000000000 win_12_9c c1_12_9c c2_12_9c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
