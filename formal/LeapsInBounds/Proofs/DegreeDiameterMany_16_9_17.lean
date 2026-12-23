module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_16

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 67 to 67
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_67_67 :
    checkBounds 16 9 67 67 1 1 100000000000 win_16_9h c1_16_9h c2_16_9h = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
