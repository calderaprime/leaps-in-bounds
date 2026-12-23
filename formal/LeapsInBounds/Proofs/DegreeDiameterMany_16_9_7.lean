module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_6

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 62 to 62
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_62_62 :
    checkBounds 16 9 62 62 1 1 100000000000 win_16_9c c1_16_9c c2_16_9c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
