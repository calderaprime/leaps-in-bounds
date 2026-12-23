module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_4

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 61 to 61
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_61_61 :
    checkBounds 16 9 61 61 1 1 100000000000 win_16_9b c1_16_9b c2_16_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
