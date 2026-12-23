module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_10

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 64 to 64
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_64_64 :
    checkBounds 16 9 64 64 1 1 100000000000 win_16_9e c1_16_9e c2_16_9e = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
