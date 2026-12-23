module

public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_3

/-!
# `(d, k) = (12, 9)`: the bounds of the pair for the defects 32 to 32
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_12_9_32_32 :
    checkBounds 12 9 32 32 1 1 100000000000 win_12_9b c1_12_9b c2_12_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
