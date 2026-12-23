module

public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_1

/-!
# `(d, k) = (12, 9)`: the bounds of the pair for the defects 0 to 31
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_12_9_0_31 :
    checkBounds 12 9 31 0 1 32 100000000000 win_12_9 c1_12_9 c2_12_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
