module

public import LeapsInBounds.Proofs.DegreeDiameterMany_10_8_1

/-!
# `(d, k) = (10, 8)`: the bounds of the pair for the defects 0 to 22
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_10_8_0_22 :
    checkBounds 10 8 24 0 1 23 10000000000 win_10_8 c1_10_8 c2_10_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
