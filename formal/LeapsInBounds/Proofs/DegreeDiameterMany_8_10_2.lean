module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_1

/-!
# `(d, k) = (8, 10)`: the bounds of the pair for the defects 0 to 22
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_10_0_22 :
    checkBounds 8 10 22 0 1 23 100000000000 win_8_10 c1_8_10 c2_8_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
