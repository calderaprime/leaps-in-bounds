module

public import LeapsInBounds.Proofs.DegreeDiameterMany_15_8_1

/-!
# `(d, k) = (15, 8)`: the bounds of the pair for the even defects 0 to 36
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_15_8_0_36 :
    checkBounds 15 8 36 0 2 19 10000000000 win_15_8 c1_15_8 c2_15_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
