module

public import LeapsInBounds.Proofs.DegreeDiameterMany_3_10_1

/-!
# `(d, k) = (3, 10)`: the bounds of the pair for the even defects 0 to 6
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_3_10_0_6 :
    checkBounds 3 10 6 0 2 4 1000000000 win_3_10 c1_3_10 c2_3_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
