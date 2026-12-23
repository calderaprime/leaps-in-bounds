module

public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_1

/-!
# `(d, k) = (7, 10)`: the bounds of the pair for the even defects 0 to 32
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_7_10_0_32 :
    checkBounds 7 10 32 0 2 17 10000000000 win_7_10 c1_7_10 c2_7_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
