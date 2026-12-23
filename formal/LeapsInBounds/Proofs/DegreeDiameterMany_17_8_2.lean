module

public import LeapsInBounds.Proofs.DegreeDiameterMany_17_8_1

/-!
# `(d, k) = (17, 8)`: the bounds of the pair for the even defects 0 to 44
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_17_8_0_44 :
    checkBounds 17 8 44 0 2 23 10000000000 win_17_8 c1_17_8 c2_17_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
