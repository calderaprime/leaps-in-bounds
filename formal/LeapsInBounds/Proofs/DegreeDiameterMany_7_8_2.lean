module

public import LeapsInBounds.Proofs.DegreeDiameterMany_7_8_1

/-!
# `(d, k) = (7, 8)`: the bounds of the pair for the even defects 0 to 18
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_7_8_0_18 :
    checkBounds 7 8 18 0 2 10 1000000000 win_7_8 c1_7_8 c2_7_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
