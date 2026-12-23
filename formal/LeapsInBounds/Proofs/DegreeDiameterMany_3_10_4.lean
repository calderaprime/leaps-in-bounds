module

public import LeapsInBounds.Proofs.DegreeDiameterMany_3_10_3

/-!
# `(d, k) = (3, 10)`: the bounds of the pair for the even defects 8 to 8
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_3_10_8_8 :
    checkBounds 3 10 8 8 2 1 1000000000 win_3_10b c1_3_10b c2_3_10b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
