module

public import LeapsInBounds.Proofs.DegreeDiameterMany_10_8_3

/-!
# `(d, k) = (10, 8)`: the bounds of the pair for the defects 23 to 23
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_10_8_23_23 :
    checkBounds 10 8 23 23 1 1 10000000000 win_10_8b c1_10_8b c2_10_8b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
