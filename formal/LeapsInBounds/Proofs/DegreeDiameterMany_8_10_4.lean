module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_3

/-!
# `(d, k) = (8, 10)`: the bounds of the pair for the defects 23 to 23
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_10_23_23 :
    checkBounds 8 10 23 23 1 1 100000000000 win_8_10b c1_8_10b c2_8_10b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
