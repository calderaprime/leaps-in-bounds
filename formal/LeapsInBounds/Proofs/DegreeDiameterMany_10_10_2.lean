module

public import LeapsInBounds.Proofs.DegreeDiameterMany_10_10_1

/-!
# `(d, k) = (10, 10)`: the bounds of the pair for the defects 0 to 46
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_10_10_0_46 :
    checkBounds 10 10 47 0 1 47 100000000000 win_10_10 c1_10_10 c2_10_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
