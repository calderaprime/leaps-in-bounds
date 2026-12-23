module

public import LeapsInBounds.Proofs.DegreeDiameterMany_14_10_1

/-!
# `(d, k) = (14, 10)`: the bounds of the pair for the defects 0 to 59
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_14_10_0_59 :
    checkBounds 14 10 95 0 1 60 100000000000 win_14_10 c1_14_10 c2_14_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
