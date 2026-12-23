module

public import LeapsInBounds.Proofs.DegreeDiameterMany_19_10_1

/-!
# `(d, k) = (19, 10)`: the bounds of the pair for the even defects 0 to 100
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_19_10_0_100 :
    checkBounds 19 10 102 0 2 51 1000000000000 win_19_10 c1_19_10 c2_19_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
