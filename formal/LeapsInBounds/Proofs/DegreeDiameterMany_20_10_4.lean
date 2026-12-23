module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_10_1

/-!
# `(d, k) = (20, 10)`: the bounds of the pair for the defects 120 to 157
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_10_120_157 :
    checkBounds 20 10 157 120 1 38 1000000000000 win_20_10 c1_20_10 c2_20_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
