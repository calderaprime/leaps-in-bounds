module

public import LeapsInBounds.Proofs.DegreeDiameterMany_14_10_1

/-!
# `(d, k) = (14, 10)`: the bounds of the pair for the defects 60 to 95
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_14_10_60_95 :
    checkBounds 14 10 95 60 1 36 100000000000 win_14_10 c1_14_10 c2_14_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
