module

public import LeapsInBounds.Proofs.DegreeDiameterMany_12_10_1

/-!
# `(d, k) = (12, 10)`: the bounds of the pair for the defects 0 to 54
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_12_10_0_54 :
    checkBounds 12 10 55 0 1 55 100000000000 win_12_10 c1_12_10 c2_12_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
