module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_10_1

/-!
# `(d, k) = (16, 10)`: the bounds of the pair for the defects 0 to 59
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_10_0_59 :
    checkBounds 16 10 61 0 1 60 1000000000000 win_16_10 c1_16_10 c2_16_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
