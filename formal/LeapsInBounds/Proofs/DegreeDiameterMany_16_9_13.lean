module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_12

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 65 to 65
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_65_65 :
    checkBounds 16 9 65 65 1 1 100000000000 win_16_9f c1_16_9f c2_16_9f = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
