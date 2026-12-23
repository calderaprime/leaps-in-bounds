module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_14

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 66 to 66
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_66_66 :
    checkBounds 16 9 66 66 1 1 100000000000 win_16_9g c1_16_9g c2_16_9g = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
