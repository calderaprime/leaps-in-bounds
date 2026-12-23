module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_9

/-!
# `(d, k) = (8, 10)`: the bounds of the pair for the defects 26 to 26
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_10_26_26 :
    checkBounds 8 10 26 26 1 1 100000000000 win_8_10e c1_8_10e c2_8_10e = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
