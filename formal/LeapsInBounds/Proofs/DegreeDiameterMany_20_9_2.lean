module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_1

/-!
# `(d, k) = (20, 9)`: the bounds of the pair for the defects 0 to 37
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_9_0_37 :
    checkBounds 20 9 43 0 1 38 100000000000 win_20_9 c1_20_9 c2_20_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
