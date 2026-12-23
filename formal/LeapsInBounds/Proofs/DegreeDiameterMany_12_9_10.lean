module

public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_9

/-!
# `(d, k) = (12, 9)`: the bounds of the pair for the defects 35 to 35
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_12_9_35_35 :
    checkBounds 12 9 35 35 1 1 100000000000 win_12_9e c1_12_9e c2_12_9e = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
