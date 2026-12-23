module

public import LeapsInBounds.Proofs.DegreeDiameterMany_12_9_7

/-!
# `(d, k) = (12, 9)`: the bounds of the pair for the defects 34 to 34
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_12_9_34_34 :
    checkBounds 12 9 34 34 1 1 100000000000 win_12_9d c1_12_9d c2_12_9d = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
