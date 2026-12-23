module

public import LeapsInBounds.Proofs.DegreeDiameterMany_6_9_1

/-!
# `(d, k) = (6, 9)`: the bounds of the pair for the defects 14 to 14
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_6_9_14_14 :
    checkBounds 6 9 14 14 1 1 10000000000 win_6_9 c1_6_9 c2_6_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
