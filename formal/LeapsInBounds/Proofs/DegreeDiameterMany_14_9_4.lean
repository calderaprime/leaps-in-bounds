module

public import LeapsInBounds.Proofs.DegreeDiameterMany_14_9_3

/-!
# `(d, k) = (14, 9)`: the bounds of the pair for the defects 51 to 51
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_14_9_51_51 :
    checkBounds 14 9 51 51 1 1 100000000000 win_14_9b c1_14_9b c2_14_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
