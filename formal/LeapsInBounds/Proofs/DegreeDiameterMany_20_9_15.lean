module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_14

/-!
# `(d, k) = (20, 9)`: the bounds of the pair for the defects 45 to 45
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_9_45_45 :
    checkBounds 20 9 45 45 1 1 100000000000 win_20_9f c1_20_9f c2_20_9f = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
