module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_6

/-!
# `(d, k) = (20, 9)`: the bounds of the pair for the defects 40 to 40
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_9_40_40 :
    checkBounds 20 9 40 40 1 1 100000000000 win_20_9c c1_20_9c c2_20_9c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
