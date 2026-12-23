module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_9_5

/-!
# `(d, k) = (8, 9)`: the bounds of the pair for the defects 25 to 25
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_9_25_25 :
    checkBounds 8 9 25 25 1 1 10000000000 win_8_9c c1_8_9c c2_8_9c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
