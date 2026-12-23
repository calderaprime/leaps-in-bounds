module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_9_3

/-!
# `(d, k) = (8, 9)`: the bounds of the pair for the defects 24 to 24
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_9_24_24 :
    checkBounds 8 9 24 24 1 1 10000000000 win_8_9b c1_8_9b c2_8_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
