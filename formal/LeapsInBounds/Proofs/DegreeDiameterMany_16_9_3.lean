module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_1

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 60 to 60
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_60_60 :
    checkBounds 16 9 60 60 1 1 100000000000 win_16_9 c1_16_9 c2_16_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
