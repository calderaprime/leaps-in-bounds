module

public import LeapsInBounds.Proofs.DegreeDiameterMany_13_8_3

/-!
# `(d, k) = (13, 8)`: the bounds of the pair for the even defects 30 to 30
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_13_8_30_30 :
    checkBounds 13 8 30 30 2 1 10000000000 win_13_8b c1_13_8b c2_13_8b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
