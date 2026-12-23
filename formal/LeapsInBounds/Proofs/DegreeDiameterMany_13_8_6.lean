module

public import LeapsInBounds.Proofs.DegreeDiameterMany_13_8_5

/-!
# `(d, k) = (13, 8)`: the bounds of the pair for the even defects 32 to 32
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_13_8_32_32 :
    checkBounds 13 8 32 32 2 1 10000000000 win_13_8c c1_13_8c c2_13_8c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
