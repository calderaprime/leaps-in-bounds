module

public import LeapsInBounds.Proofs.DegreeDiameterMany_11_8_1

/-!
# `(d, k) = (11, 8)`: the bounds of the pair for the even defects 0 to 30
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_11_8_0_30 :
    checkBounds 11 8 32 0 2 16 10000000000 win_11_8 c1_11_8 c2_11_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
