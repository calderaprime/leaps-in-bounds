module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_8_1

/-!
# `(d, k) = (16, 8)`: the bounds of the pair for the defects 0 to 40
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_8_0_40 :
    checkBounds 16 8 41 0 1 41 10000000000 win_16_8 c1_16_8 c2_16_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
