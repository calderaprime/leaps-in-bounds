module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_11

/-!
# `(d, k) = (8, 10)`: the bounds of the pair for the defects 27 to 27
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_10_27_27 :
    checkBounds 8 10 27 27 1 1 100000000000 win_8_10f c1_8_10f c2_8_10f = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
