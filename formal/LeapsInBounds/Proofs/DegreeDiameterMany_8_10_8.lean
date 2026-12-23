module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_7

/-!
# `(d, k) = (8, 10)`: the bounds of the pair for the defects 25 to 25
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_10_25_25 :
    checkBounds 8 10 25 25 1 1 100000000000 win_8_10d c1_8_10d c2_8_10d = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
