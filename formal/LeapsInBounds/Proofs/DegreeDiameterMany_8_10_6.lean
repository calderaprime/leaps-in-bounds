module

public import LeapsInBounds.Proofs.DegreeDiameterMany_8_10_5

/-!
# `(d, k) = (8, 10)`: the bounds of the pair for the defects 24 to 24
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_8_10_24_24 :
    checkBounds 8 10 24 24 1 1 100000000000 win_8_10c c1_8_10c c2_8_10c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
