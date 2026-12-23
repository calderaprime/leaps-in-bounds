module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_8

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 63 to 63
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_63_63 :
    checkBounds 16 9 63 63 1 1 100000000000 win_16_9d c1_16_9d c2_16_9d = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
