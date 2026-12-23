module

public import LeapsInBounds.Proofs.DegreeDiameterMany_16_9_18

/-!
# `(d, k) = (16, 9)`: the bounds of the pair for the defects 68 to 68
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_16_9_68_68 :
    checkBounds 16 9 68 68 1 1 100000000000 win_16_9i c1_16_9i c2_16_9i = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
