module

public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_5

/-!
# `(d, k) = (11, 9)`: the bounds of the pair for the even defects 32 to 32
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_11_9_32_32 :
    checkBounds 11 9 32 32 2 1 10000000000 win_11_9c c1_11_9c c2_11_9c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
