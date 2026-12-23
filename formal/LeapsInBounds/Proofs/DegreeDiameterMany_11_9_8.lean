module

public import LeapsInBounds.Proofs.DegreeDiameterMany_11_9_7

/-!
# `(d, k) = (11, 9)`: the bounds of the pair for the even defects 34 to 34
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_11_9_34_34 :
    checkBounds 11 9 34 34 2 1 10000000000 win_11_9d c1_11_9d c2_11_9d = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
