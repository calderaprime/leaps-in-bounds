module

public import LeapsInBounds.Proofs.DegreeDiameterMany_19_9_1

/-!
# `(d, k) = (19, 9)`: the bounds of the pair for the even defects 0 to 92
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_19_9_0_92 :
    checkBounds 19 9 94 0 2 47 100000000000 win_19_9 c1_19_9 c2_19_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
