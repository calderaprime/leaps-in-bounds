module

public import LeapsInBounds.Proofs.DegreeDiameterMany_9_9_5

/-!
# `(d, k) = (9, 9)`: the bounds of the pair for the even defects 42 to 42
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_9_9_42_42 :
    checkBounds 9 9 42 42 2 1 10000000000 win_9_9c c1_9_9c c2_9_9c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
