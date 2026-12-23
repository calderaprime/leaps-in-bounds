module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_9

/-!
# `(d, k) = (20, 9)`: the bounds of the pair for the defects 42 to 42
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_9_42_42 :
    checkBounds 20 9 42 42 1 1 100000000000 win_20_9d c1_20_9d c2_20_9d = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
