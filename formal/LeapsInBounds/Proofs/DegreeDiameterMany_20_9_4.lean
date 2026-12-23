module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_3

/-!
# `(d, k) = (20, 9)`: the bounds of the pair for the defects 38 to 38
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_9_38_38 :
    checkBounds 20 9 38 38 1 1 1000000000000 win_20_9b c1_20_9b c2_20_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
