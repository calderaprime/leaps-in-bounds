module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_9_12

/-!
# `(d, k) = (20, 9)`: the bounds of the pair for the defects 44 to 44
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_9_44_44 :
    checkBounds 20 9 44 44 1 1 100000000000 win_20_9e c1_20_9e c2_20_9e = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
