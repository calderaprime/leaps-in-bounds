module

public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_5

/-!
# `(d, k) = (18, 10)`: the bounds of the pair for the defects 141 to 141
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_18_10_141_141 :
    checkBounds 18 10 145 141 1 1 100000000000 win_18_10b c1_18_10b c2_18_10b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
