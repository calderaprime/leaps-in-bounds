module

public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_1

/-!
# `(d, k) = (18, 10)`: the bounds of the pair for the defects 60 to 119
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_18_10_60_119 :
    checkBounds 18 10 143 60 1 60 100000000000 win_18_10 c1_18_10 c2_18_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
