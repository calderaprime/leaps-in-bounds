module

public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_3

/-!
# `(d, k) = (7, 10)`: the bounds of the pair for the even defects 34 to 34
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_7_10_34_34 :
    checkBounds 7 10 34 34 2 1 10000000000 win_7_10b c1_7_10b c2_7_10b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
