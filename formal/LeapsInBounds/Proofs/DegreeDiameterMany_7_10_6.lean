module

public import LeapsInBounds.Proofs.DegreeDiameterMany_7_10_5

/-!
# `(d, k) = (7, 10)`: the bounds of the pair for the even defects 36 to 36
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_7_10_36_36 :
    checkBounds 7 10 36 36 2 1 10000000000 win_7_10c c1_7_10c c2_7_10c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
