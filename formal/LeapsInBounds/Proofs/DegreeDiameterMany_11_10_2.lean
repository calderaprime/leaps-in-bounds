module

public import LeapsInBounds.Proofs.DegreeDiameterMany_11_10_1

/-!
# `(d, k) = (11, 10)`: the bounds of the pair for the even defects 0 to 78
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_11_10_0_78 :
    checkBounds 11 10 80 0 2 40 100000000000 win_11_10 c1_11_10 c2_11_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
