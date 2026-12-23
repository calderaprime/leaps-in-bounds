module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_10_5

/-!
# `(d, k) = (20, 10)`: the bounds of the pair for the defects 158 to 158
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_10_158_158 :
    checkBounds 20 10 158 158 1 1 1000000000000 win_20_10b c1_20_10b c2_20_10b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
