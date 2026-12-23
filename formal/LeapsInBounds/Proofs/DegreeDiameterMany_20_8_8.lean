module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_1

/-!
# `(d, k) = (20, 8)`: the bounds of the pair for the defects 42 to 42
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_8_42_42 :
    checkBounds 20 8 42 42 1 1 100000000000 win_20_8 c1_20_8 c2_20_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
