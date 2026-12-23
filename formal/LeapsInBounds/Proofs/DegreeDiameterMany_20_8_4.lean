module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_3

/-!
# `(d, k) = (20, 8)`: the bounds of the pair for the defects 39 to 39
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_8_39_39 :
    checkBounds 20 8 39 39 1 1 100000000000 win_20_8b c1_20_8b c2_20_8b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
