module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_6

/-!
# `(d, k) = (20, 8)`: the bounds of the pair for the defects 41 to 41
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_8_41_41 :
    checkBounds 20 8 41 41 1 1 100000000000 win_20_8c c1_20_8c c2_20_8c = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
