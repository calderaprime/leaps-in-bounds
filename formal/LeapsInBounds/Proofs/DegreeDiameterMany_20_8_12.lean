module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_11

/-!
# `(d, k) = (20, 8)`: the bounds of the pair for the defects 44 to 44
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_8_44_44 :
    checkBounds 20 8 44 44 1 1 100000000000 win_20_8e c1_20_8e c2_20_8e = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
