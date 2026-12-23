module

public import LeapsInBounds.Proofs.DegreeDiameterMany_20_8_9

/-!
# `(d, k) = (20, 8)`: the bounds of the pair for the defects 43 to 43
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_20_8_43_43 :
    checkBounds 20 8 43 43 1 1 100000000000 win_20_8d c1_20_8d c2_20_8d = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
