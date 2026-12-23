module

public import LeapsInBounds.Proofs.DegreeDiameterMany_18_8_1

/-!
# `(d, k) = (18, 8)`: the bounds of the pair for the defects 0 to 43
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_18_8_0_43 :
    checkBounds 18 8 43 0 1 44 100000000000 win_18_8 c1_18_8 c2_18_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
