module

public import LeapsInBounds.Proofs.DegreeDiameterMany_19_8_1

/-!
# `(d, k) = (19, 8)`: the bounds of the pair for the even defects 0 to 68
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_19_8_0_68 :
    checkBounds 19 8 68 0 2 35 10000000000 win_19_8 c1_19_8 c2_19_8 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
