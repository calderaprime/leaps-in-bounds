module

public import LeapsInBounds.Proofs.DegreeDiameterMany_18_10_1

/-!
# `(d, k) = (18, 10)`: the bounds of the pair for the defects 120 to 140
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

theorem bounds_18_10_120_140 :
    checkBounds 18 10 143 120 1 21 100000000000 win_18_10 c1_18_10 c2_18_10 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
