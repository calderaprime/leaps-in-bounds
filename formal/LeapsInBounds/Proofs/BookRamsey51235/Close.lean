module

public import LeapsInBounds.Proofs.BookRamsey51235.Enum
public import LeapsInBounds.Proofs.BookRamsey51235.No1430

/-! # R(B_5, B_12) <= 35 from the histogram `14^1 15^34`

The enumeration pruned by the weighted triangle rows (`reduce`) leaves the 888 histograms of `certs`. Upstream leaf checks close all but three
(`covS_sound`); `14^3 15^32` and `14^5 15^30` are excluded by counting. So the bound follows once `14^1 15^34` is
excluded.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

/-- `R(B_5, B_12) ≤ 35`, given that no graph of the cell has the histogram `14^1 15^34`. -/
theorem upper_of_1434 (h : NoHist vals h1434) : LeapsInBounds.BookRamsey.UpperBound 5 12 35 :=
  reduce (covS_sound h no_14_3_15_32 no_14_5_15_30)

end LeapsInBounds.Proofs.BookRamsey51235
