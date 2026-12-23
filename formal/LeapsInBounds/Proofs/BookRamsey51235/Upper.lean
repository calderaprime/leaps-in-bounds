module

public import LeapsInBounds.Proofs.BookRamsey51235.Close
public import LeapsInBounds.Proofs.BookRamsey51235.No1434

/-! # R(B_5, B_12) <= 35

The enumeration pruned by the weighted triangle rows of the degree histograms (`Enum`), the upstream leaf checks (`Certs`), and the three
histograms excluded separately: `14^1 15^34` (a spectral trace bound), `14^3 15^32` and `14^5 15^30`
(both by counting).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235

/-- `R(B_5, B_12) ≤ 35`. -/
theorem book_ramsey_5_12_upper : LeapsInBounds.BookRamsey.UpperBound 5 12 35 :=
  upper_of_1434 no_14_1_15_34

end LeapsInBounds.Proofs.BookRamsey51235
