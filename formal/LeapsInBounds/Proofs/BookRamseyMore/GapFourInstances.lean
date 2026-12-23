module

public import LeapsInBounds.Proofs.BookRamseyMore.GapFour

/-! Two instances of `gapFour`, `R(B_{s-4}, B_s) ≤ 4s - 7`, at `s = 12` and `s = 14`. -/
public section
namespace LeapsInBounds.Proofs.BookRamseyMore
open LeapsInBounds.BookRamsey

theorem upper_8_12 : UpperBound 8 12 41 := gapFour 12 (by decide) (by decide)

theorem upper_10_14 : UpperBound 10 14 49 := gapFour 14 (by decide) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore
end
