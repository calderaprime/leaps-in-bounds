module

public import LeapsInBounds.Proofs.BookRamsey51235.Certs

/-! # R(B_5, B_12) <= 35: enumeration chunk 2 (4 prefixes, 3637 nodes) -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

theorem enum_006 : nodeR covS ts vals [0, 0, 0, 0, 0, 6] = true := by decide +kernel

theorem enum_007 : nodeR covS ts vals [0, 0, 0, 0, 0, 7] = true := by decide +kernel

theorem enum_008 : nodeR covS ts vals [0, 0, 0, 0, 0, 8] = true := by decide +kernel

theorem enum_009 : nodeR covS ts vals [0, 0, 0, 0, 0, 9] = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey51235
