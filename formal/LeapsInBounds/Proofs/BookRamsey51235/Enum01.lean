module

public import LeapsInBounds.Proofs.BookRamsey51235.Certs

/-! # R(B_5, B_12) <= 35: enumeration chunk 1 (3 prefixes, 3672 nodes) -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

theorem enum_003 : nodeR covS ts vals [0, 0, 0, 0, 0, 3] = true := by decide +kernel

theorem enum_004 : nodeR covS ts vals [0, 0, 0, 0, 0, 4] = true := by decide +kernel

theorem enum_005 : nodeR covS ts vals [0, 0, 0, 0, 0, 5] = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey51235
