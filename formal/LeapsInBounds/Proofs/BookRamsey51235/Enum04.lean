module

public import LeapsInBounds.Proofs.BookRamsey51235.Certs

/-! # R(B_5, B_12) <= 35: enumeration chunk 4 (4 prefixes, 3939 nodes) -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

theorem enum_017 : nodeR covS ts vals [0, 0, 0, 0, 1, 2] = true := by decide +kernel

theorem enum_018 : nodeR covS ts vals [0, 0, 0, 0, 1, 3] = true := by decide +kernel

theorem enum_019 : nodeR covS ts vals [0, 0, 0, 0, 1, 4] = true := by decide +kernel

theorem enum_020 : nodeR covS ts vals [0, 0, 0, 0, 1, 5] = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey51235
