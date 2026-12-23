module

public import LeapsInBounds.Proofs.BookRamsey51235.Certs

/-! # R(B_5, B_12) <= 35: enumeration chunk 0 (3 prefixes, 3169 nodes) -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

theorem enum_000 : nodeR covS ts vals [0, 0, 0, 0, 0, 0] = true := by decide +kernel

theorem enum_001 : nodeR covS ts vals [0, 0, 0, 0, 0, 1] = true := by decide +kernel

theorem enum_002 : nodeR covS ts vals [0, 0, 0, 0, 0, 2] = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey51235
