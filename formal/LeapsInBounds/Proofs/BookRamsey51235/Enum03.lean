module

public import LeapsInBounds.Proofs.BookRamsey51235.Certs

/-! # R(B_5, B_12) <= 35: enumeration chunk 3 (7 prefixes, 3011 nodes) -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

theorem enum_010 : nodeR covS ts vals [0, 0, 0, 0, 0, 10] = true := by decide +kernel

theorem enum_011 : nodeR covS ts vals [0, 0, 0, 0, 0, 11] = true := by decide +kernel

theorem enum_012 : nodeR covS ts vals [0, 0, 0, 0, 0, 12] = true := by decide +kernel

theorem enum_013 : nodeR covS ts vals [0, 0, 0, 0, 0, 13] = true := by decide +kernel

theorem enum_014 : nodeR covS ts vals [0, 0, 0, 0, 0, 14] = true := by decide +kernel

theorem enum_015 : nodeR covS ts vals [0, 0, 0, 0, 1, 0] = true := by decide +kernel

theorem enum_016 : nodeR covS ts vals [0, 0, 0, 0, 1, 1] = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey51235
