module

public import LeapsInBounds.Proofs.BookRamsey51235.Enum00
public import LeapsInBounds.Proofs.BookRamsey51235.Enum01
public import LeapsInBounds.Proofs.BookRamsey51235.Enum02
public import LeapsInBounds.Proofs.BookRamsey51235.Enum03
public import LeapsInBounds.Proofs.BookRamsey51235.Enum04
public import LeapsInBounds.Proofs.BookRamsey51235.Enum05
public import LeapsInBounds.Proofs.BookRamsey51235.Enum06
public import LeapsInBounds.Proofs.BookRamsey51235.Enum07
public import LeapsInBounds.Proofs.BookRamsey51235.Enum08

/-! # R(B_5, B_12) <= 35: the enumeration with the weighted triangle rows

The unpruned prefixes of length 6 (`front`, checked by `front_eq`) and the checked subtree below each of them
(`enum_000`, ...). `reduce` reduces the cell to the leaf test `covS` (the 888 histograms of `Certs`). -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

/-- The unpruned prefixes of length 6. -/
def front : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 3],
    [0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 5],
    [0, 0, 0, 0, 0, 6],
    [0, 0, 0, 0, 0, 7],
    [0, 0, 0, 0, 0, 8],
    [0, 0, 0, 0, 0, 9],
    [0, 0, 0, 0, 0, 10],
    [0, 0, 0, 0, 0, 11],
    [0, 0, 0, 0, 0, 12],
    [0, 0, 0, 0, 0, 13],
    [0, 0, 0, 0, 0, 14],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 2],
    [0, 0, 0, 0, 1, 3],
    [0, 0, 0, 0, 1, 4],
    [0, 0, 0, 0, 1, 5],
    [0, 0, 0, 0, 1, 6],
    [0, 0, 0, 0, 1, 7],
    [0, 0, 0, 0, 1, 8],
    [0, 0, 0, 0, 1, 9],
    [0, 0, 0, 0, 1, 10],
    [0, 0, 0, 0, 1, 11],
    [0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 2, 1],
    [0, 0, 0, 0, 2, 2],
    [0, 0, 0, 0, 2, 3],
    [0, 0, 0, 0, 2, 4],
    [0, 0, 0, 0, 2, 5],
    [0, 0, 0, 0, 2, 6],
    [0, 0, 0, 0, 2, 7],
    [0, 0, 0, 0, 2, 8],
    [0, 0, 0, 0, 2, 9],
    [0, 0, 0, 0, 3, 0],
    [0, 0, 0, 0, 3, 1],
    [0, 0, 0, 0, 3, 2],
    [0, 0, 0, 0, 3, 3],
    [0, 0, 0, 0, 3, 4],
    [0, 0, 0, 0, 3, 5],
    [0, 0, 0, 0, 3, 6],
    [0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 4, 1],
    [0, 0, 0, 0, 4, 2],
    [0, 0, 0, 0, 4, 3],
    [0, 0, 0, 0, 4, 4],
    [0, 0, 0, 0, 5, 0],
    [0, 0, 0, 0, 5, 1],
    [0, 0, 0, 0, 5, 2],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 0, 1],
    [0, 0, 0, 1, 0, 2],
    [0, 0, 0, 1, 0, 3],
    [0, 0, 0, 1, 0, 4],
    [0, 0, 0, 1, 0, 5],
    [0, 0, 0, 1, 0, 6],
    [0, 0, 0, 1, 0, 7],
    [0, 0, 0, 1, 0, 8],
    [0, 0, 0, 1, 0, 9],
    [0, 0, 0, 1, 1, 0],
    [0, 0, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 2],
    [0, 0, 0, 1, 1, 3],
    [0, 0, 0, 1, 1, 4],
    [0, 0, 0, 1, 1, 5],
    [0, 0, 0, 1, 1, 6],
    [0, 0, 0, 1, 1, 7],
    [0, 0, 0, 1, 2, 0],
    [0, 0, 0, 1, 2, 1],
    [0, 0, 0, 1, 2, 2],
    [0, 0, 0, 1, 2, 3],
    [0, 0, 0, 1, 2, 4],
    [0, 0, 0, 1, 3, 0],
    [0, 0, 0, 1, 3, 1],
    [0, 0, 0, 1, 3, 2],
    [0, 0, 0, 1, 4, 0],
    [0, 0, 0, 2, 0, 0],
    [0, 0, 0, 2, 0, 1],
    [0, 0, 0, 2, 0, 2],
    [0, 0, 0, 2, 0, 3],
    [0, 0, 0, 2, 0, 4],
    [0, 0, 0, 2, 0, 5],
    [0, 0, 0, 2, 1, 0],
    [0, 0, 0, 2, 1, 1],
    [0, 0, 0, 2, 1, 2],
    [0, 0, 0, 2, 2, 0],
    [0, 0, 0, 3, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0, 1],
    [0, 0, 1, 0, 0, 2],
    [0, 0, 1, 0, 0, 3],
    [0, 0, 1, 0, 0, 4],
    [0, 0, 1, 0, 0, 5],
    [0, 0, 1, 0, 0, 6],
    [0, 0, 1, 0, 0, 7],
    [0, 0, 1, 0, 1, 0],
    [0, 0, 1, 0, 1, 1],
    [0, 0, 1, 0, 1, 2],
    [0, 0, 1, 0, 1, 3],
    [0, 0, 1, 0, 1, 4],
    [0, 0, 1, 0, 2, 0],
    [0, 0, 1, 0, 2, 1],
    [0, 0, 1, 0, 2, 2],
    [0, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 0, 1],
    [0, 0, 1, 1, 0, 2],
    [0, 0, 1, 1, 1, 0],
    [0, 0, 2, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 2],
    [0, 1, 0, 0, 0, 3],
    [0, 1, 0, 0, 1, 0],
    [0, 1, 0, 0, 1, 1],
    [1, 0, 0, 0, 0, 0]]

theorem front_eq : frontierR ts vals 6 [] = front := by decide +kernel

theorem front_ok : ∀ q ∈ front, nodeR covS ts vals q = true := by
  intro q hq
  simp only [front, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [enum_000, enum_001, enum_002, enum_003, enum_004, enum_005, enum_006, enum_007, enum_008, enum_009, enum_010, enum_011, enum_012, enum_013, enum_014, enum_015, enum_016, enum_017, enum_018, enum_019, enum_020, enum_021, enum_022, enum_023, enum_024, enum_025, enum_026, enum_027, enum_028, enum_029, enum_030, enum_031, enum_032, enum_033, enum_034, enum_035, enum_036, enum_037, enum_038, enum_039, enum_040, enum_041, enum_042, enum_043, enum_044, enum_045, enum_046, enum_047, enum_048, enum_049, enum_050, enum_051, enum_052, enum_053, enum_054, enum_055, enum_056, enum_057, enum_058, enum_059, enum_060, enum_061, enum_062, enum_063, enum_064, enum_065, enum_066, enum_067, enum_068, enum_069, enum_070, enum_071, enum_072, enum_073, enum_074, enum_075, enum_076, enum_077, enum_078, enum_079, enum_080, enum_081, enum_082, enum_083, enum_084, enum_085, enum_086, enum_087, enum_088, enum_089, enum_090, enum_091, enum_092, enum_093, enum_094, enum_095, enum_096, enum_097, enum_098, enum_099, enum_100, enum_101, enum_102, enum_103, enum_104, enum_105, enum_106, enum_107, enum_108, enum_109, enum_110, enum_111, enum_112, enum_113, enum_114, enum_115, enum_116, enum_117]

/-- If no histogram accepted by `covS` has a graph, then `R(B_5, B_12) ≤ 35`. -/
theorem reduce (hno : ∀ hv, covS hv = true → NoHist vals hv) :
    LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N :=
  upper_of_frontier vals fs ps 4 ts covS 6 front win_ok (by decide) front_eq front_ok hno

end LeapsInBounds.Proofs.BookRamsey51235
