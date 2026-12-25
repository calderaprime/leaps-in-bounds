module

public import LeapsInBounds.Proofs.CubicRegDAny
public import LeapsInBounds.Proofs.CubicRegDTables
public meta import LeapsInBounds.Proofs.CubicRegDEnc

/-!
# Refutations for 42, 44 and 46 vertices

`ref<n>_<g>`: the clause families for a cubic graph of diameter at most `4` with `n` vertices and a cycle of length `g`, the
girth, cannot all hold (`CubicRegDDefs`). The proofs are found while this file is compiled, by the SAT solver that comes with
Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegD

/-- The clause families for girth `9` and `46` vertices. -/
def I46_9 : (Var → Prop) → Prop := CInp R4_9 46 [] [] []
cubic_problem C46_9 I46_9
cubic_refute C46_9 no46_9 : R4_9 46 0
theorem ref46_9 : Ref R4_9 46 [] [] [] := no46_9

/-- The clause families for girth `7` and `44` vertices. -/
def I44_7 : (Var → Prop) → Prop := CInp R4_7 44 [] [] []
cubic_problem C44_7 I44_7
cubic_refute C44_7 no44_7 : R4_7 44 0
theorem ref44_7 : Ref R4_7 44 [] [] [] := no44_7

/-- The clause families for girth `8` and `44` vertices. -/
def I44_8 : (Var → Prop) → Prop := CInp R4_8 44 [] [] []
cubic_problem C44_8 I44_8
cubic_refute C44_8 no44_8 : R4_8 44 0
theorem ref44_8 : Ref R4_8 44 [] [] [] := no44_8

/-- The clause families for girth `6` and `42` vertices. -/
def I42_6 : (Var → Prop) → Prop := CInp R4_6 42 [] [] []
cubic_problem C42_6 I42_6
cubic_refute C42_6 no42_6 : R4_6 42 0
theorem ref42_6 : Ref R4_6 42 [] [] [] := no42_6

/-- The clause families for girth `7` and `42` vertices. -/
def I42_7 : (Var → Prop) → Prop := CInp R4_7 42 [] [] []
cubic_problem C42_7 I42_7
cubic_refute C42_7 no42_7 : R4_7 42 0
theorem ref42_7 : Ref R4_7 42 [] [] [] := no42_7

/-- The clause families for girth `8` and `42` vertices. -/
def I42_8 : (Var → Prop) → Prop := CInp R4_8 42 [] [] []
cubic_problem C42_8 I42_8
cubic_refute C42_8 no42_8 : R4_8 42 0
theorem ref42_8 : Ref R4_8 42 [] [] [] := no42_8

end LeapsInBounds.Proofs.CubicRegD
