module

public import LeapsInBounds.Proofs.CubicRegDAny
public import LeapsInBounds.Proofs.CubicRegDTables
public meta import LeapsInBounds.Proofs.CubicRegDEnc

/-!
# Refutations for 40 vertices, girth 5, 6 and 8

`ref<n>_<g>`: the clause families for a cubic graph of diameter at most `4` with `n` vertices and a cycle of length `g`, the
girth, cannot all hold (`CubicRegDDefs`). The proofs are found while this file is compiled, by the SAT solver that comes with
Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegD

/-- The clause families for girth `5` and `40` vertices. -/
def I40_5 : (Var → Prop) → Prop := CInp R4_5 40 [] [] []
cubic_problem C40_5 I40_5
cubic_refute C40_5 no40_5 : R4_5 40 3
theorem ref40_5 : Ref R4_5 40 [] [] [] := no40_5

/-- The clause families for girth `6` and `40` vertices. -/
def I40_6 : (Var → Prop) → Prop := CInp R4_6 40 [] [] []
cubic_problem C40_6 I40_6
cubic_refute C40_6 no40_6 : R4_6 40 3
theorem ref40_6 : Ref R4_6 40 [] [] [] := no40_6

/-- The clause families for girth `8` and `40` vertices. -/
def I40_8 : (Var → Prop) → Prop := CInp R4_8 40 [] [] []
cubic_problem C40_8 I40_8
cubic_refute C40_8 no40_8 : R4_8 40 2
theorem ref40_8 : Ref R4_8 40 [] [] [] := no40_8

end LeapsInBounds.Proofs.CubicRegD
