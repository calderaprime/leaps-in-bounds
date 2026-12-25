module

public import LeapsInBounds.Proofs.CubicRegDAny
public import LeapsInBounds.Proofs.CubicRegDTables
public meta import LeapsInBounds.Proofs.CubicRegDEnc

/-!
# The refutation for 40 vertices and girth 7

`ref<n>_<g>`: the clause families for a cubic graph of diameter at most `4` with `n` vertices and a cycle of length `g`, the
girth, cannot all hold (`CubicRegDDefs`). The proofs are found while this file is compiled, by the SAT solver that comes with
Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegD

/-- The clause families for girth `7` and `40` vertices. -/
def I40_7 : (Var → Prop) → Prop := CInp R4_7 40 [] [] []
cubic_problem C40_7 I40_7
cubic_refute C40_7 no40_7 : R4_7 40 3 "--unsat"
theorem ref40_7 : Ref R4_7 40 [] [] [] := no40_7

end LeapsInBounds.Proofs.CubicRegD
