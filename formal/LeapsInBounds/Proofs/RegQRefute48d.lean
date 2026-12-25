module

public import LeapsInBounds.Proofs.RegQCases
import LeapsInBounds.Proofs.RegQRefute48c  -- only so that these files are not compiled at the same time
public meta import LeapsInBounds.Proofs.RegQEnc

/-!
# Refutations for 48 vertices, part 4

`ref<n>_<case>`: the clause families (`RegQDefs`) for a 4-regular graph of diameter at most `3` on `n` vertices with a cycle of length `g`, the
girth, and the assumptions of a case of `RegQCases` cannot all hold. The proofs are found while this file is compiled, by the SAT solver
that comes with Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

def I48_5d : (Var → Prop) → Prop := CInp Q5_2 48 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 2] (pvs Q5_2 1 2 ++ cvs Q5_2 2) 3 2 true
regq_problem C48_5d I48_5d
regq_refute C48_5d no48_5d : I48_5d 0 1 "--unsat"
theorem ref48_5d : Ref Q5_2 48 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 2] (pvs Q5_2 1 2 ++ cvs Q5_2 2) 3 2 true := no48_5d

end LeapsInBounds.Proofs.RegQ
