module

public import LeapsInBounds.Proofs.RegQCases
import LeapsInBounds.Proofs.RegQRefute48  -- only so that these files are not compiled at the same time
public meta import LeapsInBounds.Proofs.RegQEnc

/-!
# Refutations for 48 vertices, part 2

`ref<n>_<case>`: the clause families (`RegQDefs`) for a 4-regular graph of diameter at most `3` on `n` vertices with a cycle of length `g`, the
girth, and the assumptions of a case of `RegQCases` cannot all hold. The proofs are found while this file is compiled, by the SAT solver
that comes with Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

def I48_62 : (Var → Prop) → Prop := CInp Q6_2 48 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false
regq_problem C48_62 I48_62
regq_refute C48_62 no48_62 : I48_62 2 1 "--unsat"
theorem ref48_62 : Ref Q6_2 48 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false := no48_62

end LeapsInBounds.Proofs.RegQ
