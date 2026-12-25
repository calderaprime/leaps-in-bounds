module

public import LeapsInBounds.Proofs.RegQCases
import LeapsInBounds.Proofs.RegQRefute48b  -- only so that these files are not compiled at the same time
public meta import LeapsInBounds.Proofs.RegQEnc

/-!
# Refutations for 48 vertices, part 3

`ref<n>_<case>`: the clause families (`RegQDefs`) for a 4-regular graph of diameter at most `3` on `n` vertices with a cycle of length `g`, the
girth, and the assumptions of a case of `RegQCases` cannot all hold. The proofs are found while this file is compiled, by the SAT solver
that comes with Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

def I48_5p : (Var → Prop) → Prop := CInp Q5 48 [0, 1, 5, 8, 2] [cv Q5 0 1 2] (pvs Q5 1 2) 3 2 true
regq_problem C48_5p I48_5p
regq_refute C48_5p no48_5p : I48_5p 0 1 "--unsat"
theorem ref48_5p : Ref Q5 48 [0, 1, 5, 8, 2] [cv Q5 0 1 2] (pvs Q5 1 2) 3 2 true := no48_5p

def I48_5q : (Var → Prop) → Prop := CInp Q5 48 [0, 1, 5, 8, 2] [cv Q5 0 2 2] (cv Q5 0 1 2 :: pvs Q5 1 2) 3 2 true
regq_problem C48_5q I48_5q
regq_refute C48_5q no48_5q : I48_5q 0 1 "--unsat"
theorem ref48_5q : Ref Q5 48 [0, 1, 5, 8, 2] [cv Q5 0 2 2] (cv Q5 0 1 2 :: pvs Q5 1 2) 3 2 true := no48_5q

def I48_5r : (Var → Prop) → Prop := CInp Q5 48 [0, 1, 5, 8, 2] [cv Q5 0 3 2] (cv Q5 0 1 2 :: cv Q5 0 2 2 :: pvs Q5 1 2) 3 2 true
regq_problem C48_5r I48_5r
regq_refute C48_5r no48_5r : I48_5r 0 1 "--unsat"
theorem ref48_5r : Ref Q5 48 [0, 1, 5, 8, 2] [cv Q5 0 3 2] (cv Q5 0 1 2 :: cv Q5 0 2 2 :: pvs Q5 1 2) 3 2 true := no48_5r

def I48_5e : (Var → Prop) → Prop := CInp Q5 48 [0, 1, 5, 8, 2] [] (pvs Q5 1 2 ++ (pvs Q5 2 2 ++ cvs Q5 2)) 3 2 true
regq_problem C48_5e I48_5e
regq_refute C48_5e no48_5e : I48_5e 0 1 "--unsat"
theorem ref48_5e : Ref Q5 48 [0, 1, 5, 8, 2] [] (pvs Q5 1 2 ++ (pvs Q5 2 2 ++ cvs Q5 2)) 3 2 true := no48_5e

end LeapsInBounds.Proofs.RegQ
