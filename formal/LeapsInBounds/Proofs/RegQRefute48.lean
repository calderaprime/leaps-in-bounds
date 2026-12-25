module

public import LeapsInBounds.Proofs.RegQCases
import LeapsInBounds.Proofs.RegQRefute49  -- only so that these files are not compiled at the same time
public meta import LeapsInBounds.Proofs.RegQEnc

/-!
# Refutations for 48 vertices, part 1

`ref<n>_<case>`: the clause families (`RegQDefs`) for a 4-regular graph of diameter at most `3` on `n` vertices with a cycle of length `g`, the
girth, and the assumptions of a case of `RegQCases` cannot all hold. The proofs are found while this file is compiled, by the SAT solver
that comes with Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

def I48_4 : (Var → Prop) → Prop := CInp Q4 48 [0, 1, 5, 2] [] [] 0 0 false
regq_problem C48_4 I48_4
regq_refute C48_4 no48_4 : I48_4 2 1 "--unsat"
theorem ref48_4 : Ref Q4 48 [0, 1, 5, 2] [] [] 0 0 false := no48_4

def I48_5a : (Var → Prop) → Prop := CInp Q5_2 48 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false
regq_problem C48_5a I48_5a
regq_refute C48_5a no48_5a : I48_5a 0 1 "--unsat"
theorem ref48_5a : Ref Q5_2 48 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false := no48_5a

def I48_5b : (Var → Prop) → Prop := CInp Q5_1 48 [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true
regq_problem C48_5b I48_5b
regq_refute C48_5b no48_5b : I48_5b 0 1 "--unsat"
theorem ref48_5b : Ref Q5_1 48 [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true := no48_5b

def I48_61 : (Var → Prop) → Prop := CInp Q6 48 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false
regq_problem C48_61 I48_61
regq_refute C48_61 no48_61 : I48_61 2 1 "--unsat"
theorem ref48_61 : Ref Q6 48 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false := no48_61

def I48_63 : (Var → Prop) → Prop := CInp Q6_3 48 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false
regq_problem C48_63 I48_63
regq_refute C48_63 no48_63 : I48_63 2 1 "--unsat"
theorem ref48_63 : Ref Q6_3 48 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false := no48_63

end LeapsInBounds.Proofs.RegQ
