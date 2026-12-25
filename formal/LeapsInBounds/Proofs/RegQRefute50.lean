module

public import LeapsInBounds.Proofs.RegQCases
import LeapsInBounds.Proofs.RegQRefute51  -- only so that these files are not compiled at the same time
public meta import LeapsInBounds.Proofs.RegQEnc

/-!
# Refutations for 50 vertices

`ref<n>_<case>`: the clause families (`RegQDefs`) for a 4-regular graph of diameter at most `3` on `n` vertices with a cycle of length `g`, the
girth, and the assumptions of a case of `RegQCases` cannot all hold. The proofs are found while this file is compiled, by the SAT solver
that comes with Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

def I50_5a : (Var → Prop) → Prop := CInp Q5_2 50 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false
regq_problem C50_5a I50_5a
regq_refute C50_5a no50_5a : I50_5a 0 1 "--unsat"
theorem ref50_5a : Ref Q5_2 50 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false := no50_5a

def I50_5b : (Var → Prop) → Prop := CInp Q5_1 50 [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true
regq_problem C50_5b I50_5b
regq_refute C50_5b no50_5b : I50_5b 0 1 "--unsat"
theorem ref50_5b : Ref Q5_1 50 [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true := no50_5b

def I50_5c : (Var → Prop) → Prop := CInp Q5 50 [0, 1, 5, 8, 2] [] (pvs Q5 1 2) 3 2 true
regq_problem C50_5c I50_5c
regq_refute C50_5c no50_5c : I50_5c 0 1 "--unsat"
theorem ref50_5c : Ref Q5 50 [0, 1, 5, 8, 2] [] (pvs Q5 1 2) 3 2 true := no50_5c

def I50_63 : (Var → Prop) → Prop := CInp Q6_3 50 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false
regq_problem C50_63 I50_63
regq_refute C50_63 no50_63 : I50_63 2 1 "--unsat"
theorem ref50_63 : Ref Q6_3 50 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false := no50_63

def I50_62 : (Var → Prop) → Prop := CInp Q6_2 50 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false
regq_problem C50_62 I50_62
regq_refute C50_62 no50_62 : I50_62 2 1 "--unsat"
theorem ref50_62 : Ref Q6_2 50 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false := no50_62

def I50_61 : (Var → Prop) → Prop := CInp Q6 50 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false
regq_problem C50_61 I50_61
regq_refute C50_61 no50_61 : I50_61 2 1 "--unsat"
theorem ref50_61 : Ref Q6 50 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false := no50_61

end LeapsInBounds.Proofs.RegQ
