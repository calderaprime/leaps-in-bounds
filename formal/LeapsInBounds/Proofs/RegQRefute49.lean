module

public import LeapsInBounds.Proofs.RegQCases
import LeapsInBounds.Proofs.RegQRefute50  -- only so that these files are not compiled at the same time
public meta import LeapsInBounds.Proofs.RegQEnc

/-!
# Refutations for 49 vertices

`ref<n>_<case>`: the clause families (`RegQDefs`) for a 4-regular graph of diameter at most `3` on `n` vertices with a cycle of length `g`, the
girth, and the assumptions of a case of `RegQCases` cannot all hold. The proofs are found while this file is compiled, by the SAT solver
that comes with Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

def I49_5a : (Var → Prop) → Prop := CInp Q5_2 49 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false
regq_problem C49_5a I49_5a
regq_refute C49_5a no49_5a : I49_5a 0 1 "--unsat"
theorem ref49_5a : Ref Q5_2 49 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false := no49_5a

def I49_5b : (Var → Prop) → Prop := CInp Q5_1 49 [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true
regq_problem C49_5b I49_5b
regq_refute C49_5b no49_5b : I49_5b 0 1 "--unsat"
theorem ref49_5b : Ref Q5_1 49 [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true := no49_5b

def I49_5c : (Var → Prop) → Prop := CInp Q5 49 [0, 1, 5, 8, 2] [] (pvs Q5 1 2) 3 2 true
regq_problem C49_5c I49_5c
regq_refute C49_5c no49_5c : I49_5c 0 1 "--unsat"
theorem ref49_5c : Ref Q5 49 [0, 1, 5, 8, 2] [] (pvs Q5 1 2) 3 2 true := no49_5c

def I49_63 : (Var → Prop) → Prop := CInp Q6_3 49 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false
regq_problem C49_63 I49_63
regq_refute C49_63 no49_63 : I49_63 2 1 "--unsat"
theorem ref49_63 : Ref Q6_3 49 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false := no49_63

def I49_62 : (Var → Prop) → Prop := CInp Q6_2 49 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false
regq_problem C49_62 I49_62
regq_refute C49_62 no49_62 : I49_62 2 1 "--unsat"
theorem ref49_62 : Ref Q6_2 49 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false := no49_62

def I49_61 : (Var → Prop) → Prop := CInp Q6 49 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false
regq_problem C49_61 I49_61
regq_refute C49_61 no49_61 : I49_61 2 1 "--unsat"
theorem ref49_61 : Ref Q6 49 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false := no49_61

end LeapsInBounds.Proofs.RegQ
