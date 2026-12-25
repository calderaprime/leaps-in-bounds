module

public import LeapsInBounds.Proofs.RegQCases
public meta import LeapsInBounds.Proofs.RegQEnc

/-!
# Refutations for 51, 52 and 53 vertices

`ref<n>_<case>`: the clause families (`RegQDefs`) for a 4-regular graph of diameter at most `3` on `n` vertices with a cycle of length `g`, the
girth, and the assumptions of a case of `RegQCases` cannot all hold. The proofs are found while this file is compiled, by the SAT solver
that comes with Lean, and become ordinary theorems, checked by the kernel (`SatSolve`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

def I53_7 : (Var → Prop) → Prop := CInp Q7 53 [0, 1, 5, 17, 20, 8, 2] [] [] 0 0 false
regq_problem C53_7 I53_7
regq_refute C53_7 no53_7 : I53_7 0 0 "--unsat"
theorem ref53_7 : Ref Q7 53 [0, 1, 5, 17, 20, 8, 2] [] [] 0 0 false := no53_7

def I52_63 : (Var → Prop) → Prop := CInp Q6_3 52 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false
regq_problem C52_63 I52_63
regq_refute C52_63 no52_63 : I52_63 2 1 "--unsat"
theorem ref52_63 : Ref Q6_3 52 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false := no52_63

def I52_62 : (Var → Prop) → Prop := CInp Q6_2 52 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false
regq_problem C52_62 I52_62
regq_refute C52_62 no52_62 : I52_62 2 1 "--unsat"
theorem ref52_62 : Ref Q6_2 52 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false := no52_62

def I52_61 : (Var → Prop) → Prop := CInp Q6 52 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false
regq_problem C52_61 I52_61
regq_refute C52_61 no52_61 : I52_61 2 1 "--unsat"
theorem ref52_61 : Ref Q6 52 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false := no52_61

def I51_5a : (Var → Prop) → Prop := CInp Q5_2 51 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false
regq_problem C51_5a I51_5a
regq_refute C51_5a no51_5a : I51_5a 0 1 "--unsat"
theorem ref51_5a : Ref Q5_2 51 [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false := no51_5a

def I51_5b : (Var → Prop) → Prop := CInp Q5_1 51 [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true
regq_problem C51_5b I51_5b
regq_refute C51_5b no51_5b : I51_5b 0 1 "--unsat"
theorem ref51_5b : Ref Q5_1 51 [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true := no51_5b

def I51_5c : (Var → Prop) → Prop := CInp Q5 51 [0, 1, 5, 8, 2] [] (pvs Q5 1 2) 3 2 true
regq_problem C51_5c I51_5c
regq_refute C51_5c no51_5c : I51_5c 0 1 "--unsat"
theorem ref51_5c : Ref Q5 51 [0, 1, 5, 8, 2] [] (pvs Q5 1 2) 3 2 true := no51_5c

def I51_63 : (Var → Prop) → Prop := CInp Q6_3 51 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false
regq_problem C51_63 I51_63
regq_refute C51_63 no51_63 : I51_63 2 1 "--unsat"
theorem ref51_63 : Ref Q6_3 51 [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false := no51_63

def I51_62 : (Var → Prop) → Prop := CInp Q6_2 51 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false
regq_problem C51_62 I51_62
regq_refute C51_62 no51_62 : I51_62 2 1 "--unsat"
theorem ref51_62 : Ref Q6_2 51 [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false := no51_62

def I51_61 : (Var → Prop) → Prop := CInp Q6 51 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false
regq_problem C51_61 I51_61
regq_refute C51_61 no51_61 : I51_61 2 1 "--unsat"
theorem ref51_61 : Ref Q6 51 [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false := no51_61

end LeapsInBounds.Proofs.RegQ
