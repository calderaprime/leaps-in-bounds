module

public import LeapsInBounds.Proofs.CubicRegDCase
public meta import LeapsInBounds.Proofs.SatSolve

/-!
# The region of a short cycle: the list of clauses, and the command that refutes it

`cubic_refute P thm : T n t` lists the instances of the clause families `Inputs` for the region `T` and `n` vertices that
the refutation may use, and calls `SatKernel.refute`. The distances are those from the nodes `c k`, `y k` and all inner nodes of
depth at most `t`. The list is not trusted: the kernel checks every instance that is used.
-/

public meta section

namespace LeapsInBounds.Proofs.CubicRegD
open Lean Meta Elab Command SatKernel

/-- The region as arrays, and the clauses so far. -/
structure Reg where
  g : Nat
  d : Nat
  n : Nat
  N : Nat
  K : Nat
  nb : Array (Array Nat)
  /-- region distance of node `w` from the inner node `z`, at `N z + w` -/
  rd : Array Nat
  cd : Array Nat
  /-- the nodes `c k`, `y k` -/
  sr : Array Nat
  /-- all sources -/
  src : Array Nat
  isSrc : Array Bool
  /-- `z < w`, inner, at region distance at least `g` from `w` -/
  tg : Array (Array Nat)

structure Enc where
  C : Cnf := {}
  /-- number of a variable `le` plus one, at `(N a + b) (d + 1) + f` -/
  le : Array Nat
  /-- number of a variable `pt` plus one, at `N w + z` -/
  pt : Array Nat
  /-- literals that are true by the region distances -/
  known : Std.HashSet Nat := {}

abbrev EncM := StateT Enc MetaM

def Reg.rdist (R : Reg) (w z : Nat) : Nat := if z < R.K then R.rd[R.N * z + w]! else R.rd[R.N * w + z]!

def newVar (c : Name) (xs : Array Nat) : EncM Nat :=
  modifyGet fun ⟨C, le, pt, kn⟩ => (C.vars.size, ⟨{C with vars := C.vars.push (c, xs)}, le, pt, kn⟩)

/-- Add a clause, unless it holds by the region distances. -/
def clause (fam : Name) (xs lits : Array Nat) : EncM Unit :=
  modify fun ⟨C, le, pt, kn⟩ =>
    if lits.any kn.contains then ⟨C, le, pt, kn⟩ else
      let ⟨vs, ls, ts⟩ := C
      ⟨⟨vs, ls.push lits, ts.push (fam, xs)⟩, le, pt, kn⟩

/-- The literal `dist a b ≤ f`. -/
def leL (R : Reg) (a b f : Nat) : EncM Nat := do
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let i := (R.N * a + b) * (R.d + 1) + f
  let v := (← get).le[i]!
  if v > 0 then return 2 * (v - 1)
  let v ← newVar ``Var.le #[a, b, f]
  modify fun ⟨C, le, pt, kn⟩ => ⟨C, le.set! i (v + 1), pt, kn⟩
  return 2 * v

def ptL (R : Reg) (w z : Nat) : EncM Nat := do
  let i := R.N * w + z
  let v := (← get).pt[i]!
  if v > 0 then return 2 * (v - 1)
  let v ← newVar ``Var.pt #[w, z]
  modify fun ⟨C, le, pt, kn⟩ => ⟨C, le, pt.set! i (v + 1), kn⟩
  return 2 * v

def neg (l : Nat) : Nat := l ^^^ 1

/-- Counters for the nodes `xs`: a balanced tree; returns the end of its interval and its outputs, at most `cap`. -/
partial def block (K s t cap : Nat) (xs : Array Nat) (leaf : Nat → Nat → Nat → Nat → EncM Unit) (i m : Nat) :
    EncM (Nat × Nat × Array Nat) := do
  let at' (i : Nat) : Nat := if i == 0 then 0 else if i < xs.size then xs[i]! else K
  let lo := at' i
  let hi := at' (i + m)
  if m == 1 then
    let v ← newVar ``Var.cnt #[s, t, lo, hi, 1]
    leaf xs[i]! lo hi (2 * v)
    return (lo, hi, #[2 * v])
  let (_, mid, a) ← block K s t cap xs leaf i (m/2)
  let (_, _, b) ← block K s t cap xs leaf (i + m/2) (m - m/2)
  let mut o := #[]
  for j in [0:min (a.size + b.size) cap] do o := o.push (2 * (← newVar ``Var.cnt #[s, t, lo, hi, j+1]))
  for j in [0:a.size] do clause `wid #[s, t, lo, mid, lo, hi, j+1] #[neg a[j]!, o[j]!]
  for j in [0:b.size] do clause `wid #[s, t, mid, hi, lo, hi, j+1] #[neg b[j]!, o[j]!]
  for p in [0:a.size] do for q in [0:b.size] do
    let k := min (p + q + 2) cap
    clause `sum #[s, t, lo, mid, hi, p+1, q+1, k] #[neg a[p]!, neg b[q]!, o[k-1]!]
  return (lo, hi, o)

/-- All clauses for the region. -/
def encode (R : Reg) : EncM Unit := do
  let {g, d, n, N, K, nb, src, isSrc, tg, ..} := R
  let pair (a b : Nat) : Bool := isSrc[a]! || isSrc[b]!
  let low (x : Nat) : Nat := min x (g - x)
  -- distances
  for a in [0:N] do for b in [a:N] do
    if pair a b then
      let r := R.rdist b a
      let (z, w) := if a < K then (a, b) else (b, a)
      for f in [0:d+1] do
        let l ← leL R a b f
        if f < low r then
          clause `doml #[z, w, f] #[neg l]
          modify fun ⟨C, le, pt, kn⟩ => ⟨C, le, pt, kn.insert (neg l)⟩
        if f ≥ min r d then
          clause `domh #[z, w, f] #[l]
          modify fun ⟨C, le, pt, kn⟩ => ⟨C, le, pt, kn.insert l⟩
  for a in [0:N] do for b in [a:N] do
    if pair a b then for f in [0:d] do clause `mon #[a, b, f] #[neg (← leL R a b f), ← leL R a b (f+1)]
  for e in [0:N] do for a in [0:N] do
    if pair a e then
      let bs := nb[a]!.filter (pair · e)
      for b in bs do
        for f in [0:d] do clause `adj #[a, b, e, f] #[neg (← leL R a e f), ← leL R b e (f+1)]
        if a < b then for f in [0:min ((g-2)/2) d] do
          clause `flat #[a, b, e, f] #[neg (← leL R a e (f+1)), neg (← leL R b e (f+1)), ← leL R a e f, ← leL R b e f]
      if bs.size == 3 then for f in [0:d] do
        clause `nbr #[a, bs[0]!, bs[1]!, bs[2]!, e, f]
          #[neg (← leL R a e (f+1)), ← leL R a e 0, ← leL R bs[0]! e f, ← leL R bs[1]! e f, ← leL R bs[2]! e f]
      for i in [0:bs.size] do for j in [i+1:bs.size] do for f in [0:min ((g-1)/2) d] do
        clause `uniq #[a, bs[i]!, bs[j]!, e, f] #[neg (← leL R bs[i]! e f), neg (← leL R bs[j]! e f), ← leL R a e f]
  -- repeated nodes and pointers
  let mut red := #[]
  for x in [0:K] do red := red.push (2 * (← newVar ``Var.red #[x]))
  for x in [0:K] do if tg[x]!.isEmpty then clause `nored #[x] #[neg red[x]!]
  for w in [0:N] do
    let zs := tg[w]!
    if w < K && zs.isEmpty then continue
    let p := nb[w]![0]!
    let ps ← zs.mapM (ptL R w)
    if w < K then clause `ptc #[w] (#[neg red[w]!] ++ ps) else clause `ptlf #[w] (#[red[p]!] ++ ps)
    for z in zs do
      let l ← ptL R w z
      if w < K then clause `rdc #[w, z] #[neg l, red[w]!] else clause `rdl #[w, z, p] #[neg l, neg red[p]!]
      clause `rep #[w, z] #[neg l, neg red[z]!]
      for s in src do for f in [0:d] do
        clause `cpu #[w, z, s, f] #[neg l, neg (← leL R w s f), ← leL R z s f]
        clause `cpd #[w, z, s, f] #[neg l, neg (← leL R z s f), ← leL R w s f]
      let us := nb[z]!.filter fun u => tg[u]!.contains p
      clause `sees #[w, z] (#[neg l, red[p]!] ++ (← us.mapM (ptL R · p)))
    for i in [0:zs.size] do for j in [i+1:zs.size] do clause `one #[w, zs[i]!, zs[j]!] #[neg ps[i]!, neg ps[j]!]
  for x in [0:K] do
    let ws := nb[x]!.filter fun w => w != 0 && nb[w]![0]! == x
    for i in [0:ws.size] do for j in [i+1:ws.size] do for z in tg[ws[i]!]! do
      if tg[ws[j]!]!.contains z then clause `sib #[x, ws[i]!, ws[j]!, z] #[neg (← ptL R ws[i]! z), neg (← ptL R ws[j]! z)]
  -- counting
  let cand := (Array.range K).filter fun x => !tg[x]!.isEmpty
  if cand.size + n > K then
    let (_, _, o) ← block K 0 0 (K - n + 1) cand (fun x lo hi v => clause `lfr #[x, lo, hi] #[neg red[x]!, v]) 0 cand.size
    clause `totr #[K - n + 1] #[neg o[K - n]!]
  for s in src do for t in [1:(g-1)/2+1] do
    let fixed (x : Nat) : Bool := tg[x]!.isEmpty && R.rdist x s ≤ t
    let c := ((Array.range K).filter fixed).size
    let xs := (Array.range K).filter fun x => !fixed x && low (R.rdist x s) ≤ t
    let m := 3 * 2^t - 1 - c
    if xs.size ≥ m && m > 0 then
      let (_, _, o) ← block K s t m xs (fun x lo hi v => do
        clause `lfb #[x, s, t, lo, hi] #[red[x]!, neg (← leL R x s t), v]) 0 xs.size
      clause `totb #[s, t, m] #[neg o[m-1]!]
  -- the order of the children
  for x in [0:K] do
    if R.cd[x]! % 1024 != 0 then
      let w₁ := nb[x]![1]!
      let w₂ := nb[x]![2]!
      let mut q := #[]
      for i in [0:g] do q := q.push (2 * (← newVar ``Var.eq #[x, i]))
      clause `eq0 #[x] #[q[0]!]
      for i in [0:g] do
        let c := R.sr[i]!
        for f in [0:d] do
          clause `lexa #[x, w₁, w₂, c, i, f] #[neg q[i]!, neg (← leL R w₂ c f), ← leL R w₁ c f]
          if i + 1 < g then
            clause `lexb #[x, w₁, w₂, c, i, f] #[neg q[i]!, neg (← leL R w₂ c (f+1)), ← leL R w₁ c f, q[i+1]!]

/-- Read the tables. -/
def Reg.of (e : Expr) (n t : Nat) : MetaM Reg := do
  let e ← whnf e
  let xs ← e.getAppArgs.mapM fun a => do
    let some v ← getNatValue? (← instantiateMVars a) | throwError "a number expected: {a}"
    return v
  let #[g, d, N, K, A, _, Q, C, _, D] := xs | throwError "a table of a region expected"
  let fld (T w i : Nat) : Nat := (T >>> (w * i)) % 2^w
  let nb := (Array.range N).map fun x => if x < K then #[fld A 16 (3*x), fld A 16 (3*x+1), fld A 16 (3*x+2)] else #[fld A 16 (3*x)]
  let mut rd := Array.replicate (N * K) 0
  for w in [0:N] do
    let row := (D >>> (4 * K * w)) % 2^(4*K)
    for z in [0:K] do rd := rd.set! (N * z + w) (fld row 4 z)
  let cd := (Array.range N).map (fld C 16)
  let sr := (Array.range (2*g)).map (fld Q 16)
  let src := sr.filter (· < K) ++ (Array.range K).filter fun x => cd[x]! % 1024 > 1 && rd[x]! ≤ t
  let isSrc := (Array.range N).map src.contains
  let tg := (Array.range N).map fun w => (Array.range (min w K)).filter fun z => g ≤ rd[N * z + w]!
  return {g, d, n, N, K, nb, rd, cd, sr, src, isSrc, tg}

/-- `cubic_refute P thm : T n t opts` -/
elab "cubic_refute " x:ident thm:ident " : " T:term:max n:num t:num opts:str* : command => do
  let pre ← resolveProb x.getId
  let nm := (← getCurrNamespace) ++ thm.getId
  liftTermElabM do
    let R ← Reg.of (← Term.elabTerm T none) n.getNat t.getNat
    let ((), E) ← (encode R).run {le := Array.replicate (R.N * R.N * (R.d + 1)) 0, pt := Array.replicate (R.N * R.N) 0}
    refute pre nm E.C (opts.map (·.getString))

/-- `cubic_problem P I`: the problem and its clause families; `I` is `CInp T n [] [] []`. -/
macro "cubic_problem " P:ident I:ident : command => do
  let fams := #["doml", "domh", "mon", "adj", "nbr", "uniq", "flat", "nored", "lfb", "lfr", "wid", "sum", "totb", "totr", "ptc", "ptlf",
    "rdc", "rdl", "rep", "cpu", "cpd", "sees", "one", "sib", "eq0", "lexa", "lexb"]
  let cs ← fams.mapM fun f => do
    let i := mkIdent (.mkSimple f)
    let p := mkIdent (``Inputs ++ .mkSimple f)
    `(command| sat_family $P $i := fun V (h : $I V) => $p (CInp.base h))
  let c ← `(command| sat_problem $P : $I)
  return ⟨mkNullNode (#[c] ++ cs)⟩

end LeapsInBounds.Proofs.CubicRegD
