module

public import LeapsInBounds.Proofs.RegQDefs
public meta import LeapsInBounds.Proofs.SatSolveMany

/-!
# The region of a short cycle in a regular graph: the list of clauses, and the command that refutes it

`regq_refute P thm : I t f` lists the instances of the clause families of `I := CInp T n ks pos neg m e z` that the refutation may
use, and calls `SatKernel.refuteMany`. The distances are those from the nodes of the cycle, their other neighbours and all inner nodes of depth at
most `t`; the counters for the excess and the family `comm` are used if `f` is not `0`. The list is not trusted: the kernel
checks every instance that is used.
-/

public meta section

namespace LeapsInBounds.Proofs.RegQ
open Lean Meta Elab Command SatKernel

/-- The region as arrays. -/
structure Reg where
  g : Nat
  d : Nat
  r : Nat
  n : Nat
  N : Nat
  K : Nat
  nb : Array (Array Nat)
  /-- region distance of node `w` from the inner node `z`, at `N z + w` -/
  rd : Array Nat
  /-- position on the cycle plus one -/
  cy : Array Nat
  /-- are the children ordered -/
  ord : Array Bool
  ks : Array Nat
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

def know (l : Nat) : EncM Unit := modify fun ⟨C, le, pt, kn⟩ => ⟨C, le, pt, kn.insert l⟩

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

/-- Counters for the positions `xs`: a balanced tree; returns its interval and its outputs, at most `cap`. -/
partial def block (v wid sum : Name) (s t top cap : Nat) (xs : Array Nat) (leaf : Nat → Nat → Nat → Nat → EncM Unit) (i m : Nat) :
    EncM (Nat × Nat × Array Nat) := do
  let at' (i : Nat) : Nat := if i == 0 then 0 else if i < xs.size then xs[i]! else top
  let lo := at' i
  let hi := at' (i + m)
  if m == 1 then
    let x ← newVar v #[s, t, lo, hi, 1]
    leaf xs[i]! lo hi (2 * x)
    return (lo, hi, #[2 * x])
  let (_, mid, a) ← block v wid sum s t top cap xs leaf i (m/2)
  let (_, _, b) ← block v wid sum s t top cap xs leaf (i + m/2) (m - m/2)
  let mut o := #[]
  for j in [0:min (a.size + b.size) cap] do o := o.push (2 * (← newVar v #[s, t, lo, hi, j+1]))
  for j in [0:a.size] do clause wid #[s, t, lo, mid, lo, hi, j+1] #[neg a[j]!, o[j]!]
  for j in [0:b.size] do clause wid #[s, t, mid, hi, lo, hi, j+1] #[neg b[j]!, o[j]!]
  for p in [0:a.size] do for q in [0:b.size] do
    let k := min (p + q + 2) cap
    clause sum #[s, t, lo, mid, hi, p+1, q+1, k] #[neg a[p]!, neg b[q]!, o[k-1]!]
  return (lo, hi, o)

/-- The subsets of `0, …, r - 1` with `m` elements, as bit masks. -/
def masks (r m : Nat) : Array Nat :=
  (Array.range (2^r)).filter fun s => ((List.range r).filter s.testBit).length == m

def bits (r s : Nat) : Array Nat := (Array.range r).filter s.testBit

/-- `1 + q + … + q ^ (t - 1)`. -/
def geoM (q t : Nat) : Nat := (List.range t).foldl (fun s j => s + q^j) 0

/-- The assumptions of a case. -/
structure Asm where
  pos : Array (Name × Array Nat)
  neg : Array (Name × Array Nat)
  m : Nat
  e : Nat
  z : Bool

/-- All clauses for the region. -/
def encode (R : Reg) (A : Asm) (full : Bool) : EncM Unit := do
  let {g, d, r, n, N, K, nb, src, isSrc, tg, ..} := R
  let pair (a b : Nat) : Bool := isSrc[a]! || isSrc[b]!
  let low (x : Nat) : Nat := min x (g - x)
  -- distances
  for a in [0:N] do for b in [a:N] do
    if pair a b then
      let ρ := R.rdist b a
      let (z, w) := if a < K then (a, b) else (b, a)
      for f in [0:d+1] do
        let l ← leL R a b f
        if f < low ρ then
          clause `doml #[z, w, f] #[neg l]
          know (neg l)
        if f ≥ min ρ d then
          clause `domh #[z, w, f] #[l]
          know l
  for a in [0:N] do for b in [a:N] do
    if pair a b then for f in [0:d] do clause `mon #[a, b, f] #[neg (← leL R a b f), ← leL R a b (f+1)]
  for e in [0:N] do for a in [0:N] do
    if pair a e then
      let bs := nb[a]!.filter (pair · e)
      for b in bs do
        for f in [0:d] do clause `adj #[a, b, e, f] #[neg (← leL R a e f), ← leL R b e (f+1)]
        if a < b then for f in [0:min ((g-2)/2) d] do
          clause `flat #[a, b, e, f] #[neg (← leL R a e (f+1)), neg (← leL R b e (f+1)), ← leL R a e f, ← leL R b e f]
      if bs.size == r then for f in [0:d] do
        clause `nbr #[a, e, f] (#[neg (← leL R a e (f+1)), ← leL R a e 0] ++ (← nb[a]!.mapM (leL R · e f)))
      for i in [0:bs.size] do for j in [i+1:bs.size] do for f in [0:min ((g-1)/2) d] do
        clause `uniq #[a, bs[i]!, bs[j]!, e, f] #[neg (← leL R bs[i]! e f), neg (← leL R bs[j]! e f), ← leL R a e f]
  -- the case
  for i in [0:A.pos.size] do
    let xs := A.pos[i]!.2
    clause `pos #[i] #[← leL R xs[0]! xs[1]! xs[2]!]
  for i in [0:A.neg.size] do
    let xs := A.neg[i]!.2
    clause `neg #[i] #[neg (← leL R xs[0]! xs[1]! xs[2]!)]
  if A.m > 0 then for s in src do for x in [0:K] do
    if x != s then for b in masks r A.m do
      let l := (← (bits r b).mapM fun i => leL R nb[x]![i]! s A.e).map neg
      if A.z then clause `far #[x, s, b] (#[neg (← leL R x s A.e), ← leL R x s (A.e - 1)] ++ l)
      else clause `far #[x, s, b] (#[← leL R x s A.e] ++ l)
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
    let (_, _, o) ← block ``Var.cnt `wid `sum 0 0 K (K - n + 1) cand (fun x lo hi v => clause `lfr #[x, lo, hi] #[neg red[x]!, v]) 0 cand.size
    clause `totr #[K - n + 1] #[neg o[K - n]!]
  for s in src do for t in [1:(g-1)/2+1] do
    let fixed (x : Nat) : Bool := tg[x]!.isEmpty && R.rdist x s ≤ t
    let c := ((Array.range K).filter fixed).size
    let xs := (Array.range K).filter fun x => !fixed x && low (R.rdist x s) ≤ t
    let m := 2 + r * geoM (r-1) t - c
    if xs.size ≥ m && m > 0 then
      let (_, _, o) ← block ``Var.cnt `wid `sum s t K m xs (fun x lo hi v => do
        clause `lfb #[x, s, t, lo, hi] #[red[x]!, neg (← leL R x s t), v]) 0 xs.size
      clause `totb #[s, t, m] #[neg o[m-1]!]
  -- the order of the children
  for x in [0:K] do
    if R.ord[x]! then for a in [if R.cy[x]! == 0 then 1 else 2 : r-1] do
      let w₁ := nb[x]![a]!
      let w₂ := nb[x]![a+1]!
      let mut q := #[]
      for i in [0:R.ks.size] do q := q.push (2 * (← newVar ``Var.eq #[x, a, i]))
      clause `eq0 #[x, a] #[q[0]!]
      for i in [0:R.ks.size] do
        let c := R.ks[i]!
        for f in [0:d] do
          clause `lexa #[x, a, w₁, w₂, c, i, f] #[neg q[i]!, neg (← leL R w₂ c f), ← leL R w₁ c f]
          if i + 1 < R.ks.size then
            clause `lexb #[x, a, w₁, w₂, c, i, f] #[neg q[i]!, neg (← leL R w₂ c (f+1)), ← leL R w₁ c f, q[i+1]!]
  unless full do return
  -- as many neighbours of `a` near `b` as neighbours of `b` near `a`
  let cc := (Array.range N).map fun a => a < K && isSrc[a]! && nb[a]!.all (isSrc[·]!)
  let comm (a b f : Nat) : EncM Unit := do
    for m in [2:r+1] do for m₁ in masks r m do for m₂ in masks r (r + 1 - m) do
      clause `comm #[a, b, f, m₁, m₂] ((← (bits r m₁).mapM fun i => leL R nb[a]![i]! b f).map neg ++
        (← (bits r m₂).mapM fun i => leL R a nb[b]![i]! f))
  for a in src do for b in [0:K] do
    if (if cc[a]! then !cc[b]! || a < b else isSrc[b]! && a < b && !cc[b]!) then for f in [1:(g-1)/2+1] do
      comm a b f
      comm b a f
  -- the excess
  let q := r - 1
  let dl := 1 + r * geoM q d - n
  let f₀ := max 1 ((g+1)/2 - 1)
  for s in src do
    let mut out : Array (Array Nat) := Array.replicate d #[]
    for f in [f₀:d] do
      let mut xs := #[]
      for x in [0:K] do
        if x != s then
          let kn := (← get).known
          unless kn.contains (← leL R x s (f-1)) do
            let near ← nb[x]!.filterM fun w => return !kn.contains (neg (← leL R w s f))
            if near.size ≥ 2 then for b in [0:q] do xs := xs.push (q * x + b)
      if xs.size > 0 then
        let (_, _, o) ← block ``Var.xc `xwid `xsum s f (q * K) (dl / geoM q (d - f) + 1) xs (fun i lo hi v => do
          let x := i / q
          for m in masks r (i % q + 2) do
            clause `xlf #[x, s, f-1, m, i % q, lo, hi] (#[red[x]!, ← leL R x s (f-1), v] ++
              (← (bits r m).mapM fun i => leL R nb[x]![i]! s f).map neg)) 0 xs.size
        out := out.set! f o
    let rec comb (f tot P : Nat) (ls : Array Nat) (fuel : Nat) : EncM Unit := do
      if tot > dl then clause `totx #[s, P] ls
      else match fuel with
        | 0 => return
        | fuel + 1 =>
          if f < d then
            for p in [0:out[f]!.size+1] do
              comb (f+1) (tot + p * geoM q (d - f)) (P + p <<< (8 * f)) (if p == 0 then ls else ls.push (neg out[f]![p-1]!)) fuel
              if tot + p * geoM q (d - f) > dl then break
    comb f₀ 0 0 #[] d

def natOf (e : Expr) : MetaM Nat := do
  let e ← whnf e
  match e.nat? <|> e.rawNatLit? with
  | some v => return v
  | none => throwError "a number expected: {e}"

partial def listOf (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then return #[e.appFn!.appArg!] ++ (← listOf e.appArg!)
  else if e.isAppOfArity ``List.nil 1 then return #[]
  else throwError "a list expected: {e}"

def varOf (e : Expr) : MetaM (Name × Array Nat) := do
  let e ← whnf e
  let .const c _ := e.getAppFn | throwError "a variable expected: {e}"
  return (c, ← e.getAppArgs.mapM natOf)

/-- Read the tables; `t`: the inner nodes of depth at most `t` are sources. -/
def Reg.of (e : Expr) (n t : Nat) (ks : Array Nat) : MetaM Reg := do
  let e ← whnf e
  let xs ← e.getAppArgs.mapM natOf
  let #[g, d, r, N, K, A, S, Q, _, W, D] := xs | throwError "a table of a region expected"
  let fld (T w i : Nat) : Nat := (T >>> (w * i)) % 2^w
  let nb := (Array.range N).map fun x => if x < K then (Array.range r).map fun i => fld A 16 (r*x+i) else #[fld A 16 (r*x)]
  let mut rd := Array.replicate (N * K) 0
  for w in [0:N] do
    let row := (D >>> (4 * K * w)) % 2^(4*K)
    for z in [0:K] do rd := rd.set! (N * z + w) (fld row 4 z)
  let cy := (Array.range N).map (fld S 8)
  let sr := (Array.range g).map (fld Q 16)
  let src₀ := sr ++ sr.flatMap fun c => (nb[c]!.extract 2 r).filter (· < K)
  let src := src₀ ++ (Array.range K).filter fun x => !src₀.contains x && rd[x]! ≤ t
  let isSrc := (Array.range N).map src.contains
  let tg := (Array.range N).map fun w => (Array.range (min w K)).filter fun z => g ≤ rd[N * z + w]!
  return {g, d, r, n, N, K, nb, rd, cy, ord := (Array.range N).map W.testBit, ks, src, isSrc, tg}

/-- `regq_refute P thm : I t f opts` -/
elab "regq_refute " x:ident thm:ident " : " I:ident t:num f:num opts:str* : command => do
  let pre ← resolveProb x.getId
  let nm := (← getCurrNamespace) ++ thm.getId
  liftTermElabM do
    let I ← Term.elabTerm I none
    let some e ← unfoldDefinition? I | throwError "a definition expected"
    let #[T, n, ks, pos, neg, m, e, z] := e.getAppArgs | throwError "`CInp T n ks pos neg m e z` expected"
    let R ← Reg.of T (← natOf n) t.getNat (← (← listOf ks).mapM (fun e => natOf e))
    let A : Asm := ⟨← (← listOf pos).mapM (fun e => varOf e), ← (← listOf neg).mapM (fun e => varOf e), ← natOf m, ← natOf e, (← whnf z).isConstOf ``Bool.true⟩
    let ((), E) ← (encode R A (f.getNat != 0)).run
      {le := Array.replicate (R.N * R.N * (R.d + 1)) 0, pt := Array.replicate (R.N * R.N) 0}
    refuteMany pre nm E.C (opts.map (·.getString))

/-- `regq_problem P I`: the problem and its clause families; `I` is `CInp T n ks pos neg m e z`. -/
macro "regq_problem " P:ident I:ident : command => do
  let fams := #["doml", "domh", "mon", "adj", "nbr", "uniq", "flat", "comm", "nored", "lfb", "lfr", "wid", "sum", "totb", "totr", "ptc",
    "ptlf", "rdc", "rdl", "rep", "cpu", "cpd", "sees", "one", "sib", "eq0", "lexa", "lexb", "xlf", "xwid", "xsum", "totx"]
  let cs ← fams.mapM fun f => do
    let i := mkIdent (.mkSimple f)
    let p := mkIdent (``Inputs ++ .mkSimple f)
    `(command| sat_family $P $i := fun V (h : $I V) => $p (CInp.base h))
  let c ← `(command| sat_problem $P : $I)
  let d₁ ← `(command| sat_family $P $(mkIdent `pos) := fun V (h : $I V) => CInp.pos h)
  let d₂ ← `(command| sat_family $P $(mkIdent `neg) := fun V (h : $I V) => CInp.neg h)
  let d₃ ← `(command| sat_family $P $(mkIdent `far) := fun V (h : $I V) => CInp.far h)
  return ⟨mkNullNode (#[c] ++ cs ++ #[d₁, d₂, d₃])⟩

end LeapsInBounds.Proofs.RegQ
