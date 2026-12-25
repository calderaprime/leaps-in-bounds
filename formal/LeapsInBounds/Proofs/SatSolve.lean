module

public meta import Lean.Elab.Command
public meta import Lean.Meta.AppBuilder

/-!
# Refutations of propositional formulas, found while compiling and checked by the kernel

`Inp : (ι → Prop) → Prop` says that a valuation `V` of the variables `ι` satisfies a list of clause families. To show
`∀ V, ¬ Inp V` we fix one valuation `model Inp` (which satisfies `Inp` if any does) and write
* `F Inp` for "`model Inp` does not satisfy `Inp`" (the goal),
* `a Inp i` for "variable `i` is false, or the goal holds", `b Inp i` for "variable `i` is true, or the goal holds".
A clause becomes a function from "all its literals are false" to `F Inp`; all statements are closed terms.

* `sat_problem P : Inp` makes the goal `P.F` and the resolution rules `P.d.k.j` for clauses of `k` literals.
* `sat_family P fam := t` translates `t : ∀ V, Inp V → ∀ (parameters), (conditions) → clause` to the closed form.
* `refute` takes a list of clauses, each an instance of a family, runs the SAT solver that comes with Lean (CaDiCaL,
  the one `bv_decide` uses) and turns its proof into one theorem `P.c.j` per clause that is needed. For variable
  number `i` it makes the short names `P.a.i := a Inp v`, `P.b.i := b Inp v` and `P.n.i : (P.a.i → P.F) → P.b.i`,
  `P.p.i : (P.b.i → P.F) → P.a.i`.
Nothing here is trusted: neither the solver nor these commands nor the list of clauses. Every theorem is a proof term that
the kernel checks like any other; a mistake gives an error, not a wrong theorem. No axioms are used besides the standard ones.
-/

@[expose] public section

namespace SatKernel

variable {ι : Type} {Inp : (ι → Prop) → Prop}

instance : Nonempty (ι → Prop) := ⟨fun _ => True⟩

/-- One valuation, satisfying `Inp` if any does. -/
noncomputable def model (Inp : (ι → Prop) → Prop) : ι → Prop := Classical.epsilon Inp

theorem model_spec {V : ι → Prop} (h : Inp V) : Inp (model Inp) := Classical.epsilon_spec ⟨V, h⟩

/-- The goal. -/
def F (Inp : (ι → Prop) → Prop) : Prop := Inp (model Inp) → False
/-- Variable `i` is false (or the goal holds). -/
def a (Inp : (ι → Prop) → Prop) (i : ι) : Prop := model Inp i → F Inp
/-- Variable `i` is true (or the goal holds). -/
def b (Inp : (ι → Prop) → Prop) (i : ι) : Prop := a Inp i → F Inp

theorem mkB (Inp : (ι → Prop) → Prop) (i : ι) (h : a Inp i → F Inp) : b Inp i := h
theorem mkA (Inp : (ι → Prop) → Prop) (i : ι) (h : b Inp i → F Inp) : a Inp i := fun v => h (fun g => g v)
theorem toT (hI : Inp (model Inp)) {i : ι} (h : b Inp i) : model Inp i :=
  Classical.byContradiction fun n => h (fun v => absurd v n) hI
theorem toN (hI : Inp (model Inp)) {i : ι} (h : a Inp i) : ¬ model Inp i := fun v => h v hI

/-- `Refutes V l`: not all literals of `l` are false; `(true, i)` is the literal `i`, `(false, i)` its negation. -/
def Refutes (V : ι → Prop) (l : List (Bool × ι)) : Prop :=
  l.rec False (fun p _ r => p.1.rec (V p.2 → r) (¬ V p.2 → r))

/-- The closed form of `Refutes`. -/
def Clause (Inp : (ι → Prop) → Prop) (l : List (Bool × ι)) : Prop :=
  l.rec (F Inp) (fun p _ r => p.1.rec (b Inp p.2 → r) (a Inp p.2 → r))

theorem clause_of : ∀ l : List (Bool × ι), (Inp (model Inp) → Refutes (model Inp) l) → Clause Inp l
  | [], h => fun hI => h hI
  | (true, _) :: l, h => fun x => clause_of l fun hI => h hI (toN hI x)
  | (false, _) :: l, h => fun x => clause_of l fun hI => h hI (toT hI x)

theorem finish (h : F Inp) (V : ι → Prop) : ¬ Inp V := fun hV => h (model_spec hV)

end SatKernel

end

public meta section

namespace SatKernel
open Lean Meta Elab Command

private def ar (a b : Expr) : Expr := .forallE `x a b .default
private def lm (a b : Expr) : Expr := .lam `x a b .default

/-- the closed terms of a problem -/
structure Prob where
  pre : Name
  iota : Expr
  inp : Expr
  F : Expr

def Prob.of (pre : Name) (iota inp : Expr) : Prob := {pre, iota, inp, F := .const (.str pre "F") []}

/-- `SatKernel.n` applied to the problem -/
def Prob.gen (P : Prob) (n : Name) : Expr := mkApp2 (.const n []) P.iota P.inp

/-- the names `P.a.i`, `P.b.i`, `P.n.i`, `P.p.i` of variable `i` -/
structure VarC where
  a : Expr
  b : Expr
  n : Expr
  p : Expr
  deriving Inhabited

def VarC.of (pre : Name) (i : Nat) : VarC :=
  let c (s : String) : Expr := .const (.num (.str pre s) i) []
  ⟨c "a", c "b", c "n", c "p"⟩

def dirName (pre : Name) (k j : Nat) : Name := .num (.num (.str pre "d") k) j
def cName (pre : Name) (i : Nat) : Name := .num (.str pre "c") i

/-- largest clause length with ready-made resolution rules -/
def kmax : Nat := 8

/-- For a clause with `k` literals and pivot `A` at position `j`:
`∀ X₁ … X_{k-1} A B, ((A → F) → B) → (X₁ → … → A → … → F) → X₁ → … → X_{k-1} → B` -/
def dirDecl (P : Prob) (k j : Nat) : Declaration :=
  let prp : Expr := .sort .zero
  -- levels: X_i : i, A : k-1, B : k, the rule for the pivot : k+1, the clause : k+2, x_i : k+3+i, the pivot assumption : 2k+2
  let bv (d l : Nat) : Expr := .bvar (d-1-l)
  let nty := ar (ar (bv (k+1) (k-1)) P.F) (bv (k+2) k)
  let hty := (List.range k).foldr (fun i e =>
    let d := k + 2 + i
    ar (if i < j then bv d i else if i == j then bv d (k-1) else bv d (i-1)) e) P.F
  let bodyTy := (List.range (k-1)).foldr (fun i e => ar (bv (k+3+i) i) e) (bv (2*k+2) k)
  let d := 2*k+3
  let app := (List.range k).foldl (fun e i =>
    .app e (if i < j then bv d (k+3+i) else if i == j then bv d (2*k+2) else bv d (k+2+i))) (bv d (k+2))
  let val := .app (bv (2*k+2) (k+1)) (lm (bv (2*k+2) (k-1)) app)
  let val := (List.range (k-1)).foldr (fun i e => lm (bv (k+3+i) i) e) val
  let ty := (List.range (k+1)).foldr (fun _ e => ar prp e) (ar nty (ar hty bodyTy))
  let val := (List.range (k+1)).foldr (fun _ e => lm prp e) (lm nty (lm hty val))
  .thmDecl {name := dirName P.pre k j, levelParams := [], type := ty, value := val}

private def addThm (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name, levelParams := [], type, value})
/-- a proposition with a short name; the body stays visible to later modules -/
private def addProp (name : Name) (value : Expr) : CoreM Unit :=
  addDecl (forceExpose := true) (.defnDecl {name, levelParams := [], type := .sort .zero, value, hints := .abbrev, safety := .safe})

/-- `sat_problem P : Inp` -/
elab "sat_problem " x:ident " : " t:term : command => do
  let pre := (← getCurrNamespace) ++ x.getId
  liftTermElabM do
    let inp ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let inp ← instantiateMVars inp
    let .forallE _ (.forallE _ iota _ _) _ _ ← whnf (← inferType inp) | throwError "expected a predicate on valuations"
    unless inp.isConst && iota.isConst do throwError "the predicate and the type of variables must be constants"
    -- remember the predicate as the type of `P.inp`
    addDecl (.thmDecl {name := .str pre "inp", levelParams := [], type := ← mkEq inp inp, value := ← mkEqRefl inp})
    let P := Prob.of pre iota inp
    addProp (.str pre "F") (P.gen ``SatKernel.F)
    for k in [1:kmax+1] do for j in [0:k] do addDecl (dirDecl P k j)

def getProb (pre : Name) : CoreM Prob := do
  let some ci := (← getEnv).find? (.str pre "inp") | throwError "unknown problem {pre}"
  let .app (.app (.app _ ty) inp) _ := ci.type | throwError "bad problem {pre}"
  let .forallE _ (.forallE _ iota _ _) _ _ := ty | throwError "bad problem {pre}"
  return Prob.of pre iota inp

/-- the problem name, relative to the current namespace -/
def resolveProb (n : Name) : CommandElabM Name := do
  let ns ← getCurrNamespace
  return if (← getEnv).contains (.str (ns ++ n) "inp") then ns ++ n else n

/-- Translate `e : ty`, a clause family for the valuation `model Inp` (given `hI`), to the closed form. -/
partial def famGo (P : Prob) (hI ty e : Expr) (xs : Array Expr) (clean : Bool) : MetaM (Expr × Expr) := do
  let isLit (t : Expr) : Bool := t.isApp && t.appFn!.isAppOfArity ``SatKernel.model 2
  let ty := ty.headBeta
  match ty with
  | .forallE nm d bd bi =>
    let d := d.headBeta
    let lit (A i : Expr) (conv : Name) : MetaM (Expr × Expr) :=
      withLocalDeclD nm (.app A i) fun h => do
        let h' := mkAppN (.const conv []) #[P.iota, P.inp, hI, i, h]
        famGo P hI (bd.instantiate1 h') (.app e h') (xs.push h) true
    if isLit d then lit (P.gen ``SatKernel.b) d.appArg! ``SatKernel.toT
    else if d.isAppOfArity ``Not 1 && isLit d.appArg!.headBeta then lit (P.gen ``SatKernel.a) d.appArg!.headBeta.appArg! ``SatKernel.toN
    else
      if clean then throwError "parameters and conditions must come before the literals"
      withLocalDecl nm bi d fun h => famGo P hI (bd.instantiate1 h) (.app e h) (xs.push h) false
  | _ =>
    if ty.isConstOf ``False then
      return (← mkForallFVars xs (P.gen ``SatKernel.F), ← mkLambdaFVars xs (← mkLambdaFVars #[hI] e))
    else if ty.isAppOfArity ``Refutes 3 && !clean then
      let l := ty.appArg!
      return (← mkForallFVars xs (mkApp3 (.const ``Clause []) P.iota P.inp l),
        ← mkLambdaFVars xs (mkAppN (.const ``clause_of []) #[P.iota, P.inp, l, ← mkLambdaFVars #[hI] e]))
    else throwError "not a clause family: {ty}"

/-- `sat_family P name := t` with `t : ∀ V, Inp V → …` (`V` may be implicit) -/
elab "sat_family " x:ident n:ident " := " t:term : command => do
  let pre ← resolveProb x.getId
  liftTermElabM do
    let P ← getProb pre
    let model := mkApp2 (.const ``SatKernel.model []) P.iota P.inp
    let good := Expr.app P.inp model
    withLocalDeclD `hI good fun hI => do
      let mut e ← Term.elabTerm t none
      if let .forallE _ (.forallE ..) _ _ ← whnfCore (← inferType e) then e := .app e model
      let .forallE _ d _ _ ← whnfCore (← inferType e) | throwError "expected `∀ V, Inp V → …`"
      unless ← isDefEq d good do throwError "expected `∀ V, Inp V → …`"
      e ← instantiateMVars (.app e hI)
      if e.hasExprMVar then throwError "unassigned metavariables in {e}"
      let ty ← Core.transform (← instantiateMVars (← inferType e)) (pre := fun
        | .mdata _ e => return .visit e
        | _ => return .continue)
      let (ty, val) ← famGo P hI ty e #[] false
      addDecl (.thmDecl {name := (.str pre "fam") ++ n.getId, levelParams := [], type := ty, value := val})


/-! ### From a solver's proof to theorems

A literal is a number: `2 i` for "variable `i` is true", `2 i + 1` for "variable `i` is false". -/

/-- stands for anything that goes wrong; the kernel rejects it -/
def bad : Expr := .const `SatKernel.badReference []

/-- A clause family: constant, number of parameters, number of conditions `… = true`. -/
def famOf (pre n : Name) : MetaM (Expr × Nat × Nat) := do
  let nm := (.str pre "fam") ++ n
  let some ci := (← getEnv).find? nm | throwError "unknown clause family {nm}"
  let rec go (ty : Expr) (p c : Nat) : Nat × Nat :=
    match ty with
    | .forallE _ d b _ =>
      if d.isConstOf ``Nat && c == 0 then go b (p+1) c
      else if d.isAppOfArity ``Eq 3 then go b p (c+1)
      else (p, c)
    | _ => (p, c)
  let (p, c) := go ci.type 0 0
  return (.const nm [], p, c)

private def rfls (e : Expr) : Nat → Expr
  | 0 => e
  | n+1 => rfls (.app e (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))) n


/-- The clauses of a problem: `vars i` is a constructor of `ι` with its arguments, clause number `j` has the literals
`lits j` and is the instance of the clause family `tag j`. -/
structure Cnf where
  vars : Array (Name × Array Nat) := #[]
  lits : Array (Array Nat) := #[]
  tag : Array (Name × Array Nat) := #[]
  deriving Inhabited

/-- Write the clauses in DIMACS form. -/
def Cnf.write (C : Cnf) (file : System.FilePath) : IO Unit := do
  let h ← IO.FS.Handle.mk file .write
  h.putStr s!"p cnf {C.vars.size} {C.lits.size}\n"
  let mut s := ""
  for c in C.lits do
    for l in c do
      s := if l % 2 == 0 then s ++ toString (l/2 + 1) ++ " " else s ++ "-" ++ toString (l/2 + 1) ++ " "
    s := s ++ "0\n"
    if s.utf8ByteSize > 1000000 then
      h.putStr s
      s := ""
  h.putStr s

/-- A proof: step number `i` has the literals `lits i` and follows by unit propagation through the clauses `hints i`;
clauses are numbered from `0`, first the given ones, then the steps. -/
structure Steps where
  lits : Array (Array Nat) := #[]
  hints : Array (Array Nat) := #[]

/-- Read a natural number; returns it and the position after it. -/
partial def natAt (b : ByteArray) (i r : Nat) : Nat × Nat :=
  let x := (b.get! i).toNat
  if 48 ≤ x && x ≤ 57 then natAt b (i+1) (10 * r + (x - 48)) else (r, i)

/-- Read literals up to a `0`. -/
partial def litsAt (b : ByteArray) (i : Nat) (r : Array Nat) : Array Nat × Nat :=
  if b.get! i == 45 then
    let (x, i) := natAt b (i+1) 0
    litsAt b (i+1) (r.push (2*(x-1) + 1))
  else
    let (x, i) := natAt b i 0
    if x == 0 then (r, i+1) else litsAt b (i+1) (r.push (2*(x-1)))

/-- Read clause numbers up to a `0`. -/
partial def idsAt (b : ByteArray) (num : Array Nat) (i : Nat) (r : Array Nat) : Array Nat × Nat :=
  let (x, i) := natAt b i 0
  if x == 0 then (r, i+1) else idsAt b num (i+1) (r.push (num.getD x 0))

partial def lineEnd (b : ByteArray) (i : Nat) : Nat := if i < b.size && b.get! i != 10 then lineEnd b (i+1) else i+1

/-- Read a proof in LRAT form (text) up to the empty clause; `num` translates the solver's numbers of clauses. -/
partial def readLrat (b : ByteArray) (n i : Nat) (num : Array Nat) (S : Steps) : Option Steps :=
  if i ≥ b.size then none else
    let (x, i) := natAt b i 0
    if b.get! (i+1) == 100 then readLrat b n (lineEnd b i) num S else
      let (l, i) := litsAt b (i+1) #[]
      let (h, i) := idsAt b num i #[]
      let num := if num.size ≤ x then num ++ Array.replicate (x + 1 - num.size) 0 else num
      let ⟨ls, hs⟩ := S
      let num := num.set! x (n + ls.size)
      let e := l.isEmpty
      let S : Steps := ⟨ls.push l, hs.push h⟩
      if e then some S else readLrat b n (lineEnd b (i-1)) num S

/-- Run the solver of the Lean installation. -/
def solve (C : Cnf) (opts : Array String) : IO Steps :=
  IO.FS.withTempDir fun dir => do
    let cnf := dir / "p.cnf"
    let prf := dir / "p.lrat"
    C.write cnf
    let exe := (← IO.appDir) / "cadical"
    let r ← IO.Process.output {cmd := exe.toString, args := #["-q", "--lrat", "--no-binary"] ++ opts ++ #[cnf.toString, prf.toString]}
    unless r.exitCode == 20 do throw <| IO.userError s!"the solver found no refutation (exit code {r.exitCode}) {r.stderr}"
    let n := C.lits.size
    let some S := readLrat (← IO.FS.readBinFile prf) n 0 ((Array.range (n+1)).map (· - 1)) {}
      | throw <| IO.userError "the solver's proof does not end with the empty clause"
    return S

/-- Which clauses the last step needs. -/
def needed (n : Nat) (S : Steps) : Array Bool := Id.run do
  let m := S.lits.size
  let mut u := (Array.replicate (n + m) false).set! (n + m - 1) true
  for k in [0:m] do
    let i := m - 1 - k
    if u[n+i]! then for h in S.hints[i]! do u := u.set! h true
  return u

/-- Keep only what the last step needs. -/
def shrink (C : Cnf) (S : Steps) : Cnf × Steps := Id.run do
  let n := C.lits.size
  let need := needed n S
  let mut num := Array.replicate need.size 0
  let mut lits := #[]
  let mut tag := #[]
  for i in [0:n] do
    if need[i]! then
      num := num.set! i lits.size
      lits := lits.push C.lits[i]!
      tag := tag.push C.tag[i]!
  let k := lits.size
  let mut ls := #[]
  let mut hs := #[]
  for i in [0:S.lits.size] do
    if need[n+i]! then
      num := num.set! (n+i) (k + ls.size)
      ls := ls.push S.lits[i]!
      hs := hs.push (S.hints[i]!.map (num[·]!))
  return ({C with lits, tag}, ⟨ls, hs⟩)

def Steps.size (S : Steps) : Nat := S.hints.foldl (fun s h => s + h.size) 0

/-- Solve, and solve again with only the clauses that were needed, as long as the proof gets shorter, at most `k` times. -/
partial def solveShort (C : Cnf) (opts : Array String) (k : Nat) : IO (Cnf × Steps) := do
  let (C, S) := shrink C (← solve C opts)
  let rec go (C : Cnf) (S : Steps) (s k : Nat) : IO (Cnf × Steps) := do
    if k == 0 then return (C, S)
    let (C', S') := shrink C (← solve C opts)
    let s' := S'.size
    if s' < s then go C' S' s' (k-1) else return (C, S)
  go C S S.size k

private def ty (vars : Array VarC) (l : Nat) : Expr :=
  let v := vars[l/2]!; if l%2 == 0 then v.a else v.b
/-- the rule "if `l` is not false then it is true" -/
private def rule (vars : Array VarC) (l : Nat) : Expr :=
  let v := vars[l/2]!; if l%2 == 0 then v.n else v.p

/-- The position of the first literal that is not known to be false (`lits.size` if there is none). -/
partial def openLit (lits stamp : Array Nat) (cur j : Nat) : Nat :=
  if j < lits.size then (if stamp[lits[j]!]! == cur then openLit lits stamp cur (j+1) else j) else j

def total₁ (a : Array Nat) : Nat := a.foldl (· + ·) 0

/-- For every clause the number of times each of its literals becomes true by unit propagation, at `off c + position`,
and the number of times all its literals are false, at `off c + size`. -/
def uses (lits hints : Array (Array Nat)) (off : Array Nat) (n nv total : Nat) : Array Nat := Id.run do
  let mut cnt := Array.replicate total 0
  let mut stamp := Array.replicate (2*nv) 0
  for i in [0:hints.size] do
    for l in lits[n+i]! do stamp := stamp.set! l (i+1)
    for h in hints[i]! do
      let c := lits[h]!
      let j := openLit c stamp (i+1) 0
      cnt := cnt.modify (off[h]! + j) (· + 1)
      if j < c.size then stamp := stamp.set! (c[j]! ^^^ 1) (i+1)
  return cnt

/-- The clause `c` with literals `lits` solved for the one at position `j`, from the rules `P.d.k.j`. -/
private def solved (P : Prob) (vars : Array VarC) (c : Expr) (lits : Array Nat) (j : Nat) : Expr :=
  let l := lits[j]!
  mkApp4 ((lits.eraseIdxIfInBounds j).foldl (fun e l => .app e (ty vars l)) (.const (dirName P.pre lits.size j) []))
    (ty vars l) (ty vars (l ^^^ 1)) (rule vars l) c

/-- **Refute** the clauses `C` of the problem `pre`; gives the theorem `thm : ∀ V, ¬ Inp V`. -/
def refute (pre thm : Name) (C : Cnf) (opts : Array String) : MetaM Unit :=
  withOptions (fun o => Elab.async.set (maxRecDepth.set (maxHeartbeats.set o 0) 1000000) false) do
  let t0 ← IO.monoMsNow
  let P ← getProb pre
  let size := s!"{C.vars.size} variables, {C.lits.size} clauses"
  let (C, S) ← solveShort C opts 3
  let t1 ← IO.monoMsNow
  let n := C.lits.size
  let mut lits := C.lits ++ S.lits
  let hints := S.hints
  let mut off := #[]
  let mut total := 0
  for c in lits do
    off := off.push total
    total := total + c.size + 1
  let cnt := uses lits hints off n C.vars.size total
  -- variables that occur
  let mut vars : Array VarC := Array.replicate C.vars.size default
  let mut seen := Array.replicate C.vars.size false
  for c in lits do for l in c do seen := seen.set! (l/2) true
  for i in [0:C.vars.size] do
    if seen[i]! then
      let v := VarC.of pre i
      vars := vars.set! i v
      let (c, xs) := C.vars[i]!
      let x := xs.foldl (fun e x => .app e (.lit (.natVal x))) (.const c [])
      addProp v.a.constName! (.app (P.gen ``SatKernel.a) x)
      addProp v.b.constName! (.app (P.gen ``SatKernel.b) x)
      addThm v.n.constName! (ar (ar v.a P.F) v.b) (.app (P.gen ``SatKernel.mkB) x)
      addThm v.p.constName! (ar (ar v.b P.F) v.a) (.app (P.gen ``SatKernel.mkA) x)
  -- `hd[off c + j]`: clause `c` solved for its literal at position `j`; a derived clause that
  -- is only used for one of its literals is stored in this form (`last`)
  let mut hd : Array Expr := Array.replicate total bad
  let mut fact : Array Expr := Array.replicate (2 * C.vars.size) bad
  let mut stamp : Array Nat := Array.replicate (2 * C.vars.size) 0
  let mut fams : Std.HashMap Name (Expr × Nat) := {}
  let mut nh := 0; let mut nl := 0; let mut ni := 0
  for i in [0:lits.size] do
    let l := lits[i]!
    let o := off[i]!
    let k := l.size
    let nm := cName pre i
    let mut l := l
    let mut last := false                        -- solved for the last literal
    let mut cn : Array Nat := (Array.range k).map fun j => cnt[o + j]!
    if i < n then
      ni := ni + 1
      let (f, xs) := C.tag[i]!
      unless fams.contains f do
        let (h, _, nc) ← famOf pre f
        fams := fams.insert f (h, nc)
      let (h, nc) := fams.getD f (bad, 0)
      addThm nm (l.foldr (fun l e => ar (ty vars l) e) P.F) (rfls (xs.foldl (fun e x => .app e (.lit (.natVal x))) h) nc)
    else
      nl := nl + 1
      let mut p := 0
      for j in [0:k] do if cn[j]! > 0 then p := j
      if k > 0 && cn.getD p 0 > 0 && total₁ cn == cn.getD p 0 && cnt[o + k]! == 0 then
        last := true
        l := (l.eraseIdxIfInBounds p).push l[p]!
        cn := (cn.eraseIdxIfInBounds p).push cn[p]!
        lits := lits.set! i l
      for j in [0:k] do
        fact := fact.set! l[j]! (.bvar (k-1-j))
        stamp := stamp.set! l[j]! (i+1)
      let mut e := bad
      for h in hints[i-n]! do
        nh := nh + 1
        let c := lits[h]!
        let j := openLit c stamp (i+1) 0
        let mut as := #[]
        for t in [0:c.size] do if t != j then as := as.push fact[c[t]!]!
        if j < c.size then
          let mut s := hd[off[h]! + j]!
          if s == bad then
            s := solved P vars (.const (cName pre h) []) c j
            hd := hd.set! (off[h]! + j) s
          let x := c[j]! ^^^ 1
          fact := fact.set! x (mkAppN s as)
          stamp := stamp.set! x (i+1)
        else
          e := mkAppN (.const (cName pre h) []) as
      if last then
        let x := l[k-1]!
        let o := l.pop
        addThm nm (o.foldr (fun l e => ar (ty vars l) e) (ty vars (x ^^^ 1)))
          (o.foldr (fun l e => lm (ty vars l) e) (.app (rule vars x) (lm (ty vars x) e)))
      else
        addThm nm (l.foldr (fun l e => ar (ty vars l) e) P.F) (l.foldr (fun l e => lm (ty vars l) e) e)
    -- the solved forms that are used
    for j in [0:k] do
      if last && j + 1 == k then hd := hd.set! (o + j) (.const nm [])
      else if cn[j]! > 0 then
        unless (← getEnv).contains (dirName pre k j) do addDecl (dirDecl P k j)
        if cn[j]! > 2 then
          let x := l[j]!
          let r := l.eraseIdxIfInBounds j
          let e := (List.range k).foldl (fun e i => .app e (.bvar (if i < j then k-1-i else if i == j then 0 else k-i))) (.const nm [])
          let sn : Name := .num (.num (.str pre "s") i) j
          addThm sn (r.foldr (fun l e => ar (ty vars l) e) (ty vars (x ^^^ 1)))
            (r.foldr (fun l e => lm (ty vars l) e) (.app (rule vars x) (lm (ty vars x) e)))
          hd := hd.set! (o + j) (.const sn [])
  let val := mkApp3 (.const ``SatKernel.finish []) P.iota P.inp (.const (cName pre (lits.size - 1)) [])
  addDecl (.thmDecl {name := thm, levelParams := [], type := ← inferType val, value := val})
  let t2 ← IO.monoMsNow
  logInfo m!"{size}; solver {t1-t0} ms; used: {ni} clauses, {nl} steps, {nh} hints; theorems {t2-t1} ms"

end SatKernel
