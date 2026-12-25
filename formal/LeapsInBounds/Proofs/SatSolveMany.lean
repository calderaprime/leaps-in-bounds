module

public import LeapsInBounds.Proofs.SatSolve
public meta import LeapsInBounds.Proofs.SatSolve

/-!
# Refutations with many clauses

`refuteMany` is `SatSolve`'s `refute` with constants of its own for every problem in place of the few constants that every clause and every
variable uses (`P.k.a := a Inp`, `P.k.t : true = true`, `P.k.le := Var.le`, …). A program that lists the users of every constant then has
short lists, also with hundreds of thousands of clauses in many problems. As there, nothing here is trusted.
-/

public meta section

namespace SatKernel
open Lean Meta Elab Command

private def ar (a b : Expr) : Expr := .forallE `x a b .default
private def lm (a b : Expr) : Expr := .lam `x a b .default
private def addThm (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name, levelParams := [], type, value})
private def addProp (name : Name) (value : Expr) : CoreM Unit :=
  addDecl (forceExpose := true) (.defnDecl {name, levelParams := [], type := .sort .zero, value, hints := .abbrev, safety := .safe})
private def ty (vars : Array VarC) (l : Nat) : Expr :=
  let v := vars[l/2]!; if l%2 == 0 then v.a else v.b
private def rule (vars : Array VarC) (l : Nat) : Expr :=
  let v := vars[l/2]!; if l%2 == 0 then v.n else v.p
private def solved (P : Prob) (vars : Array VarC) (c : Expr) (lits : Array Nat) (j : Nat) : Expr :=
  let l := lits[j]!
  mkApp4 ((lits.eraseIdxIfInBounds j).foldl (fun e l => .app e (ty vars l)) (.const (dirName P.pre lits.size j) []))
    (ty vars l) (ty vars (l ^^^ 1)) (rule vars l) c

/-- **Refute** the clauses `C` of the problem `pre`; gives the theorem `thm : ∀ V, ¬ Inp V`. -/
def refuteMany (pre thm : Name) (C : Cnf) (opts : Array String) : MetaM Unit :=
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
  -- constants of this problem in place of those that every problem would use
  let al (s : String) : Name := .str (.str pre "k") s
  let cA : Expr := .const (al "a") []
  let cB : Expr := .const (al "b") []
  let abbr (nm : Name) (type value : Expr) : CoreM Unit :=
    addDecl (forceExpose := true) (.defnDecl {name := nm, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  abbr (al "a") (ar P.iota (.sort .zero)) (P.gen ``SatKernel.a)
  abbr (al "b") (ar P.iota (.sort .zero)) (P.gen ``SatKernel.b)
  addThm (al "mkB") (.forallE `i P.iota (ar (ar (.app cA (.bvar 0)) P.F) (.app cB (.bvar 1))) .default) (P.gen ``SatKernel.mkB)
  addThm (al "mkA") (.forallE `i P.iota (ar (ar (.app cB (.bvar 0)) P.F) (.app cA (.bvar 1))) .default) (P.gen ``SatKernel.mkA)
  let tt : Expr := .const (al "t") []
  let tr : Expr := .const ``Bool.true []
  addThm (al "t") (mkApp3 (.const ``Eq [1]) (.const ``Bool []) tr tr) (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) tr)
  let .inductInfo iv ← getConstInfo P.iota.constName! | throwError "the type of variables must be an inductive type"
  for c in iv.ctors do
    let .ctorInfo ci ← getConstInfo c | throwError "constructor expected"
    abbr (al c.getString!) ci.type (.const c [])
  -- variables that occur
  let mut vars : Array VarC := Array.replicate C.vars.size default
  let mut seen := Array.replicate C.vars.size false
  for c in lits do for l in c do seen := seen.set! (l/2) true
  for i in [0:C.vars.size] do
    if seen[i]! then
      let v := VarC.of pre i
      vars := vars.set! i v
      let (c, xs) := C.vars[i]!
      let x := xs.foldl (fun e x => .app e (.lit (.natVal x))) (.const (al c.getString!) [])
      addProp v.a.constName! (.app cA x)
      addProp v.b.constName! (.app cB x)
      addThm v.n.constName! (ar (ar v.a P.F) v.b) (.app (.const (al "mkB") []) x)
      addThm v.p.constName! (ar (ar v.b P.F) v.a) (.app (.const (al "mkA") []) x)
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
      addThm nm (l.foldr (fun l e => ar (ty vars l) e) P.F) ((List.range nc).foldl (fun e _ => .app e tt) (xs.foldl (fun e x => .app e (.lit (.natVal x))) h))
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
