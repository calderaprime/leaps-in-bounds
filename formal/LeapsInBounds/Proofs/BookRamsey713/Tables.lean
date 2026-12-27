module
public import LeapsInBounds.Proofs.BookRamseyClasses.Tables
public meta import LeapsInBounds.Proofs.BookRamseyClasses.Tables
public meta import LeapsInBounds.Proofs.BookRamseyClasses.Parse
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open Lean Elab Term LeapsInBounds.Proofs.BookRamseyClasses
meta section
structure PrmR where
  m : Int
  n : Int
  lo : Bool → Int
  hi : Bool → Int
  root : Bool
def conVecK (p : PrmR) (t sig kind u : Nat) (pr : Nat × Nat) : Option (Array Int) := Id.run do
  let colS := fun u => !bitN sig (posM u u)
  let adjS := fun u x => bitN sig (posM u x)
  let cntF := fun (q : Nat → Bool) => Int.ofNat ((List.range t).filter q).length
  let oneIf := fun (b : Bool) => if b then (1 : Int) else 0
  let mut cap : Int := 0
  if kind < 4 then
    if !(u < t) then return none
    let nb := cntF fun x => x != u && adjS u x
    let r := oneIf (p.root && colS u)
    if kind = 0 then cap := p.hi (colS u) - r - nb
    else if kind = 1 then cap := r + nb - p.lo (colS u)
    else if kind = 2 then
      if !(p.root && colS u) then return none
      cap := p.m - 1 - cntF fun x => x != u && adjS u x && colS x
    else
      if !(p.root && !colS u) then return none
      cap := p.n - 1 - cntF fun x => x != u && !adjS u x && !colS x
  else
    let (a, b) := pr
    if !(a < t && b < t && adjS a b == (kind == 4)) then return none
    let c := cntF fun x => x != a && x != b && (adjS a x == (kind == 4)) && (adjS b x == (kind == 4))
    let r := if kind = 4 then p.root && colS a && colS b else p.root && !colS a && !colS b
    cap := (if kind = 4 then p.m else p.n) - 1 - c - oneIf r
  let mut v : Array Int := #[cap]
  for e in [0:2 ^ (t + 1)] do
    let au := fun j => bitN e j
    let col := !bitN e t
    let s : Bool :=
      if kind = 0 || kind = 1 then au u
      else if kind = 2 then col && au u
      else if kind = 3 then !col && !au u
      else if kind = 4 then au pr.1 && au pr.2
      else !au pr.1 && !au pr.2
    v := v.push (if s then (if kind = 1 then 1 else -1) else 0)
  return some v
def conVecR (p : PrmR) (t sig g : Nat) : Option (Array Int) :=
  conVecK p t sig (g / 3) (g % 3) ([(0, 1), (0, 2), (1, 2)].getD (g % 3) (0, 0))
def conVec4 (p : PrmR) (t sig g : Nat) : Option (Array Int) :=
  if g < 16 then conVecK p t sig (g / 4) (g % 4) (0, 0)
  else conVecK p t sig (if g < 22 then 4 else 5) 0
    ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)].getD ((g - 16) % 6) (0, 0))
partial def readBlockG (p : PrmR) (a : Array Char) (i : Nat) :
    Except String (Nat × Nat × Array (Array Int) × Nat) := do
  let (t, i) := readNat a i 0
  let (s, i) := readNat a i 0
  let (count, i) := readNat a i 0
  let n := 2 ^ (t + 1) + 1
  let mut Q : Array (Array Int) := Array.replicate n (Array.replicate n 0)
  let mut i := i
  for _ in [0:count] do
    let (h, j) := readNat a i 0
    i := j
    if h = 40 then
      let (c, j) := readNat a i 0
      let (e, j) := readNat a j 0
      let (y, j) := readNat a j 0
      i := j
      if let some g := conVec4 p t s c then Q := addOuter Q y (basisV n e) g
    else if h = 41 then
      let (c, j) := readNat a i 0
      let (d, j) := readNat a j 0
      let (y, j) := readNat a j 0
      i := j
      if let some x := conVec4 p t s c then
        if let some z := conVec4 p t s d then Q := addOuter Q y x z
    else if h < 18 then
      let (e, j) := readNat a i 0
      let (y, j) := readNat a j 0
      i := j
      if let some g := conVecR p t s h then Q := addOuter Q y (basisV n e) g
    else if h < 36 then
      let (g2, j) := readNat a i 0
      let (y, j) := readNat a j 0
      i := j
      if let some x := conVecR p t s (h - 18) then
        if let some z := conVecR p t s g2 then Q := addOuter Q y x z
    else if h = 36 then
      let (a0, j) := readNat a i 0
      i := j
      let mut v : Array Int := #[0]
      for _ in [0:2 ^ (t + 1)] do
        let (x, j) := readNat a i 0
        v := v.push (unfold x)
        i := j
      let (y, j) := readNat a i 0
      i := j
      Q := addOuter Q y (v.set! 0 (unfold a0)) (v.set! 0 (unfold a0 - 1))
    else if h = 37 then
      let mut v : Array Int := #[0]
      for _ in [0:2 ^ (t + 1)] do
        let (x, j) := readNat a i 0
        v := v.push (unfold x)
        i := j
      let (y, j) := readNat a i 0
      i := j
      Q := addOuter Q y v v
    else if h = 39 then
      let (g, j) := readNat a i 0
      let (nw, j) := readNat a j 0
      i := j
      let mut b : Array Int := Array.replicate n 0
      for _ in [0:nw] do
        let (e, j) := readNat a i 0
        let (y, j) := readNat a j 0
        i := j
        b := b.set! e (b[e]! + y)
      let (nh, j) := readNat a i 0
      i := j
      for _ in [0:nh] do
        let (c, j) := readNat a i 0
        let (y, j) := readNat a j 0
        i := j
        if let some z := conVecR p t s c then
          for k in [0:n] do b := b.set! k (b[k]! + y * z[k]!)
      if let some x := conVecR p t s g then Q := addOuter Q 1 x b
    else throw s!"item kind {h} is not supported here"
  return (t, s, Q, i)
partial def readBlocksG (p : PrmR) (a : Array Char) (i : Nat)
    (acc : Array (Nat × Nat × Array (Array Int))) :
    Except String (Array (Nat × Nat × Array (Array Int))) := do
  if i ≥ a.size then return acc
  let (t, s, Q, j) ← readBlockG p a i
  readBlocksG p a j (acc.push (t, s, Q))
def litExprG (p : PrmR) (str : String) : TermElabM Expr := do
  let blocks ← match readBlocksG p str.toList.toArray 0 #[] with
    | .ok b => pure b
    | .error e => throwError e
  let mut sigs : List (List Nat) := []
  let mut mats : List (List (List (List Nat) × List (List Nat))) := []
  let mut orders : List (List (List (Nat × Nat))) := []
  let mut act : List (List (List Nat)) := []
  for t in [0:5] do
    let mine := blocks.filter fun b => b.1 = t
    let ss : List Nat := (mine.map fun b => b.2.1).toList
    sigs := sigs ++ [ss]
    mats := mats ++ [(mine.map fun b =>
      let Q := b.2.2
      ((Q.map fun r => (r.map fun x => x.toNat).toList).toList,
        (Q.map fun r => (r.map fun x => (-x).toNat).toList).toList)).toList]
    let ps := permsM t
    let sa := ss.toArray
    orders := orders ++ [(List.range (2 ^ (t * (t + 1) / 2))).map fun c =>
      (ps.zipIdx.filterMap fun (q, r) => (sa.idxOf? (permCM q c)).map fun j => (r, j))]
    act := act ++ [ps.map fun q => (List.range (2 ^ (t + 1))).map fun e => permEM t q e]
  return mkApp4 (mkConst ``Lit.mk) (toExpr sigs) (toExpr mats) (toExpr orders) (toExpr act)
end
syntax (name := lit713) "lit713!" num num num num num num num str : term
@[term_elab lit713]
meta def elabLit713 : TermElab := fun stx _ => do
  match stx with
  | `(lit713! $m:num $n:num $lo1:num $hi1:num $lo2:num $hi2:num $root:num $s:str) =>
    let p : PrmR := { root := root.getNat == 1, m := m.getNat, n := n.getNat,
                      lo := fun b => if b then lo1.getNat else lo2.getNat,
                      hi := fun b => if b then hi1.getNat else hi2.getNat }
    litExprG p s.getString
  | _ => throwUnsupportedSyntax
end LeapsInBounds.Proofs.BookRamsey713
