module

public import LeapsInBounds.Proofs.CubicRegDDefs

/-!
# The region of a short cycle in a regular graph: the propositional model (definitions only)

The model of `CubicRegDDefs` for graphs of any degree `r`. Setting: a connected `r`-regular graph on `n` vertices of diameter at
most `d` with a cycle `c` of length `g` and none shorter. The region is what one reaches from `c 0` by walks of length at most
`d + 1` that do not turn back, the walks along the cycle merged: a fixed pattern, mapped to the graph by `Φ`. Its nodes
`0, …, N - 1` are sorted by depth; `0, …, K - 1` are the inner nodes (depth `≤ d`), which have `r` neighbours: a node of the
cycle has its two neighbours on the cycle first, every other node its parent. `RegT` holds the tables, packed into naturals.

`Var`: the variables. `Inputs T n ks V`: the valuation `V` satisfies all clause families:
* distances: `doml`, `domh` (bounds from the region and the diameter), `mon`, `adj`, `nbr` (a vertex at distance `f + 1` has a
  neighbour at distance `f`), `uniq`, `flat` (no short cycles), `comm` (for `2 f < g`, as many neighbours of `a` are within
  `f` of `b` as neighbours of `b` within `f` of `a`);
* repeated nodes: `red x`: an earlier node has the same image as `x`; `pt w z`: `z` is the first node with the image of `w`:
  `nored`, `ptc`, `ptlf`, `rdc`, `rdl`, `rep`, `one`, `cpu`, `cpd`, `sees`, `sib`;
* counting: `lfb`, `lfr`, `wid`, `sum` build the counters `cnt`; `totb`: a ball of radius `t` has at most as many vertices
  as in a tree; `totr`: at most `K - n` inner nodes are repeated;
* the excess of the distance layers around a vertex `s`: `xlf`, `xwid`, `xsum` build the counters `xc`, `totx`: the sum over `f`
  of `(1 + q + … + q ^ (d - f - 1)) · ∑ (number of neighbours of x within f of s - 1)`, `q = r - 1`, over the `x` at distance
  at least `f`, is the Moore bound minus `n`;
* `eq0`, `lexa`, `lexb`: the children of a node are ordered by their distances to the nodes `ks`.
Side conditions are `Bool`s that the kernel computes from the tables. That every graph gives such a valuation is proved in
`RegQVal`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

open SatKernel
open CubicRegD (fld4 fld8 fld16 lo0 cntB)

/-- Tables of a region, packed into naturals. -/
structure RegT where
  /-- length of the cycle -/
  g : Nat
  /-- the diameter -/
  d : Nat
  /-- the degree -/
  r : Nat
  /-- number of nodes -/
  N : Nat
  /-- number of inner nodes -/
  K : Nat
  /-- neighbours, 16 bits each, `r` per node -/
  A : Nat
  /-- position + 1 on the cycle, `0` for other nodes, 8 bits each -/
  S : Nat
  /-- the nodes of the cycle, 16 bits each -/
  Q : Nat
  /-- nodes that can be redundant, as a bit mask -/
  M : Nat
  /-- nodes whose children are ordered, as a bit mask -/
  W : Nat
  /-- region distances, 4 bits each, `K` per node -/
  D : Nat

/-- Bit `i` of `m`. -/
def bitB (m i : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1

/-- `f i` for some `i < n`. -/
def anyB (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i r => or (f i) r) n

namespace RegT

variable (T : RegT)

/-- Neighbour `i` of the node `x`; an outer node has only number `0`, its parent. -/
def nb (x i : Nat) : Nat := fld16 T.A (Nat.add (Nat.mul T.r x) i)
/-- Region distance of the node `w` from the inner node `z`. -/
def rd (w z : Nat) : Nat :=
  fld4 (Nat.mod (Nat.shiftRight T.D (Nat.mul (Nat.mul 4 T.K) w)) (Nat.pow 2 (Nat.mul 4 T.K))) z
/-- Position (plus one) of `x` on the cycle, `0` for other nodes. -/
def cy (x : Nat) : Nat := fld8 T.S x
/-- The node `c j`. -/
def sr (j : Nat) : Nat := fld16 T.Q j

/-- `b` is a neighbour of the inner node `a`. -/
def nbB (a b : Nat) : Bool := and (Nat.blt a T.K) (anyB T.r fun i => Nat.beq (T.nb a i) b)

/-- Region adjacency. -/
def adB (a b : Nat) : Bool := or (T.nbB a b) (T.nbB b a)

end RegT

/-- The variables. -/
inductive Var where
  /-- `dist (Φ a) (Φ b) ≤ f`, `a ≤ b` -/
  | le (a b f : Nat)
  /-- an earlier inner node has the same image as `x` -/
  | red (x : Nat)
  /-- `z ≠ w` is the first node with the image of `w` (and the parent of `w`, if `w` is an outer node,
  is not redundant) -/
  | pt (w z : Nat)
  /-- at least `j` of the nodes `lo ≤ x < hi` are not redundant and within `t` of `s`, not counting the
  nodes that are so by the region distance (`t = 0`: at least `j` of them are redundant) -/
  | cnt (s t lo hi j : Nat)
  /-- the children number `a` and `a + 1` of `x` have the same distances to the first `i` keys -/
  | eq (x a i : Nat)
  /-- at least `j` of the items `lo ≤ i < hi` of `(s, f)` hold; item `(r - 1) x + b`: `x` is not redundant, at distance at
  least `f` from `s`, and has at least `b + 2` neighbours within `f` of `s` -/
  | xc (s f lo hi j : Nat)

/-- `dist (Φ a) (Φ b) ≤ f`. -/
def leV (a b f : Nat) : Var := cond (Nat.ble a b) (.le a b f) (.le b a f)

/-- The literals `f i` with `p i`, `i < n`, in increasing order, before `a`. -/
def lits (p : Nat → Bool) (f : Nat → Bool × Var) (n : Nat) : List (Bool × Var) → List (Bool × Var) :=
  Nat.rec (motive := fun _ => List (Bool × Var) → List (Bool × Var)) (fun a => a)
    (fun i r a => r (cond (p i) (f i :: a) a)) n

/-- `z` is a possible target of `w`. -/
def tgB (T : RegT) (w z : Nat) : Bool :=
  and (Nat.blt z w) (and (Nat.blt z T.K) (Nat.ble T.g (T.rd w z)))

/-- `x` can be redundant. -/
def cdB (T : RegT) (x : Nat) : Bool := bitB T.M x

/-- `x` cannot be redundant and has region distance at most `t` from `s`: always counted. -/
def fixB (T : RegT) (s t x : Nat) : Bool := and (not (cdB T x)) (Nat.ble (T.rd x s) t)

/-- `1 + q + … + q ^ (t - 1)`. -/
def geo (q t : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun j s => Nat.add s (Nat.pow q j)) t

/-- The largest number of vertices within distance `t` of a vertex. -/
def moore (r t : Nat) : Nat := Nat.succ (Nat.mul r (geo (Nat.pred r) t))

/-- `w₁`, `w₂` are the children number `a`, `a + 1` of `x`, which are ordered. -/
def kidB (T : RegT) (x a w₁ w₂ : Nat) : Bool := and (Nat.blt x T.K) <| and (bitB T.W x) <|
  and (Nat.ble (cond (Nat.beq (T.cy x) 0) 1 2) a) <| and (Nat.blt (Nat.succ a) T.r) <|
  and (Nat.beq (T.nb x a) w₁) (Nat.beq (T.nb x (Nat.succ a)) w₂)

/-- `c` is entry `i` of the list. -/
noncomputable def keyB (l : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun k _ r i c => Nat.rec (motive := fun _ => Bool) (Nat.beq k c) (fun i _ => r i c) i) l

/-- The sum of `geo q (d - f) · p f` over `1 ≤ f < k`; `p f` is entry `f` of `P`, 8 bits each. -/
def wsum (q d P k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun f s => cond (Nat.beq f 0) s (Nat.add s (Nat.mul (geo q (Nat.sub d f)) (fld8 P f)))) k

/-- **The clause families.** `V v →` is the literal "not `v`", `¬ V v →` the literal `v`. -/
structure Inputs (T : RegT) (n : Nat) (ks : List Nat) (V : Var → Prop) : Prop where
  doml : ∀ a b f, and (Nat.blt a T.K) (and (Nat.blt b T.N) (Nat.blt f (lo0 T.g (T.rd b a)))) = true →
    V (leV a b f) → False
  domh : ∀ a b f, and (Nat.blt a T.K) (and (Nat.blt b T.N) (or (Nat.ble T.d f) (Nat.ble (T.rd b a) f))) = true →
    ¬ V (leV a b f) → False
  mon : ∀ a b f, V (leV a b f) → ¬ V (leV a b (Nat.succ f)) → False
  adj : ∀ a b e f, T.adB a b = true → V (leV a e f) → ¬ V (leV b e (Nat.succ f)) → False
  nbr : ∀ a e f, Nat.blt a T.K = true → Refutes V ((false, leV a e (Nat.succ f)) :: (true, leV a e 0) ::
    lits (fun _ => true) (fun i => (true, leV (T.nb a i) e f)) T.r [])
  uniq : ∀ a b₁ b₂ e f, and (T.nbB a b₁) (and (T.nbB a b₂) (and (not (Nat.beq b₁ b₂))
      (Nat.blt (Nat.mul 2 (Nat.succ f)) T.g))) = true →
    V (leV b₁ e f) → V (leV b₂ e f) → ¬ V (leV a e f) → False
  flat : ∀ a b e f, and (T.adB a b) (Nat.blt (Nat.succ (Nat.mul 2 (Nat.succ f))) T.g) = true →
    V (leV a e (Nat.succ f)) → V (leV b e (Nat.succ f)) → ¬ V (leV a e f) → ¬ V (leV b e f) → False
  comm : ∀ a b f m₁ m₂, and (Nat.blt a T.K) (and (Nat.blt b T.K) (and (Nat.blt (Nat.mul 2 f) T.g)
      (Nat.blt T.r (Nat.add (cntB T.r (bitB m₁)) (cntB T.r (bitB m₂)))))) = true →
    Refutes V (lits (bitB m₁) (fun i => (false, leV (T.nb a i) b f)) T.r
      (lits (bitB m₂) (fun i => (true, leV a (T.nb b i) f)) T.r []))
  nored : ∀ x, and (Nat.blt x T.K) (not (cdB T x)) = true → V (.red x) → False
  lfb : ∀ x s t lo hi, and (Nat.blt 0 t) (and (not (fixB T s t x)) (and (Nat.ble lo x) (Nat.blt x hi))) = true →
    ¬ V (.red x) → V (leV x s t) → ¬ V (.cnt s t lo hi 1) → False
  lfr : ∀ x lo hi, and (Nat.ble lo x) (Nat.blt x hi) = true →
    V (.red x) → ¬ V (.cnt 0 0 lo hi 1) → False
  wid : ∀ s t lo hi lo' hi' j, and (Nat.ble lo' lo) (Nat.ble hi hi') = true →
    V (.cnt s t lo hi j) → ¬ V (.cnt s t lo' hi' j) → False
  sum : ∀ s t lo mid hi i j k, and (Nat.ble lo mid) (and (Nat.ble mid hi) (Nat.ble k (Nat.add i j))) = true →
    V (.cnt s t lo mid i) → V (.cnt s t mid hi j) → ¬ V (.cnt s t lo hi k) → False
  totb : ∀ s t m, and (Nat.blt 0 t) (and (Nat.blt s T.K) (Nat.blt (moore T.r t)
      (Nat.add m (cntB T.K (fixB T s t))))) = true →
    V (.cnt s t 0 T.K m) → False
  totr : ∀ m, Nat.blt T.K (Nat.add m n) = true → V (.cnt 0 0 0 T.K m) → False
  ptc : ∀ w, Nat.blt w T.K = true → Refutes V ((false, .red w) :: lits (tgB T w) (fun z => (true, .pt w z)) T.K [])
  ptlf : ∀ w, and (Nat.ble T.K w) (Nat.blt w T.N) = true →
    Refutes V ((true, .red (T.nb w 0)) :: lits (tgB T w) (fun z => (true, .pt w z)) T.K [])
  rdc : ∀ w z, Nat.blt w T.K = true → V (.pt w z) → ¬ V (.red w) → False
  rdl : ∀ w z p, and (Nat.ble T.K w) (Nat.beq (T.nb w 0) p) = true → V (.pt w z) → V (.red p) → False
  rep : ∀ w z, V (.pt w z) → V (.red z) → False
  cpu : ∀ w z s f, V (.pt w z) → V (leV w s f) → ¬ V (leV z s f) → False
  cpd : ∀ w z s f, V (.pt w z) → V (leV z s f) → ¬ V (leV w s f) → False
  sees : ∀ w z, and (Nat.blt 0 w) (Nat.blt w T.N) = true → Refutes V ((false, .pt w z) :: (true, .red (T.nb w 0)) ::
    lits (fun i => tgB T (T.nb z i) (T.nb w 0)) (fun i => (true, .pt (T.nb z i) (T.nb w 0))) T.r [])
  one : ∀ w z₁ z₂, not (Nat.beq z₁ z₂) = true → V (.pt w z₁) → V (.pt w z₂) → False
  sib : ∀ x w₁ w₂ z, and (not (Nat.beq w₁ w₂)) (and (T.nbB x w₁) (T.nbB x w₂)) = true →
    V (.pt w₁ z) → V (.pt w₂ z) → False
  eq0 : ∀ x a, ¬ V (.eq x a 0) → False
  lexa : ∀ x a w₁ w₂ c i f, and (kidB T x a w₁ w₂) (keyB ks i c) = true →
    V (.eq x a i) → V (leV w₂ c f) → ¬ V (leV w₁ c f) → False
  lexb : ∀ x a w₁ w₂ c i f, and (kidB T x a w₁ w₂) (keyB ks i c) = true →
    V (.eq x a i) → V (leV w₂ c (Nat.succ f)) → ¬ V (leV w₁ c f) → ¬ V (.eq x a (Nat.succ i)) → False
  xlf : ∀ x s f m b lo hi, and (Nat.blt x T.K) (and (Nat.blt (Nat.succ b) (cntB T.r (bitB m))) (and (Nat.blt (Nat.succ b) T.r)
      (and (Nat.ble lo (Nat.add (Nat.mul (Nat.pred T.r) x) b)) (Nat.blt (Nat.add (Nat.mul (Nat.pred T.r) x) b) hi)))) = true →
    Refutes V ((true, .red x) :: (true, leV x s f) :: (true, .xc s (Nat.succ f) lo hi 1) ::
      lits (bitB m) (fun i => (false, leV (T.nb x i) s (Nat.succ f))) T.r [])
  xwid : ∀ s f lo hi lo' hi' j, and (Nat.ble lo' lo) (Nat.ble hi hi') = true →
    V (.xc s f lo hi j) → ¬ V (.xc s f lo' hi' j) → False
  xsum : ∀ s f lo mid hi i j k, and (Nat.ble lo mid) (and (Nat.ble mid hi) (Nat.ble k (Nat.add i j))) = true →
    V (.xc s f lo mid i) → V (.xc s f mid hi j) → ¬ V (.xc s f lo hi k) → False
  totx : ∀ s P, Nat.blt (moore T.r T.d) (Nat.add n (wsum (Nat.pred T.r) T.d P T.d)) = true →
    Refutes V (lits (fun f => and (Nat.blt 0 f) (Nat.blt 0 (fld8 P f)))
      (fun f => (false, .xc s f 0 (Nat.mul (Nat.pred T.r) T.K) (fld8 P f))) T.d [])

/-- Entry `i` of a list of variables. -/
noncomputable def nthV (l : List Var) : Nat → Var :=
  List.rec (motive := fun _ => Nat → Var) (fun _ => .red 0)
    (fun v _ r i => Nat.rec (motive := fun _ => Var) v (fun k _ => r k) i) l

/-- The clause families together with the assumptions of a case: the variables of `pos` are true, those of `neg` false; if `m > 0`,
no vertex `x` at distance more than `e` (exactly `e`, if `z`) from a vertex `s` has `m` neighbours within `e` of `s`. -/
structure CInp (T : RegT) (n : Nat) (ks : List Nat) (pos neg : List Var) (m e : Nat) (z : Bool) (V : Var → Prop) : Prop where
  base : Inputs T n ks V
  pos : ∀ i, Nat.blt i pos.length = true → ¬ V (nthV pos i) → False
  neg : ∀ i, Nat.blt i neg.length = true → V (nthV neg i) → False
  far : ∀ x s b, and (Nat.blt x T.K) (and (Nat.blt 0 m) (Nat.beq (cntB T.r (bitB b)) m)) = true →
    Refutes V (cond z ((false, leV x s e) :: (true, leV x s (Nat.pred e)) :: lits (bitB b) (fun i => (false, leV (T.nb x i) s e)) T.r [])
      ((true, leV x s e) :: lits (bitB b) (fun i => (false, leV (T.nb x i) s e)) T.r []))

end LeapsInBounds.Proofs.RegQ
