module

public import LeapsInBounds.Proofs.RegQDefs
public import LeapsInBounds.Proofs.CubicRegDNodes

/-!
# The region of a short cycle in a regular graph: the check of the tables (definitions only)
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegQ

open CubicRegD (allB)

namespace RegT

variable (T : RegT)

/-- Neighbours are different nodes; adjacency is symmetric. -/
def ckNb : Bool := and (Nat.ble T.K T.N) <| and (Nat.ble 2 T.r) <| allB T.K fun x => allB T.r fun i =>
  and (Nat.blt (T.nb x i) T.N) <|
  and (or (and (Nat.ble T.K (T.nb x i)) (Nat.beq (T.nb (T.nb x i) 0) x)) (T.nbB (T.nb x i) x)) <|
  allB i fun j => not (Nat.beq (T.nb x i) (T.nb x j))

/-- The nodes of the cycle; their first two neighbours are their neighbours on it. -/
def ckCyc : Bool := and (allB T.g fun j => and (Nat.blt (T.sr j) T.K) <| and (Nat.beq (T.cy (T.sr j)) (Nat.succ j)) <|
    or (and (Nat.beq (T.nb (T.sr j) 0) (T.sr (Nat.mod (Nat.add j (Nat.pred T.g)) T.g)))
        (Nat.beq (T.nb (T.sr j) 1) (T.sr (Nat.mod (Nat.succ j) T.g))))
      (and (Nat.beq (T.nb (T.sr j) 1) (T.sr (Nat.mod (Nat.add j (Nat.pred T.g)) T.g)))
        (Nat.beq (T.nb (T.sr j) 0) (T.sr (Nat.mod (Nat.succ j) T.g))))) <|
  allB T.N fun x => or (Nat.beq (T.cy x) 0) (and (Nat.ble (T.cy x) T.g) (Nat.beq (T.sr (Nat.pred (T.cy x))) x))

/-- The other neighbours are children. -/
def ckKid : Bool := allB T.K fun x => allB T.r fun i => or (Nat.blt i (cond (Nat.beq (T.cy x) 0) 1 2))
  (and (Nat.beq (T.cy (T.nb x i)) 0) (Nat.beq (T.nb (T.nb x i) 0) x))

/-- Every node but the first is a neighbour of its parent; the parent of a node outside the cycle comes before it. -/
def ckPar : Bool := allB T.N fun w => and (or (Nat.beq w 0) (T.nbB (T.nb w 0) w))
  (or (not (Nat.beq (T.cy w) 0)) (Nat.blt (T.nb w 0) w))

/-- `u` is the first step from `w` towards `z`. -/
def hopB (w z u : Nat) : Bool := and (T.nbB u w) <| and (Nat.beq (Nat.succ (T.rd u z)) (T.rd w z)) <|
  or (not (Nat.beq (T.rd u z) 0)) (Nat.beq u z)

/-- The table of region distances is realised by paths. -/
def ckRd : Bool := allB T.K fun z => and (Nat.beq (T.rd z z) 0) <| allB T.N fun w =>
  or (Nat.beq w z) (anyB T.r fun i => T.hopB w z (T.nb w i))

/-- The inner nodes contain everything within distance `d` of node `0`. -/
def ckOnto : Bool := and (Nat.blt 0 T.K) <| allB T.K fun x => or (Nat.ble T.d (T.rd x 0)) <|
  allB T.r fun i => and (Nat.blt (T.nb x i) T.K) (Nat.ble (T.rd (T.nb x i) 0) (Nat.succ (T.rd x 0)))

/-- An inner node outside the mask `M` has no earlier node at region distance `g` or more. -/
def ckCand : Bool := allB T.K fun x => or (cdB T x) <| allB x fun z => Nat.blt (T.rd x z) T.g

/-- All checks of the tables. -/
def ok : Bool := and T.ckNb <| and T.ckCyc <| and T.ckKid <| and T.ckPar <| and T.ckRd <| and T.ckOnto T.ckCand

end RegT

end LeapsInBounds.Proofs.RegQ
