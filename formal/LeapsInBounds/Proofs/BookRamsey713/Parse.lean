module
public import LeapsInBounds.Proofs.BookRamseyClasses.Parse
public meta import LeapsInBounds.Proofs.BookRamseyClasses.Parse
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open Lean LeapsInBounds.Proofs.BookRamseyClasses
meta def conStx4 (g : Nat) : MacroM Term := do
  if g < 16 then
    let u := quote (g % 4)
    match g / 4 with
    | 0 => `(Con.deg $u)
    | 1 => `(Con.mindeg $u)
    | 2 => `(Con.rootred $u)
    | _ => `(Con.rootblue $u)
  else
    let pr := [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)].getD ((g - 16) % 6) (0, 0)
    let a := quote pr.1
    let b := quote pr.2
    if g < 22 then `(Con.red $a $b) else `(Con.blue $a $b)
meta def itemStx4 (a : Array Char) (t i : Nat) : MacroM (Term × Nat) := do
  let (h, j) := readNat a i 0
  if h = 40 then
    let (c, j) := readNat a j 0
    let (e, j) := readNat a j 0
    let (y, j) := readNat a j 0
    return (← `(Item.lin $(quote y) $(quote e) $(← conStx4 c)), j)
  else if h = 41 then
    let (c, j) := readNat a j 0
    let (d, j) := readNat a j 0
    let (y, j) := readNat a j 0
    return (← `(Item.prod $(quote y) $(← conStx4 c) $(← conStx4 d)), j)
  else itemStx a t i
meta partial def blocksStx4 (a : Array Char) (i : Nat) (acc : Array Term) :
    MacroM (Array Term) := do
  if i ≥ a.size then return acc
  let (t, i) := readNat a i 0
  let (s, i) := readNat a i 0
  let (count, i) := readNat a i 0
  let mut items : Array Term := #[]
  let mut i := i
  for _ in [0:count] do
    let (x, j) ← itemStx4 a t i
    items := items.push x
    i := j
  blocksStx4 a i (acc.push (← `(($(quote (64 * s + t)), [$items,*]))))
macro "items4!" s:str : term => do
  let blocks ← blocksStx4 s.getString.toList.toArray 0 #[]
  `(itemsOf [$blocks,*])
end LeapsInBounds.Proofs.BookRamsey713
