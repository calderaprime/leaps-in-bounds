import LeapsInBounds.Proofs.RamseyPointsCheck

/-!
# Certificates packed into one number

`unpack P D` reads a list of blocks from the bits of `D`. Nothing is proved about it: the checker
runs on whatever list comes out. `b64% "..."` is the number with the given base 64 digits, least
digit first.

A certificate is the number of blocks (4 bits), a width `W` (5 bits), then for each block its code (6 bits), the set of
patterns that occur in its squares (`P` bits), the number of squares (8 bits), the squares, the number of
products (12 bits) and the products. A square is a length and a width (5 bits each), then as many
values of that width: `2 x` for `x ≥ 0` and `- 2 x - 1` for `x < 0`, for the patterns in the set in
increasing order, the others being 0. A product is 0 for `mul` or 1 for `slack`, `t`, `t'`
(7 bits each), and a weight `m * 2 ^ e` as `m` (`W` bits) and `e` (6 bits).
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Lean in
/-- A number from its base 64 digits, least digit first; other characters are left out. -/
elab "b64% " s:str : term => do
  let digit (c : Char) : Option Nat :=
    if c.isUpper then some (c.toNat - 65) else if c.isLower then some (c.toNat - 71)
    else if c.isDigit then some (c.toNat + 4) else if c = '-' then some 62
    else if c = '_' then some 63 else none
  return mkRawNatLit (s.getString.foldr (fun c n => (digit c).elim n (n * 64 + ·)) 0)

open Lean in
/-- The list of the numbers `unit r b e`, computed while the file is compiled. -/
elab "units% " r:num b:num : term => do
  let r := r.getNat
  let b := b.getNat
  return toExpr ((List.range (tri (b + 2) + 1)).map (unit r b))

/-- The `w` bits of `D` at `i`. -/
def bits (D i w : ℕ) : ℕ := (D >>> i) % 2 ^ w

/-- The values in `C`, of width `w`, at the places in `S`, added to `a`. -/
def unpackRow (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, a => a
  | f + 1, p, S, C, a =>
    if S % 2 = 1 then
      force (C % 2 ^ w) fun z =>
      force (if z % 2 = 0 then a + (z / 2) <<< (24 * p) else a - (z / 2 + 1) <<< (24 * p)) fun a =>
      force (S / 2) fun S => force (C >>> w) fun C => force (p + 1) fun p => unpackRow w f p S C a
    else force (S / 2) fun S => force (p + 1) fun p => unpackRow w f p S C a

def unpackSq {α : Type} (P D S z : ℕ) (g : ℕ → List Item → α) : ℕ → ℕ → List Item → α
  | 0, i, l => g i l
  | n + 1, i, l =>
    force (bits D i 5) fun k => force (bits D (i + 5) 5) fun w =>
    force (unpackRow w P 0 S (bits D (i + 10) (k * w)) z) fun a =>
    force (i + 10 + k * w) fun i => unpackSq P D S z g n i (.sq a :: l)

def unpackMul {α : Type} (D W : ℕ) (g : ℕ → List Item → α) : ℕ → ℕ → List Item → α
  | 0, i, l => g i l
  | n + 1, i, l =>
    force (bits D i (21 + W)) fun x => force (x / 2 % 128) fun t => force (x / 256 % 128) fun t' =>
    force ((x / 2 ^ 15 % 2 ^ W) <<< (x / 2 ^ (15 + W))) fun v => force (i + 21 + W) fun i =>
      unpackMul D W g n i ((if x % 2 = 0 then .mul v t t' else .slack v t t') :: l)

def unpackBlocks (P D W z : ℕ) : ℕ → ℕ → List Block → List Block
  | 0, _, l => l
  | n + 1, i, l =>
    force (bits D i 6) fun ρ => force (bits D (i + 6) P) fun S =>
    unpackSq P D S z (fun i s => unpackMul D W (fun i s => unpackBlocks P D W z n i (⟨ρ, s⟩ :: l))
      (bits D i 12) (i + 12) s) (bits D (i + 6 + P) 8) (i + 14 + P) []

def unpack (P D : ℕ) : List Block :=
  force (off * ((2 ^ (24 * P) - 1) / (2 ^ 24 - 1))) fun z =>
  force (bits D 4 5) fun W => unpackBlocks P D W z (bits D 0 4) 9 []

end LeapsInBounds.Proofs.RamseyPoints
