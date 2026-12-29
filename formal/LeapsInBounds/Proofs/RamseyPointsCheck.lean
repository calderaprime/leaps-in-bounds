import LeapsInBounds.Proofs.RamseyPointsList
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.IntervalCases

/-!
# A checker for certificates on a base and two further points

A certificate lists, for some codes `ρ` of the base, nonnegative terms: squares of functions of the
pattern of a point, and products of slacks. `check` adds them up, as the digits of one number, and
sums them over all orders of each representative coloring of `b + 2` points. `points_good` says
that an accepted certificate proves the bound.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-! ### Digits -/

def dig (A i : ℕ) : ℕ := (A >>> (128 * i)) % 2 ^ 128

lemma dig_sum {M : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a i < 2 ^ 128) {i : ℕ} (hi : i < M) :
    dig (∑ j ∈ range M, a j * 2 ^ (128 * j)) i = a i := by
  have low : ∀ n, ∑ j ∈ range n, a j * 2 ^ (128 * j) < 2 ^ (128 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, show 128 * (n + 1) = 128 * n + 128 by ring, pow_add]
      have := ha n
      calc _ < 2 ^ (128 * n) + a n * 2 ^ (128 * n) := by omega
        _ = (a n + 1) * 2 ^ (128 * n) := by ring
        _ ≤ 2 ^ 128 * 2 ^ (128 * n) := Nat.mul_le_mul_right _ this
        _ = _ := mul_comm _ _
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + c + 1 = i + (c + 1) by ring, sum_range_add, dig, Nat.shiftRight_eq_div_pow]
  have h1 : ∑ x ∈ range (c + 1), a (i + x) * 2 ^ (128 * (i + x)) =
      2 ^ (128 * i) * (a i + 2 ^ 128 * ∑ x ∈ range c, a (i + (x + 1)) * 2 ^ (128 * x)) := by
    rw [sum_range_succ', mul_add (2 ^ (128 * i)), ← mul_assoc, mul_sum, add_comm]
    refine congrArg₂ (· + ·) (by ring_nf) (sum_congr rfl fun x _ => ?_)
    rw [show 128 * (i + (x + 1)) = 128 * i + (128 + 128 * x) by ring, pow_add, pow_add]
    ring
  rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (low i), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i)]

/-! ### Terms -/

/-- `w · β p · γ q`, where `β p · γ q ≤ B`. -/
structure Tm where
  w : ℕ
  β : ℕ → ℕ
  γ : ℕ → ℕ
  B : ℕ

def Tm.val (t : Tm) (p q : ℕ) : ℕ := t.w * (t.β p * t.γ q)

def vec (P s : ℕ) (β : ℕ → ℕ) : ℕ := below (fun p => β p <<< (128 * (s * p))) P

def Tm.enc (P : ℕ) (t : Tm) : ℕ := t.w * (vec P 1 t.β * vec P P t.γ)

def vals (l : List Tm) (p q : ℕ) : ℕ := (l.map fun t => t.val p q).sum

def encs (P : ℕ) (l : List Tm) : ℕ := l.foldr (fun t s => force s fun s => t.enc P + s) 0

def tops (l : List Tm) : ℕ := l.foldr (fun t s => force s fun s => t.w * t.B + s) 0

lemma sum_blocks (a : ℕ) (f : ℕ → ℕ) : ∀ k,
    ∑ i ∈ range (a * k), f i = ∑ q ∈ range k, ∑ p ∈ range a, f (p + a * q)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_blocks a f k, sum_range_succ]
    exact congrArg _ (sum_congr rfl fun p _ => by rw [add_comm])

lemma vec_eq (P s : ℕ) (β : ℕ → ℕ) : vec P s β = ∑ p ∈ range P, β p * 2 ^ (128 * (s * p)) := by
  rw [vec, below_eq]
  exact sum_congr rfl fun p _ => Nat.shiftLeft_eq _ _

lemma Tm.enc_eq (P : ℕ) (t : Tm) :
    t.enc P = ∑ i ∈ range (P * P), t.val (i % P) (i / P) * 2 ^ (128 * i) := by
  rw [sum_blocks, Tm.enc, vec_eq, vec_eq, sum_mul_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_range.1 hp
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp', Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hp', zero_add, Tm.val, mul_add, pow_add, one_mul]
  ring

lemma encs_eq (P : ℕ) : ∀ l : List Tm,
    encs P l = ∑ i ∈ range (P * P), vals l (i % P) (i / P) * 2 ^ (128 * i)
  | [] => by simp [encs, vals]
  | t :: l => by
    have h := encs_eq P l
    simp only [encs, List.foldr_cons, force_eq] at h ⊢
    rw [h, t.enc_eq, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [vals, List.map_cons, List.sum_cons, add_mul]

lemma vals_le_tops : ∀ l : List Tm, (∀ t ∈ l, ∀ p q, t.β p * t.γ q ≤ t.B) → ∀ p q, vals l p q ≤ tops l
  | [], _, _, _ => Nat.zero_le _
  | t :: l, h, p, q => by
    have ih := vals_le_tops l (fun t ht => h t (List.mem_cons_of_mem _ ht)) p q
    simp only [tops, List.foldr_cons, force_eq, vals, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h t List.mem_cons_self p q)) ih

/-! ### Certificates -/

/-- A square of the function `p ↦ field a p - 2 ^ 23`, or `v` times a product: the slack of `t` and
the number of points with `t'`, or the slacks of `t` and `t'`. The digits of `t` in base `r + 1` are
the colors in which a point sees the base; the digit `r` leaves a base point free. -/
inductive Item
  | sq (a : ℕ)
  | mul (v t t' : ℕ)
  | slack (v t t' : ℕ)

structure Block where
  ρ : ℕ
  items : List Item

/-- The offset of the values of a square. -/
def off : ℕ := 2 ^ 23

def field (a p : ℕ) : ℕ := (a >>> (24 * p)) % 2 ^ 24

section Defs
variable (r b : ℕ) (k : Fin r → ℕ) (n : ℕ) (U : (Fin r → ℕ) → ℕ)

/-- Does the pattern `p` fit `t`, up to base point `i`? -/
def fits (t p m : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i s => (digit (r + 1) t i == r || digit (r + 1) t i == digit r p i) && s) m

def ind (t p : ℕ) : ℕ := if fits r t p b then 1 else 0

def cntN (t c : ℕ) : ℕ := below (fun i => if digit (r + 1) t i = c then 1 else 0) b

/-- Is `j` a free base point that fits `t` itself? -/
def isExtra (ρ t j : ℕ) : Bool :=
  digit (r + 1) t j == r && (List.range b).all fun i =>
    digit (r + 1) t i == r || colOf r ρ i j == digit (r + 1) t i

def extra (ρ t : ℕ) : ℕ := below (fun j => if isExtra r b ρ t j then 1 else 0) b

def cap (ρ t : ℕ) : ℕ := U (fun c => k c - cntN r b t c) - 1 - extra r b ρ t

def okT (ρ t : ℕ) : Bool :=
  decide (U (fun c => k c - cntN r b t c) ≠ 0) && decide (∀ c : Fin r, cntN r b t c ≤ k c) &&
    (List.range b).all fun j => (List.range j).all fun i =>
      !(digit (r + 1) t i == digit (r + 1) t j) || digit (r + 1) t i == r ||
        colOf r ρ i j == digit (r + 1) t i

def Item.ok (ρ : ℕ) : Item → Bool
  | .sq _ => true
  | .mul _ t _ => okT r b k U ρ t
  | .slack _ t t' => okT r b k U ρ t && okT r b k U ρ t'

def one : ℕ → ℕ := fun _ => 1

/-- The positive terms; `m = n - b` is the number of points outside the base. -/
def Item.pos (ρ : ℕ) : Item → List Tm
  | .sq a => [⟨2 * (n - b - 1), field a, field a, 2 ^ 48⟩, ⟨1, fun p => field a p * field a p, one, 2 ^ 48⟩,
      ⟨1, one, fun p => field a p * field a p, 2 ^ 48⟩, ⟨2 * (n - b) * (off * off), one, one, 1⟩]
  | .mul v t t' => [⟨v * cap r b k U ρ t, ind r b t', one, 1⟩, ⟨v * cap r b k U ρ t, one, ind r b t', 1⟩]
  | .slack v t t' => [⟨2 * v * (cap r b k U ρ t * cap r b k U ρ t'), one, one, 1⟩,
      ⟨v * (n - b) * (n - b - 1), ind r b t, ind r b t', 1⟩,
      ⟨v * (n - b) * (n - b - 1), ind r b t', ind r b t, 1⟩,
      ⟨v * (n - b), fun p => ind r b t p * ind r b t' p, one, 1⟩,
      ⟨v * (n - b), one, fun p => ind r b t p * ind r b t' p, 1⟩]

def Item.neg (ρ : ℕ) : Item → List Tm
  | .sq a => [⟨2 * (n - b) * off, field a, one, 2 ^ 24⟩, ⟨2 * (n - b) * off, one, field a, 2 ^ 24⟩]
  | .mul v t t' => [⟨v * (n - b - 1), ind r b t, ind r b t', 1⟩,
      ⟨v * (n - b - 1), ind r b t', ind r b t, 1⟩,
      ⟨v, fun p => ind r b t p * ind r b t' p, one, 1⟩, ⟨v, one, fun p => ind r b t p * ind r b t' p, 1⟩]
  | .slack v t t' => [⟨v * (n - b) * cap r b k U ρ t, ind r b t', one, 1⟩,
      ⟨v * (n - b) * cap r b k U ρ t, one, ind r b t', 1⟩,
      ⟨v * (n - b) * cap r b k U ρ t', ind r b t, one, 1⟩,
      ⟨v * (n - b) * cap r b k U ρ t', one, ind r b t, 1⟩]

def Block.pos (B : Block) : List Tm := B.items.flatMap (Item.pos r b k n U B.ρ)

def Block.neg (B : Block) : List Tm := B.items.flatMap (Item.neg r b k n U B.ρ)

/-- The values of the terms of a block, plus `2 ^ 127`, as digits. -/
def Block.num (B : Block) : ℕ :=
  2 ^ 127 * ((2 ^ (128 * (r ^ b * r ^ b)) - 1) / (2 ^ 128 - 1)) +
    encs (r ^ b) (B.pos r b k n U) - encs (r ^ b) (B.neg r b k n U)

def Block.ok (mask : ℕ) (B : Block) : Bool :=
  inMask mask B.ρ && B.items.all (Item.ok r b k U B.ρ) &&
    decide (tops (B.pos r b k n U) < 2 ^ 127) && decide (tops (B.neg r b k n U) < 2 ^ 127)

/-- The number of the block with code `ρ`; without one, the number of an empty block. -/
def pick (ρ : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 2 ^ 127 * ((2 ^ (128 * (r ^ b * r ^ b)) - 1) / (2 ^ 128 - 1))
  | a :: l => if ρ = a.1 then a.2 else pick ρ l

/-- The index of the colors of `w :: u :: z` in the tables: base, `w`, `u`. -/
def idx (x : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | w :: u :: z => patt r x z u + r ^ b * patt r x z w + r ^ b * r ^ b * root r x z
  | _ => 0

/-- `2 ^ 127` plus the value of the certificate at an index. -/
def look (tab : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  dig (pick r b (i / (r ^ b * r ^ b)) tab) (i % (r ^ b * r ^ b))

def lookFast (mask : ℕ) (tab : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  if inMask mask (i / (r ^ b * r ^ b)) then look r b tab i else 2 ^ 127

/-- Adds the positive and the negative terms of an item to `x` and `y`; `O`, `O'` are the vectors of
the constant 1. Every vector is computed once. -/
def Item.add {α : Type} (P O O' ρ x y : ℕ) (g : ℕ → ℕ → α) : Item → α
  | .sq a =>
    force (vec P 1 (field a)) fun A => force (vec P P (field a)) fun A' =>
    force (vec P 1 fun p => field a p * field a p) fun S =>
    force (vec P P fun p => field a p * field a p) fun S' =>
    force (x + (2 * (n - b - 1) * (A * A') + (S * O' + (O * S' +
      2 * (n - b) * (off * off) * (O * O'))))) fun x' =>
    force (y + 2 * (n - b) * off * (A * O' + O * A')) fun y' => g x' y'
  | .mul v t t' =>
    force (vec P 1 (ind r b t)) fun F => force (vec P P (ind r b t)) fun F' =>
    force (vec P 1 (ind r b t')) fun G => force (vec P P (ind r b t')) fun G' =>
    force (vec P 1 fun p => ind r b t p * ind r b t' p) fun H =>
    force (vec P P fun p => ind r b t p * ind r b t' p) fun H' =>
    force (x + v * cap r b k U ρ t * (G * O' + O * G')) fun x' =>
    force (y + (v * (n - b - 1) * (F * G' + G * F') + v * (H * O' + O * H'))) fun y' => g x' y'
  | .slack v t t' =>
    force (vec P 1 (ind r b t)) fun F => force (vec P P (ind r b t)) fun F' =>
    force (vec P 1 (ind r b t')) fun G => force (vec P P (ind r b t')) fun G' =>
    force (vec P 1 fun p => ind r b t p * ind r b t' p) fun H =>
    force (vec P P fun p => ind r b t p * ind r b t' p) fun H' =>
    force (cap r b k U ρ t) fun c => force (cap r b k U ρ t') fun c' =>
    force (x + (2 * v * (c * c') * (O * O') + (v * (n - b) * (n - b - 1) * (F * G' + G * F') +
      v * (n - b) * (H * O' + O * H')))) fun x' =>
    force (y + (v * (n - b) * c * (G * O' + O * G') + v * (n - b) * c' * (F * O' + O * F')))
      fun y' => g x' y'

def addAll {α : Type} (P O O' ρ : ℕ) (g : ℕ → ℕ → α) : ℕ → ℕ → List Item → α
  | x, y, [] => g x y
  | x, y, it :: l => it.add r b k n U P O O' ρ x y fun x' y' => addAll P O O' ρ g x' y' l

/-- `f` applied to the tables, computed first. -/
def withTab (f : List (ℕ × ℕ) → Bool) : List Block → Bool
  | [] => f []
  | B :: l =>
    force (vec (r ^ b) 1 one) fun O => force (vec (r ^ b) (r ^ b) one) fun O' =>
    addAll r b k n U (r ^ b) O O' B.ρ (fun x y =>
      force (2 ^ 127 * ((2 ^ (128 * (r ^ b * r ^ b)) - 1) / (2 ^ 128 - 1)) + x - y) fun N =>
        withTab (fun t => f ((B.ρ, N) :: t)) l) 0 0 B.items

end Defs

/-- The lists of `n` distinct numbers below `N`. -/
def lists (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (lists N n).flatMap fun l => ((List.range N).filter fun u => !l.contains u).map (· :: l)

def pack : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 2 ^ 16 * pack l

/-- The number of the pair `i, j` among the digits of a code. -/
def eno (i j : ℕ) : ℕ := if i < j then tri j + i else tri i + j

/-- The indices of all orders, for a coloring with one pair `e` of color 1. -/
def unit (r b e : ℕ) : ℕ :=
  pack ((lists (b + 2) (b + 2)).map (idx r b fun i j => if eno i j = e then 1 else 0))

/-- `d · c₀ + d' · c₁ + ...` for the digits of `m`. -/
def comb (r m : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: l, e => digit r m e * c + comb r m l (e + 1)

/-- A clique of color `c` on `j` further points below `top`. -/
def mono (x : ℕ → ℕ → ℕ) (c : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | j + 1, top, l => (List.range top).any fun u => l.all (fun z => x u z == c) && mono x c j u (u :: l)

def forbidden (r N : ℕ) (k : Fin r → ℕ) (m : ℕ) : Bool :=
  (List.finRange r).any fun c => mono (colOf r m) c (k c) N []

/-- The sum over all orders of the coloring with code `m`; `V` packs the indices. -/
def total (r b J mask : ℕ) (tab : List (ℕ × ℕ)) (V : ℕ) : ℕ :=
  below (fun j => force ((V >>> (16 * j)) % 2 ^ 16) (lookFast r b mask tab)) J

/-- `J` is the number of orders, `cs` holds the numbers `unit r b e`. -/
def check (r b J : ℕ) (cs reps : List ℕ) (k : Fin r → ℕ) (n : ℕ) (U : (Fin r → ℕ) → ℕ) (mask : ℕ)
    (l : List Block) : Bool :=
  decide (b + 2 ≤ n) && l.all (Block.ok r b k n U mask) &&
    withTab r b k n U (fun tab => reps.all fun m =>
      (force (comb r m cs 0) fun V => Nat.blt (total r b J mask tab V) (2 ^ 127 * J)) ||
        forbidden r (b + 2) k m) l

end LeapsInBounds.Proofs.RamseyPoints
