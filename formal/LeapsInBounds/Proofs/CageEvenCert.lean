module

public import LeapsInBounds.Proofs.RegularWindowBase
public import LeapsInBounds.Proofs.RegularWindowPoly
import Mathlib.Tactic

/-!
# Window certificates for regular graphs of even girth: the computation

With `F i` the walk polynomials of degree `d` and `H = F (k-1) + F (k-3) + …`, the polynomials
`F (2i)` and `H²` are polynomials in `y = x²`; here they are coefficient lists in `y`
(`fl d (2i)`, `hsq d k`). A certificate for the excess `e₀` (`ECert`) is an integer `D > 0`, weights
`w_o` of the windows (intervals of `y`), and coefficients `a_i`, `b_i` of
`C = ∑ a_i F (2i) + ∑ b_i F (2i+2) (H² - e₀)`.

* `winOK`: every `y ≥ 0` with `H² ≤ e₀²` lies in a window, and only the first window may hold `0`.
* `posOK`: `C ≥ D w_o` on window `o`.
* `ubd d k e₀ e c`: the bound that `c` gives for `D ∑ w_o N_o` for the excess `e ≤ e₀`
  (`CageEvenRange`).
* `pairNo`, `cutsNo`: for the excesses of a list, the bounds leave no numbers `N_o`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CageEven

open Finset Polynomial LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularDefectOne

/-! ### The polynomials in `y = x²` -/

/-- `(fl i, fl (i+1))`, where `F i (x) = x ^ (i % 2) * fl i (x²)`. -/
def flp (d : ℕ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [1])
  | i + 1 =>
    match flp d i with
    | (a, b) => (b, padd (if i % 2 = 0 then 0 :: b else b)
        (pscale (-((if i = 0 then d else d - 1 : ℕ) : ℤ)) a))

def fl (d i : ℕ) : List ℤ := (flp d i).1

/-- `H (x) = x ^ ((k + 1) % 2) * hl k (x²)` for `H = F (k-1) + F (k-3) + …`. -/
def hl (d : ℕ) : ℕ → List ℤ
  | 0 => []
  | 1 => [1]
  | k + 2 => padd (fl d (k + 1)) (hl d k)

/-- `H²`. -/
def hsq (d k : ℕ) : List ℤ :=
  if k % 2 = 1 then pmul (hl d k) (hl d k) else 0 :: pmul (hl d k) (hl d k)

/-- `∑ c_j F (2 (i + j))`. -/
def lin (d : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: cs => padd (pscale c (fl d (2 * i))) (lin d (i + 1) cs)

/-! ### Certificates -/

/-- `D`, the weights of the windows, `a_0, a_1, …` and `b_1, b_2, …`. -/
structure ECert where
  D : ℤ
  w : List ℤ
  a : List ℤ
  b : List ℤ

/-- `C = ∑ a_i F (2i) + ∑ b_i F (2i) (H² - e₀)`. -/
def cpol (d k e₀ : ℕ) (c : ECert) : List ℤ :=
  padd (lin d 0 c.a) (pmul (lin d 1 c.b) (padd (hsq d k) [-(e₀ : ℤ)]))

/-- `max 0 b_1 b_2 …`. -/
def bud : List ℤ → ℤ
  | [] => 0
  | b :: bs => max b (bud bs)

/-- Half the order: `1 + (d-1) + … + (d-1)^(k-1) + e`. -/
def half (d k e : ℕ) : ℕ := ∑ i ∈ range k, (d - 1) ^ i + e

/-- The bound of `c`, made for the excess `e₀`, for the excess `e`. -/
def ubd (d k e₀ e : ℕ) (c : ECert) : ℤ :=
  (c.a.headD 0 + bud c.b * ((e : ℤ) ^ 2 - e)) * half d k e - zeval (lin d 0 c.a) (d ^ 2) -
    ((e : ℤ) ^ 2 - e₀) * zeval (lin d 1 c.b) (d ^ 2)

/-! ### Positivity -/

/-- `F > 0` on `[A / W, B / W]`. -/
def posOn (W A B : ℤ) (F : List ℤ) : Bool := checkOn W A B (padd (pscale (W ^ 2) F) [-1])

/-- The windows hold every `y ≥ lo / W` with `F y ≤ 0`; beyond the last window all coefficients of
`F (lo / W + t)` are non-negative, and the first is positive. -/
def cov (W : ℤ) (F : List ℤ) : ℤ → List (ℤ × ℤ) → Bool
  | lo, [] => decide (0 < (hsub lo 1 W F).headD 0) &&
      (hsub lo 1 W F).all fun c => decide (0 ≤ c)
  | lo, (a, b) :: ws => (decide (a ≤ lo) || posOn W lo a F) && cov W F b ws

/-- The windows `[A / DW, B / DW]` hold every `y ≥ 0` with `H² ≤ e₀²`, and only the first may
hold `0`. -/
def winOK (d k e₀ : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) : Bool :=
  decide (0 < DW) && (win.tail.all fun p => decide (0 < p.1)) &&
    cov DW (padd (hsq d k) [-(e₀ : ℤ) ^ 2]) 0 win

/-- `C ≥ D w_o` on window `o`. -/
def posW (W : ℤ) (C : List ℤ) (D : ℤ) : List (ℤ × ℤ) → List ℤ → Bool
  | [], _ => true
  | (a, b) :: ws, w => decide (a < b) && checkOn W a b (padd C [-(D * w.headD 0)]) &&
      posW W C D ws w.tail

/-- The part of the check of a certificate that does not depend on the excess. -/
def posOK (d k e₀ : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c : ECert) : Bool :=
  decide (0 < c.D) && decide (c.a.length ≤ k) && decide (2 * c.b.length < k) &&
    posW DW (cpol d k e₀ c) c.D win c.w

/-! ### No solution -/

/-- Two certificates with opposite weights, and no integer between their bounds, for every excess
of the list `es`. -/
def pairNo (d k e₀ : ℕ) (es : List ℕ) (c₁ c₂ : ECert) : Bool :=
  decide (c₂.w = c₁.w.map Neg.neg) && es.all fun e => decide (e ≤ e₀) &&
    decide (ubd d k e₀ e c₁ / c₁.D + ubd d k e₀ e c₂ / c₂.D < 0)

/-- `f x`, but the kernel evaluates `x` first. -/
def force (f : ℤ → Bool) : ℤ → Bool
  | .ofNat 0 => f 0
  | .ofNat (n + 1) => f (.ofNat (n + 1))
  | .negSucc 0 => f (-1)
  | .negSucc (n + 1) => f (.negSucc (n + 1))

/-- `f` of the reversed list of the `g c`, where `(g c).2` is evaluated first. -/
def fmap {α : Type*} (g : α → List ℤ × ℤ) (f : List (List ℤ × ℤ) → Bool) :
    List α → List (List ℤ × ℤ) → Bool
  | [], acc => f acc
  | c :: cs, acc => force (fun L => fmap g f cs (((g c).1, L) :: acc)) (g c).2

/-- `f lo hi` for the range `[lo, hi]` of the integers `t` of `[lo, hi]` with `a t ≤ b` for all
`(a, b)` of the list. -/
def bnd (f : ℤ → ℤ → Bool) : List (ℤ × ℤ) → ℤ → ℤ → Bool
  | [], lo, hi => f lo hi
  | (a, b) :: cs, lo, hi =>
    if 0 < a then force (fun q => if q < hi then bnd f cs lo q else bnd f cs lo hi) (b / a)
    else if a < 0 then
      force (fun q => if lo < q then bnd f cs q hi else bnd f cs lo hi) (-(b / -a))
    else decide (b < 0) || bnd f cs lo hi

/-- `f lo && f (lo + 1) && … && f (lo + n - 1)`. -/
def allFrom (f : ℤ → Bool) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, lo => f lo && force (allFrom f n) (lo + 1)

/-- No `N_0, …, N_(r+1) ≥ 0` with sum `s` satisfy `∑ w_o N_o ≤ L` for all `(w, L)` of the list. The
first `r` numbers run through the range that the cuts with a single weight give. -/
def nosol : ℕ → List (List ℤ × ℤ) → ℤ → Bool
  | 0, cs, s => bnd (fun lo hi => decide (hi < lo))
      (cs.map fun c => (c.1.headD 0 - c.1.tail.headD 0, c.2 - c.1.tail.headD 0 * s)) 0 s
  | r + 1, cs, s => bnd (fun lo hi => allFrom (fun v => force (fun s' =>
        fmap (fun c => (c.1.tail, c.2 - c.1.headD 0 * v)) (nosol r · s') cs []) (s - v))
          (hi - lo + 1).toNat lo)
      ((cs.filter fun c => c.1.tail.all (· == 0)).map fun c => (c.1.headD 0, c.2)) 0 s

/-- For every excess of the list `es`, no numbers `N_o ≥ 0` (`r + 2` windows) with the right sum
satisfy all certificates. -/
def cutsNo (d k e₀ r : ℕ) (es : List ℕ) (cs : List ECert) : Bool :=
  es.all fun e => decide (e ≤ e₀) &&
    fmap (fun c => (c.w, ubd d k e₀ e c / c.D)) (fun l => force (nosol r l) (half d k e - 1)) cs []

end LeapsInBounds.Proofs.CageEven
