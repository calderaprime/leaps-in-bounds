module

public import Mathlib.Tactic

@[expose] public section

/-!
# The row `m = 4`: the score certificate of the maximum-degree screen

Cell `(4, n, N)`: red page cap `3`, `b = N - 1 - n`. For a root `u` of maximum red degree `k`, let `H` be the red
graph on `N(u)`, `q_x` the degree of `x` in `H`, and `s = N - 1 - k`. For an integer `t` the rooted row is
`∑_{x ∈ H} W t (q_x) (d_x) ≥ 0` with

  `W t q d = k (2 (k - 4 - t) d - (b + 1)(k - 4) + 8 t - (3 - q)(1 - q + b - 2 d + 2 t)) + s t (t + 1)`.

`screenOK n N k t` checks that every *score* is negative. A score bounds, from above, six times one piece of the
row: an isolate of `H`, an edge of `H` in no triangle of `H`, or a triangle of `H`. The triangle scores cover all
`4^3` type triples (also the mixed ones with type `(3, 2)`, which occur only in a local `K_4`), so no case analysis
of local `K_4`'s is needed. The pieces add up to six times
the row, so the screen excludes the maximum degree `k` (`Screen.screen_false`).

All numbers are integers: the edge shares `(6 / q) W` have `q ∈ {1, 2, 3}`. The checks are plain `Bool`
computations, evaluated by `decide` in the kernel.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

/-- The rooted row coefficient `W_t(q, d)` at a root of degree `k`. -/
def W (n N k t q d : ℤ) : ℤ :=
  k * (2 * (k - 4 - t) * d - ((N - 1 - n) + 1) * (k - 4) + 8 * t - (3 - q) * (1 - q + (N - 1 - n) - 2 * d + 2 * t)) +
    (N - 1 - k) * t * (t + 1)

/-- The degree bound of an endpoint of local degree `a` on an edge whose other endpoint has local degree `c`:
`k` if `a = 1`, otherwise `min k (n + 8 + a + c - k)` (the two-page bound). -/
def endBound (n k a c : ℤ) : ℤ := if a = 1 then k else min k (n + 8 + a + c - k)

/-- Score of an edge of `H` in no triangle, local degrees `a ≤ c`, scaled by `6`. -/
def edgeScore (n N k t a c : ℤ) : ℤ :=
  let X := endBound n k a c
  let Y := min (endBound n k c a) (N - k + 3 + a + c - X)
  (6 / a) * W n N k t a X + (6 / c) * W n N k t c Y

/-- The slope of `W` in `d`: `W t q d = W t q 0 + slopeW t q * d`. -/
def slopeW (k t q : ℤ) : ℤ := 2 * k * (k - 1 - t - q)

/-- The maximum of `s1 d1 + s2 d2 + s3 d3` over `0 ≤ d_i ≤ k`, `∑ d_i ≤ L`, for `s1 ≥ s2 ≥ s3 ≥ 0` (greedy filling). -/
def lpVal (k L s1 s2 s3 : ℤ) : ℤ := (s1 - s2) * min k L + (s2 - s3) * min (2 * k) L + s3 * min (3 * k) L

/-- `lpVal` over the six orders of the slopes (the sorted order is one of them). -/
def lpMax (k L s1 s2 s3 : ℤ) : ℤ :=
  max (max (lpVal k L s1 s2 s3) (lpVal k L s1 s3 s2)) (max (max (lpVal k L s2 s1 s3) (lpVal k L s2 s3 s1))
    (max (lpVal k L s3 s1 s2) (lpVal k L s3 s2 s1)))

/-- Score of a local triangle whose vertices have types `(q, w)`: `w` is the vertex's multiplier. The degrees obey
`d ≤ k` and the red-`K_4` bound `∑ d ≤ N + 14 - k`. -/
def triScore (n N k t : ℤ) (p1 p2 p3 : ℤ × ℤ) : ℤ :=
  p1.2 * W n N k t p1.1 0 + p2.2 * W n N k t p2.1 0 + p3.2 * W n N k t p3.1 0 +
    lpMax k (N + 14 - k) (p1.2 * slopeW k t p1.1) (p2.2 * slopeW k t p2.1) (p3.2 * slopeW k t p3.1)

/-- The four vertex types of a local triangle. -/
def triTypes : List (ℤ × ℤ) := [(2, 6), (3, 4), (3, 3), (3, 2)]

/-- Every score is negative (and `0 ≤ t ≤ k - 4`). -/
def screenOK (n N k t : ℤ) : Bool :=
  decide (0 ≤ t) && decide (t ≤ k - 4) &&
  decide (6 * W n N k t 0 k < 0) &&
  [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)].all (fun p => decide (edgeScore n N k t p.1 p.2 < 0)) &&
  triTypes.all (fun p1 => triTypes.all (fun p2 => triTypes.all (fun p3 => decide (triScore n N k t p1 p2 p3 < 0))))

/-- The Goodman budget of a vertex of red degree `d` in the cell `(4, n, N)`. -/
def f (n N d : ℤ) : ℤ := 3 * d + (N - 1 - d) * (d - (N - 1 - n)) + N * d - 2 * d ^ 2

end LeapsInBounds.Proofs.BookRamseyRow4
