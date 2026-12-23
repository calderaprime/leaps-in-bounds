module

public import LeapsInBounds.Proofs.RegularWindowBase

/-!
# The trace facts for every defect, given girth at least `2k - 3`

`ManyFacts G d k e al be p2` is what the certificate checker needs to know about a graph with
`Reg G d k e` in which two different non-backtracking walks with the same ends have total length at
least `2k - 3`. Each vertex `x` has a type `(al x, be x)`: with `a y` the number of walks of length
at most `k - 1` from `x` to `y`, less one if there is any, `al x` is the sum of `a` over the vertices
at distance `k - 2` and `be x` the sum over those at distance `k - 1`. The type costs
`d (al + be) + be ≤ e`, and the row sums of `F i B`, `F i T`, `F i R` are bounded in terms of it
(`capP`, `capM`, `capR`; `mb` bounds the entries of the row of `B`). `p2 x` is the row sum of
`F (k-2) B`.

`t0 G i = tr (F i)`, `t1 G k i = tr (F i B)`, `t2 G k e i = tr (F i (B² - e))`,
`t3 G k e i = tr (F i (B³ - (2e-1) B))`, with `F i = walkMat G ℝ i`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cap of the entries of a row of `B` of type `(al, be)`: the surplus next to a vertex, and `d - 1`
or the slack of the cost. -/
def mb (d e al be : ℕ) : ℕ := al + be + min (d - 1) (e - (d * (al + be) + be))

/-- Cap of the row sum of `F (k-1) B` for a row of type `(al, be)`. -/
def capP (d e al be : ℕ) : ℤ := e + ((al : ℤ) + be) * (mb d e al be : ℕ)

/-- Cap of the row sum of `(F 0 + … + F (k-1)) T` for a row of type `(al, be)`. -/
def capM (d e al be : ℕ) : ℤ :=
  ((e : ℤ) ^ 2 - e) + e * (((al : ℤ) + be) * (mb d e al be : ℕ))

/-- Cap of the row sum of `(F 0 + … + F (k-1)) R` for a row of type `(al, be)`. -/
def capR (e al be : ℕ) : ℤ := (e : ℤ) * ((e : ℤ) - 1) ^ 2 * (1 + al + be)

structure ManyFacts (G : SimpleGraph V) [DecidableRel G.Adj] (d k e : ℕ) (al be p2 : V → ℕ) :
    Prop where
  /-- No closed walk of length `1, …, k` contributes to `B`. -/
  diag : ∀ x, defect G k x x = 0
  tr0 : ∀ i < k, t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0
  tr1 : ∀ i, i + 4 ≤ k → t1 G k i = 0
  cost : ∀ x, d * (al x + be x) + be x ≤ e
  p2_ge : ∀ x, al x + 2 * be x ≤ p2 x
  p2_le : ∀ x, p2 x ≤ al x ^ 2 / 2 + be x ^ 2 + be x
  tr1_three : t1 G k (k - 3) = ((∑ x, (al x : ℤ) : ℤ) : ℝ)
  tr1_two : t1 G k (k - 2) = ((∑ x, (p2 x : ℤ) : ℤ) : ℝ)
  tr1_one : t1 G k (k - 1) ≤ ((∑ x, capP d e (al x) (be x) : ℤ) : ℝ)
  sum2 : ∑ i ∈ range k, t2 G k e i ≤ ((∑ x, capM d e (al x) (be x) : ℤ) : ℝ)
  sum3 : ∑ i ∈ range k, t3 G k e i ≤ ((∑ x, capR e (al x) (be x) : ℤ) : ℝ)

end LeapsInBounds.Proofs.RegularWindow
