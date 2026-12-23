module

public import LeapsInBounds.Proofs.RegularWindowBase

/-!
# The trace facts for `e = 2d` and `e = 2d + 1`

`ThreeFacts G d k e r s` is what the certificate checker needs to know about a graph with
`Reg G d k e` when `e ≤ 2d + 1`. Each vertex is on at most one cycle of length `2k - 3` or `2k - 2`;
`r` counts the vertices on one of length `2k - 2` and `s` those on one of length `2k - 3`.
For `e < 2d` this holds with `s = 0`, and then it is `TwoFacts G d k e r`.

`t0 G i = tr (F i)`, `t1 G k i = tr (F i B)`, `t2 G k e i = tr (F i (B² - e))`,
`t3 G k e i = tr (F i (B³ - (2e-1) B))`, with `F i = walkMat G ℝ i`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

structure ThreeFacts (G : SimpleGraph V) [DecidableRel G.Adj] (d k e r s : ℕ) : Prop where
  le : r + s ≤ Fintype.card V
  /-- No closed walk of length `1, …, k` contributes to `B`. -/
  diag : ∀ x, defect G k x x = 0
  tr0 : ∀ i < k, t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0
  tr1 : ∀ i, i + 4 ≤ k → t1 G k i = 0
  tr1_three : t1 G k (k - 3) = 2 * s
  tr1_two : t1 G k (k - 2) = 2 * r + 2 * s
  tr1_one : t1 G k (k - 1) ≤ (e : ℝ) * Fintype.card V - (2 * d - e) * r - 2 * s
  sum2 : ∑ i ∈ range k, t2 G k e i ≤ ((e : ℝ) ^ 2 - e) * (Fintype.card V + r + s)
  sum3 : ∑ i ∈ range k, t3 G k e i ≤
    (e : ℝ) * ((e : ℝ) - 1) ^ 2 * (Fintype.card V + r + s)

end LeapsInBounds.Proofs.RegularWindow
