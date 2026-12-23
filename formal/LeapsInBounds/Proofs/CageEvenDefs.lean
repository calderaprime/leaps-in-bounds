module

public import LeapsInBounds.Proofs.CageWindowGraph
import Mathlib.Tactic

/-!
# Regular graphs of even girth, slightly above the Moore bound: definitions

`EvenExcess G d k eps sg`: `G` is connected and `d`-regular of girth at least `2k`, with
`M + 2 eps` vertices, `M = 2 (1 + (d-1) + … + (d-1)^(k-1))`, and `sg` is the sign vector of a
proper 2-colouring.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CageEven

open SimpleGraph Finset

/-- The Moore bound for girth `2k`: `2 (1 + (d-1) + … + (d-1)^(k-1))`. -/
def mooreE (d k : ℕ) : ℕ := 2 * ∑ i ∈ range k, (d - 1) ^ i

/-- A connected bipartite `d`-regular graph of girth at least `2k` on `mooreE d k + 2 eps`
vertices, with the signs `sg` of its two classes. -/
structure EvenExcess {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d k eps : ℕ) (sg : V → ℤ) : Prop where
  conn : G.Connected
  regular : G.IsRegularOfDegree d
  girth : ((2 * k - 1 : ℕ) : ℕ∞) < G.egirth
  card : Fintype.card V = mooreE d k + 2 * eps
  sg_one : ∀ x, sg x = 1 ∨ sg x = -1
  sg_adj : ∀ x y, G.Adj x y → sg x = -sg y

end LeapsInBounds.Proofs.CageEven
