module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fin.Embedding

/-!
# Finite unions numbers

Formal statements of bounds on the finite unions number `FU_m(k)`: the
smallest `n` such that every coloring of the nonempty subsets of `{1, …, n}`
with `k` colors has `m` pairwise disjoint nonempty subsets whose unions, of one
or more of them, all have the same color. This is the finite unions theorem of
Folkman, Rado and Sanders. For `m = 2`, it asks for two disjoint nonempty
subsets `X` and `Y` such that `X`, `Y` and `X ∪ Y` have the same color.

A certificate for `finite-unions-{m}-{k}` with lower bound `n` must prove
`LowerBound m k n`, and one with upper bound `n` must prove
`UpperBound m k n`.

The ground set `{1, …, n}` is `Fin n`, and a coloring is a function
`c : Finset (Fin n) → Fin k`. It also colors the empty set, but that color
doesn't matter. The `m` subsets are `X : Fin m → Finset (Fin n)`, and the
union of those indexed by `I : Finset (Fin m)` is `I.biUnion X`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.FiniteUnions

/-- The coloring `c` of the subsets of `Fin n` has `m` pairwise disjoint
nonempty subsets whose unions, of one or more of them, all have the same
color. -/
def HasMonoUnions (m k n : ℕ) (c : Finset (Fin n) → Fin k) : Prop :=
  ∃ X : Fin m → Finset (Fin n), (∀ i, (X i).Nonempty) ∧
    Pairwise (fun i j => Disjoint (X i) (X j)) ∧
    ∃ color : Fin k, ∀ I : Finset (Fin m), I.Nonempty → c (I.biUnion X) = color

/-- `FU_m(k) ≥ n`: some coloring of the subsets of a set of `n - 1` elements
with `k` colors has no `m` pairwise disjoint nonempty subsets whose unions all
have the same color. -/
def LowerBound (m k n : ℕ) : Prop :=
  ∃ c : Finset (Fin (n - 1)) → Fin k, ¬ HasMonoUnions m k (n - 1) c

/-- `FU_m(k) ≤ n`: every coloring of the subsets of a set of `n` elements with
`k` colors has `m` pairwise disjoint nonempty subsets whose unions all have
the same color. -/
def UpperBound (m k n : ℕ) : Prop :=
  ∀ c : Finset (Fin n) → Fin k, HasMonoUnions m k n c

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {m k a b : ℕ} (hl : LowerBound m k a)
    (hu : UpperBound m k b) : a ≤ b := by
  by_contra h
  obtain ⟨c, hc⟩ := hl
  have hle : b ≤ a - 1 := by omega
  let f := Fin.castLEEmb hle
  obtain ⟨X, hX, hdisj, color, hcolor⟩ := hu (fun S => c (S.map f))
  refine hc ⟨fun i => (X i).map f, fun i => (hX i).map,
    fun i j hij => (Finset.disjoint_map f).mpr (hdisj hij), color, fun I hI => ?_⟩
  rw [← hcolor I hI]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_map]
  exact ⟨fun ⟨i, hi, y, hy, hyx⟩ => ⟨y, ⟨i, hi, hy⟩, hyx⟩,
    fun ⟨y, ⟨i, hi, hy⟩, hyx⟩ => ⟨i, hi, y, hy, hyx⟩⟩

end LeapsInBounds.FiniteUnions
