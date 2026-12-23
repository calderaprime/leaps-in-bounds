module

public import LeapsInBounds.Proofs.RegularWindowCuts
import Mathlib.Tactic

/-!
# Running through a large box in several kernel checks

`cuts_exclude` (`RegularWindowCuts`) needs `noPoint cuts box rest [] = true`, one computation over
the whole box. For a large box the kernel needs much memory for it. Here the box is given
explicitly (`cuts_exclude_box`) and the computation is split along the first coordinates
(`noPoint_split`): one check for each value of that coordinate.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CageWindow

open Finset LeapsInBounds.Proofs.RegularWindow

lemma allFrom_of_forall {f : ℤ → Bool} : ∀ (n : ℕ) (lo : ℤ),
    (∀ i : ℕ, i < n → f (lo + i) = true) → allFrom f n lo = true
  | 0, _, _ => rfl
  | n + 1, lo, h => by
    rw [allFrom, Bool.and_eq_true]
    refine ⟨?_, allFrom_of_forall n (lo + 1) fun i hi => ?_⟩
    · have h0 := h 0 (Nat.succ_pos n)
      simpa using h0
    · have h1 := h (i + 1) (by omega)
      have e : lo + ((i + 1 : ℕ) : ℤ) = lo + 1 + (i : ℤ) := by push_cast; ring
      rw [e] at h1
      exact h1

/-- The first coordinate of the box takes the values `lo, …, lo + n - 1`: one check for each. -/
theorem noPoint_split (cuts : List (List ℤ × ℤ)) (lo hi : ℤ) (b : ℤ × ℤ) (box : List (ℤ × ℤ))
    (rest : ℤ) (acc : List ℤ) (n : ℕ) (hn : (hi - lo + 1).toNat = n)
    (h : ∀ i : ℕ, i < n →
      noPoint cuts (b :: box) (rest - (lo + i)) ((lo + i) :: acc) = true) :
    noPoint cuts ((lo, hi) :: b :: box) rest acc = true := by
  subst hn
  rw [noPoint]
  exact allFrom_of_forall _ _ h

/-- `cuts_exclude` with the box written out. -/
theorem cuts_exclude_box {k n : ℕ} (certs : List Cert) (N : ℕ → ℕ)
    (total : ∑ s ∈ range k, N s + 1 = n)
    (H : ∀ c ∈ certs, ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit)
    (len : (certs.all fun c => c.w.length == k) = true) (bx : List (ℤ × ℤ))
    (hbx : boxOf certs k n = bx)
    (no : noPoint (certs.map fun c => (c.w, c.limit)) bx ((n : ℤ) - 1) [] = true) : False :=
  cuts_exclude certs N total H len (hbx ▸ no)

end LeapsInBounds.Proofs.CageWindow
