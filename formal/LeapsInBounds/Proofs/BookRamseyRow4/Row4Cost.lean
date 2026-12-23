module

public import LeapsInBounds.Proofs.BookRamseyRow4.Screen

@[expose] public section

/-!
# The row `m = 4`: Cost

The cost row: `∑_{x ∈ H} C_t(q_x, a_x) ≤ W_t(3, k)`, from the rooted row. Notation: a root `u` of maximum degree `k`, `H` the red graph on `N(u)`, `q_x = c_ux`, `a_x = k - d_x`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {b : ℤ} {n : ℤ}

/-- The cost `C_t(q, a)` of a vertex of `H` with local degree `q` and loss `a`. -/
def costC (n N k t q a : ℤ) : ℤ := (3 - q) * (1 - q + (N - 1 - n) - 2 * k + 2 * t) + 2 * (k - 1 - t - q) * a

/-- `W_t(3, k) - W_t(q, k - a) = k C_t(q, a)`. -/
theorem W_cost (n N k t q a : ℤ) : W n N k t 3 k - W n N k t q (k - a) = k * costC n N k t q a := by
  unfold W costC; ring

/-- The cost row: at a root `u` of degree `k ≥ 1`, the costs of the vertices of `H` are at
most the budget `W_t(3, k)`. -/
theorem cost_row (n : ℤ) (h : Avoiding 3 (n - 1) A) (u : Fin N) (t : ℤ) (hk : 1 ≤ deg A u) :
    ∑ x, A u x * costC n N (deg A u) t (common A u x) (deg A u - deg A x) ≤ W n N (deg A u) t 3 (deg A u) := by
  have rr := rooted_row n h u t
  set k := deg A u with hkdef
  have pt : ∀ x, A u x * W n N k t (common A u x) (deg A x) =
      A u x * W n N k t 3 k - k * (A u x * costC n N k t (common A u x) (k - deg A x)) := by
    intro x
    have := W_cost n N k t (common A u x) (k - deg A x)
    rw [sub_sub_cancel] at this
    linear_combination (A u x) * (-this)
  rw [sum_congr rfl (fun x _ => pt x), sum_sub_distrib, ← sum_mul, ← mul_sum] at rr
  have hdeg : ∑ x, A u x = k := rfl
  rw [hdeg] at rr
  nlinarith

end LeapsInBounds.Proofs.BookRamseyRow4
