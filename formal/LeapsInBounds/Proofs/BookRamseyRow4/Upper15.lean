module

public import LeapsInBounds.Proofs.BookRamseyRow4.Retained

@[expose] public section

/-!
# `R(B_4, B_15) ≤ 38`

Let `u` have maximum red degree `k` in a colouring of `K_38` with no red `B_4` and no blue `B_15`. The Goodman budget
(`global_deficit_sum`) gives `k ≥ 15`: the budget `f(d)` of a degree `d ≤ 14` is negative. For every
`15 ≤ k ≤ 37` the maximum-degree screen `screenOK 15 38 k t` holds with the listed `t`, then `t = k - 6`
(`table15_ok`, one kernel evaluation), so `no_avoiding` closes the cell.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

/-- The budget below 15 and the screen for every `15 ≤ k ≤ 37`. -/
theorem table15_ok : rowTable 15 38 15 15 [6, 8, 10, 11, 13, 14, 15] = true := by decide

theorem book_ramsey_4_15_upper : LeapsInBounds.BookRamsey.UpperBound 4 15 38 :=
  upperBound_of_no_avoiding (r := 3) (b := 14) (by norm_num) (by norm_num)
    (fun _ => no_avoiding (n := 15) table15_ok (by norm_num))

end LeapsInBounds.Proofs.BookRamseyRow4
