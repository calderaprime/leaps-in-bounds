module

public import LeapsInBounds.Statements.DegreeDiameter
import all LeapsInBounds.Proofs.DegreeDiameterDamerell
import Mathlib.Tactic

/-!
# `N(3, k) ≤ M(3, k) - 2` for `4 ≤ k ≤ 10`, by Damerell's argument

The general step is `DegreeDiameterDamerell.upper_of_data`, which covers every odd `d ≥ 3` and
`k ≥ 3`; that file applies it to 29 pairs with `d ≥ 5`. Here it is applied to `d = 3`. For each
`k` the data is the same kind as there: the coefficients of `F`, the quotient `S`, points at odd
multiples of `1/8` between which `F` changes sign, and a root of `F` strictly between two
consecutive integers inside `(-2√2, 2√2)`. A Python script found the data; Lean checks all of it.
-/

public section

namespace LeapsInBounds.Proofs.DegreeDiameterCubicDamerell

open Polynomial Finset LeapsInBounds.Proofs.DegreeDiameterDamerell

theorem upper_3_4 : DegreeDiameter.UpperBound 3 4 44 := by
  have hf0 : fco 3 4 0 = 4 := by decide
  have hf1 : fco 3 4 1 = -4 := by decide
  have hf2 : fco 3 4 2 = -6 := by decide
  have hf3 : fco 3 4 3 = 1 := by decide
  have hf4 : fco 3 4 4 = 1 := by decide
  have hc0 : cf 3 0 0 = 1 := by decide
  have hc1 : cf 3 1 0 = 0 := by decide
  have hc2 : cf 3 2 0 = 3 := by decide
  have hc3 : cf 3 3 0 = 0 := by decide
  have hc4 : cf 3 4 0 = 15 := by decide
  have hF : ∀ l : ℝ, Fv 3 4 l = 4 - 4 * l - 6 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 3) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 72 + 12 * l - 12 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4,
          hc0, hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-21 / 8, -19 / 8, -9 / 8, 5 / 8, 19 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_3_5 : DegreeDiameter.UpperBound 3 5 92 := by
  have hf0 : fco 3 5 0 = 4 := by decide
  have hf1 : fco 3 5 1 = 12 := by decide
  have hf2 : fco 3 5 2 = -6 := by decide
  have hf3 : fco 3 5 3 = -8 := by decide
  have hf4 : fco 3 5 4 = 1 := by decide
  have hf5 : fco 3 5 5 = 1 := by decide
  have hc0 : cf 3 0 0 = 1 := by decide
  have hc1 : cf 3 1 0 = 0 := by decide
  have hc2 : cf 3 2 0 = 3 := by decide
  have hc3 : cf 3 3 0 = 0 := by decide
  have hc4 : cf 3 4 0 = 15 := by decide
  have hc5 : cf 3 5 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 3 5 l = 4 + 12 * l - 6 * l ^ 2 - 8 * l ^ 3 + l ^ 4 + l ^ 5 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5]
    push_cast; ring
  have h := upper_of_data (d := 3) (k := 5) (by norm_num) (by norm_num) (by norm_num) hf5
    (fun l => 90 + 15 * l - 15 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hc0, hc1, hc2, hc3, hc4, hc5]
      push_cast; ring)
    (fun j => ([-21 / 8, -19 / 8, -13 / 8, -1 / 8, 11 / 8, 21 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_3_6 : DegreeDiameter.UpperBound 3 6 188 := by
  have hf0 : fco 3 6 0 = -8 := by decide
  have hf1 : fco 3 6 1 = 12 := by decide
  have hf2 : fco 3 6 2 = 24 := by decide
  have hf3 : fco 3 6 3 = -8 := by decide
  have hf4 : fco 3 6 4 = -10 := by decide
  have hf5 : fco 3 6 5 = 1 := by decide
  have hf6 : fco 3 6 6 = 1 := by decide
  have hc0 : cf 3 0 0 = 1 := by decide
  have hc1 : cf 3 1 0 = 0 := by decide
  have hc2 : cf 3 2 0 = 3 := by decide
  have hc3 : cf 3 3 0 = 0 := by decide
  have hc4 : cf 3 4 0 = 15 := by decide
  have hc5 : cf 3 5 0 = 0 := by decide
  have hc6 : cf 3 6 0 = 87 := by decide
  have hF : ∀ l : ℝ, Fv 3 6 l = -8 + 12 * l + 24 * l ^ 2 - 8 * l ^ 3 - 10 * l ^ 4 + l ^ 5 + l ^ 6 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6]
    push_cast; ring
  have h := upper_of_data (d := 3) (k := 6) (by norm_num) (by norm_num) (by norm_num) hf6
    (fun l => 108 + 18 * l - 18 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6,
          hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      push_cast; ring)
    (fun j => ([-23 / 8, -17 / 8, -9 / 8, 3 / 8, 5 / 8, 15 / 8, 21 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    3 (by norm_num) (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_3_7 : DegreeDiameter.UpperBound 3 7 380 := by
  have hf0 : fco 3 7 0 = -8 := by decide
  have hf1 : fco 3 7 1 = -32 := by decide
  have hf2 : fco 3 7 2 = 24 := by decide
  have hf3 : fco 3 7 3 = 40 := by decide
  have hf4 : fco 3 7 4 = -10 := by decide
  have hf5 : fco 3 7 5 = -12 := by decide
  have hf6 : fco 3 7 6 = 1 := by decide
  have hf7 : fco 3 7 7 = 1 := by decide
  have hc0 : cf 3 0 0 = 1 := by decide
  have hc1 : cf 3 1 0 = 0 := by decide
  have hc2 : cf 3 2 0 = 3 := by decide
  have hc3 : cf 3 3 0 = 0 := by decide
  have hc4 : cf 3 4 0 = 15 := by decide
  have hc5 : cf 3 5 0 = 0 := by decide
  have hc6 : cf 3 6 0 = 87 := by decide
  have hc7 : cf 3 7 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 3 7 l = -8 - 32 * l + 24 * l ^ 2 + 40 * l ^ 3 - 10 * l ^ 4 - 12 * l ^ 5 + l ^ 6 + l ^ 7 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]
    push_cast; ring
  have h := upper_of_data (d := 3) (k := 7) (by norm_num) (by norm_num) (by norm_num) hf7
    (fun l => 126 + 21 * l - 21 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7,
          hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      push_cast; ring)
    (fun j => ([-23 / 8, -19 / 8, -17 / 8, -9 / 8, -1 / 8, 9 / 8, 17 / 8, 21 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    1 (by norm_num) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_3_8 : DegreeDiameter.UpperBound 3 8 764 := by
  have hf0 : fco 3 8 0 = 16 := by decide
  have hf1 : fco 3 8 1 = -32 := by decide
  have hf2 : fco 3 8 2 = -80 := by decide
  have hf3 : fco 3 8 3 = 40 := by decide
  have hf4 : fco 3 8 4 = 60 := by decide
  have hf5 : fco 3 8 5 = -12 := by decide
  have hf6 : fco 3 8 6 = -14 := by decide
  have hf7 : fco 3 8 7 = 1 := by decide
  have hf8 : fco 3 8 8 = 1 := by decide
  have hc0 : cf 3 0 0 = 1 := by decide
  have hc1 : cf 3 1 0 = 0 := by decide
  have hc2 : cf 3 2 0 = 3 := by decide
  have hc3 : cf 3 3 0 = 0 := by decide
  have hc4 : cf 3 4 0 = 15 := by decide
  have hc5 : cf 3 5 0 = 0 := by decide
  have hc6 : cf 3 6 0 = 87 := by decide
  have hc7 : cf 3 7 0 = 0 := by decide
  have hc8 : cf 3 8 0 = 543 := by decide
  have hF : ∀ l : ℝ, Fv 3 8 l = 16 - 32 * l - 80 * l ^ 2 + 40 * l ^ 3 + 60 * l ^ 4 - 12 * l ^ 5 - 14 * l ^ 6 + l ^ 7 + l ^ 8 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    push_cast; ring
  have h := upper_of_data (d := 3) (k := 8) (by norm_num) (by norm_num) (by norm_num) hf8
    (fun l => 144 + 24 * l - 24 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8,
          hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
      push_cast; ring)
    (fun j => ([-23 / 8, -19 / 8, -17 / 8, -11 / 8, -5 / 8, 3 / 8, 11 / 8, 17 / 8, 23 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    1 (by norm_num) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_3_9 : DegreeDiameter.UpperBound 3 9 1532 := by
  have hf0 : fco 3 9 0 = 16 := by decide
  have hf1 : fco 3 9 1 = 80 := by decide
  have hf2 : fco 3 9 2 = -80 := by decide
  have hf3 : fco 3 9 3 = -160 := by decide
  have hf4 : fco 3 9 4 = 60 := by decide
  have hf5 : fco 3 9 5 = 84 := by decide
  have hf6 : fco 3 9 6 = -14 := by decide
  have hf7 : fco 3 9 7 = -16 := by decide
  have hf8 : fco 3 9 8 = 1 := by decide
  have hf9 : fco 3 9 9 = 1 := by decide
  have hc0 : cf 3 0 0 = 1 := by decide
  have hc1 : cf 3 1 0 = 0 := by decide
  have hc2 : cf 3 2 0 = 3 := by decide
  have hc3 : cf 3 3 0 = 0 := by decide
  have hc4 : cf 3 4 0 = 15 := by decide
  have hc5 : cf 3 5 0 = 0 := by decide
  have hc6 : cf 3 6 0 = 87 := by decide
  have hc7 : cf 3 7 0 = 0 := by decide
  have hc8 : cf 3 8 0 = 543 := by decide
  have hc9 : cf 3 9 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 3 9 l = 16 + 80 * l - 80 * l ^ 2 - 160 * l ^ 3 + 60 * l ^ 4 + 84 * l ^ 5 - 14 * l ^ 6 - 16 * l ^ 7 + l ^ 8 + l ^ 9 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
    push_cast; ring
  have h := upper_of_data (d := 3) (k := 9) (by norm_num) (by norm_num) (by norm_num) hf9
    (fun l => 162 + 27 * l - 27 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9,
          hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
      push_cast; ring)
    (fun j => ([-23 / 8, -21 / 8, -19 / 8, -13 / 8, -7 / 8, -1 / 8, 7 / 8, 13 / 8, 19 / 8, 23 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    1 (by norm_num) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_3_10 : DegreeDiameter.UpperBound 3 10 3068 := by
  have hf0 : fco 3 10 0 = -32 := by decide
  have hf1 : fco 3 10 1 = 80 := by decide
  have hf2 : fco 3 10 2 = 240 := by decide
  have hf3 : fco 3 10 3 = -160 := by decide
  have hf4 : fco 3 10 4 = -280 := by decide
  have hf5 : fco 3 10 5 = 84 := by decide
  have hf6 : fco 3 10 6 = 112 := by decide
  have hf7 : fco 3 10 7 = -16 := by decide
  have hf8 : fco 3 10 8 = -18 := by decide
  have hf9 : fco 3 10 9 = 1 := by decide
  have hf10 : fco 3 10 10 = 1 := by decide
  have hc0 : cf 3 0 0 = 1 := by decide
  have hc1 : cf 3 1 0 = 0 := by decide
  have hc2 : cf 3 2 0 = 3 := by decide
  have hc3 : cf 3 3 0 = 0 := by decide
  have hc4 : cf 3 4 0 = 15 := by decide
  have hc5 : cf 3 5 0 = 0 := by decide
  have hc6 : cf 3 6 0 = 87 := by decide
  have hc7 : cf 3 7 0 = 0 := by decide
  have hc8 : cf 3 8 0 = 543 := by decide
  have hc9 : cf 3 9 0 = 0 := by decide
  have hc10 : cf 3 10 0 = 3543 := by decide
  have hF : ∀ l : ℝ, Fv 3 10 l = -32 + 80 * l + 240 * l ^ 2 - 160 * l ^ 3 - 280 * l ^ 4 + 84 * l ^ 5 + 112 * l ^ 6 - 16 * l ^ 7 - 18 * l ^ 8 + l ^ 9 + l ^ 10 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
    push_cast; ring
  have h := upper_of_data (d := 3) (k := 10) (by norm_num) (by norm_num) (by norm_num) hf10
    (fun l => 180 + 30 * l - 30 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10,
          hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
      push_cast; ring)
    (fun j => ([-23 / 8, -21 / 8, -19 / 8, -15 / 8, -9 / 8, -3 / 8, 3 / 8, 9 / 8, 15 / 8, 19 / 8, 23 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    1 (by norm_num) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

end LeapsInBounds.Proofs.DegreeDiameterCubicDamerell
