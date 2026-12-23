module

public import LeapsInBounds.Proofs.BookRamseyRow4.SignSum

@[expose] public section

/-!
# Polynomial bounds for the sign sum

For `y` in `[v - 4h, v + 4h]`: `P(y) > 0` and `(1 - ε)^2 v ≤ y P(y)^2 ≤ (1 + ε)^2 v`, where
`P(y) = 1 + c1 x + c2 x^2`, `x = (v - y)/v` (the hypothesis of `sign_sum`).
Each bound is split into eight intervals; on `[a, a + w]` the polynomial in `s = y - a` is at least
`c_0 + Σ_{i ≥ 1} min(0, c_i) w^i ≥ 0` (`poly_lb`). The intervals were found by exact rational bisection.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.Sign

/-- A term `c s^i` with `0 ≤ s ≤ w` is at least `min 0 c · w^i`. -/
theorem term_lb (c s w : ℝ) (i : ℕ) (hs : 0 ≤ s) (hw : s ≤ w) : min 0 c * w ^ i ≤ c * s ^ i := by
  have p0 : 0 ≤ s ^ i := pow_nonneg hs i
  have p1 : s ^ i ≤ w ^ i := pow_le_pow_left₀ hs hw i
  rcases le_total 0 c with hc | hc
  · rw [min_eq_left hc, zero_mul]; exact mul_nonneg hc p0
  · rw [min_eq_right hc]; nlinarith

/-- A degree-five polynomial on `[0, w]` is at least `c_0 + Σ_{i ≥ 1} min(0, c_i) w^i`. -/
theorem poly_lb (s w : ℝ) (hs : 0 ≤ s) (hw : s ≤ w) (c0 c1 c2 c3 c4 c5 : ℝ)
    (hc : 0 ≤ c0 + min 0 c1 * w ^ 1 + min 0 c2 * w ^ 2 + min 0 c3 * w ^ 3 + min 0 c4 * w ^ 4 + min 0 c5 * w ^ 5) :
    0 ≤ c0 * s ^ 0 + c1 * s ^ 1 + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 := by
  have := term_lb c1 s w 1 hs hw; have := term_lb c2 s w 2 hs hw; have := term_lb c3 s w 3 hs hw
  have := term_lb c4 s w 4 hs hw; have := term_lb c5 s w 5 hs hw
  simp only [pow_zero, mul_one]
  linarith

end LeapsInBounds.Proofs.BookRamseyRow4.Sign
