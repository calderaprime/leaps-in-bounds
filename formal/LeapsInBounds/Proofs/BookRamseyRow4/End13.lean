module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-!
# The rounded sign sum at `(4,13)@34`: the final interval

With `T0 = 73`, `T1 = 117 - 4P`, `45 ≤ T2 ≤ 45 + 36j + 14P`, `c1 = 0.525`, `c2 = 0.4`, `ε = 0.0038` and the
constraints on `(j, P)` (`nine`), the value `L = T0 + 4 c1 T1 / 37 + 16 c2 T2 / 37^2` satisfies
`(11 + 33ε) √37 < L < (13 - 33ε) √37`. So `S = 2p - 33` with `|S √37 - L| ≤ 33 ε √37` lies in `(11, 13)`, and it is odd:
impossible (`end13`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

/-- `b √w < c` from `b^2 w < c^2`, `c > 0`. -/
theorem mul_sqrt_lt (w b c : ℝ) (hw : 0 ≤ w) (hc : 0 < c) (h : b ^ 2 * w < c ^ 2) : b * √w < c := by
  by_contra hh; push Not at hh
  have : c ^ 2 ≤ (b * √w) ^ 2 := pow_le_pow_left₀ hc.le hh 2
  rw [mul_pow, Real.sq_sqrt hw] at this; linarith

/-- `c < b √w` from `c^2 < b^2 w`, `b > 0`. -/
theorem lt_mul_sqrt (w b c : ℝ) (hw : 0 ≤ w) (hb : 0 < b) (h : c ^ 2 < b ^ 2 * w) : c < b * √w := by
  by_contra hh; push Not at hh
  have p0 : 0 ≤ b * √w := mul_nonneg hb.le (Real.sqrt_nonneg w)
  have : (b * √w) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ p0 hh 2
  rw [mul_pow, Real.sq_sqrt hw] at this; linarith

theorem end13 (p j P : ℕ) (T2 : ℝ) (hT2lo : 45 ≤ T2) (hT2hi : T2 ≤ 45 + 36 * j + 14 * P) (hP3 : 3 ∣ P)
    (hPle : P + 2 * j ≤ 34) (h9a : j ≤ 8) (h9b : j ≤ 5 → 15 ≤ P) (h9c : 6 ≤ j → 18 ≤ P)
    (hS : |(2 * (p : ℝ) - (34 - 1)) * √37 -
      (73 + 4 * (21 / 40) / 37 * (117 - 4 * (P : ℝ)) + 16 * (2 / 5) / 37 ^ 2 * T2)| ≤
        (34 - 1) * (19 / 5000) * √37) : False := by
  have s0 : 0 < √(37 : ℝ) := by positivity
  have s2 : √(37 : ℝ) ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hP33 : P ≤ 33 := by
    obtain ⟨c, rfl⟩ := hP3; omega
  have Pr : (P : ℝ) ≤ 33 := by exact_mod_cast hP33
  set L := 73 + 4 * (21 / 40) / 37 * (117 - 4 * (P : ℝ)) + 16 * (2 / 5) / 37 ^ 2 * T2
  -- lower bound for L
  have Llo : (73 + 4 * (21 / 40) / 37 * (117 - 4 * 33) + 16 * (2 / 5) / 37 ^ 2 * 45 : ℝ) ≤ L := by
    simp only [L]; nlinarith
  -- upper bound for L
  have Lhi : L ≤ (73 + 4 * (21 / 40) / 37 * (117 - 4 * 18) + 16 * (2 / 5) / 37 ^ 2 * (45 + 36 * 8 + 14 * 18) : ℝ) ∨
      L ≤ (73 + 4 * (21 / 40) / 37 * (117 - 4 * 15) + 16 * (2 / 5) / 37 ^ 2 * (45 + 36 * 5 + 14 * 15) : ℝ) := by
    rcases le_or_gt 6 j with hj | hj
    · left
      have := h9c hj
      have a : (18 : ℝ) ≤ P := by exact_mod_cast this
      have b : (j : ℝ) ≤ 8 := by exact_mod_cast h9a
      simp only [L]; nlinarith
    · right
      have := h9b (by omega)
      have a : (15 : ℝ) ≤ P := by exact_mod_cast this
      have b : (j : ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by omega)
      simp only [L]; nlinarith
  -- the comparison with √37, by squaring
  have cmp_lo : (11 + 33 * (19 / 5000)) * √37 < (73 + 4 * (21 / 40) / 37 * (117 - 4 * 33) +
      16 * (2 / 5) / 37 ^ 2 * 45 : ℝ) := by
    apply mul_sqrt_lt 37 _ _ (by norm_num) (by norm_num); norm_num
  have cmp_hi1 : (73 + 4 * (21 / 40) / 37 * (117 - 4 * 18) + 16 * (2 / 5) / 37 ^ 2 * (45 + 36 * 8 + 14 * 18) : ℝ) <
      (13 - 33 * (19 / 5000)) * √37 := by
    apply lt_mul_sqrt 37 _ _ (by norm_num) (by norm_num); norm_num
  have cmp_hi2 : (73 + 4 * (21 / 40) / 37 * (117 - 4 * 15) + 16 * (2 / 5) / 37 ^ 2 * (45 + 36 * 5 + 14 * 15) : ℝ) <
      (13 - 33 * (19 / 5000)) * √37 := by
    apply lt_mul_sqrt 37 _ _ (by norm_num) (by norm_num); norm_num
  rw [abs_le] at hS
  obtain ⟨hS1, hS2⟩ := hS
  -- 11 < 2p - 33 < 13
  have up : (2 * (p : ℝ) - 33) * √37 < 13 * √37 := by
    rcases Lhi with h | h <;> nlinarith
  have dn : 11 * √37 < (2 * (p : ℝ) - 33) * √37 := by nlinarith
  have u2 : 2 * (p : ℝ) - 33 < 13 := lt_of_mul_lt_mul_right up s0.le
  have d2 : 11 < 2 * (p : ℝ) - 33 := lt_of_mul_lt_mul_right dn s0.le
  have : (22 : ℝ) < p := by linarith
  have : (p : ℝ) < 23 := by linarith
  have a : 22 < p := by exact_mod_cast ‹(22 : ℝ) < p›
  have b : p < 23 := by exact_mod_cast ‹(p : ℝ) < 23›
  omega

end LeapsInBounds.Proofs.BookRamseyRow4
