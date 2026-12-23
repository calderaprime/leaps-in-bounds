module

public import LeapsInBounds.Proofs.BookRamseyRow4.End13

@[expose] public section

/-!
# The rounded sign sum at `(4,19)@45`: the final interval

With `T0 = 144`, `T1 = -144`, `-576 ≤ T2 ≤ 2304 - 12 (45 - 2j)`, `c1 = 0.524`, `c2 = 0.397`, `ε = 0.003` and
`0 ≤ j ≤ 22`: `(18 + (44 - j) ε) √52 < L < (20 - (44 - j) ε) √52`. So `S = 2p - 44` with
`|S √52 - L| ≤ (44 - j) ε √52` lies in `(18, 20)`, and it is even: impossible (`end19`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

theorem end19 (p j : ℕ) (T2 : ℝ) (hT2lo : -576 ≤ T2) (hT2hi : T2 ≤ 2304 - 12 * (45 - 2 * (j : ℝ)))
    (hj : j ≤ 22)
    (hS : |(2 * (p : ℝ) - (45 - 1)) * √52 -
      (144 + 4 * (131 / 250) / 52 * (-144) + 16 * (397 / 1000) / 52 ^ 2 * T2)| ≤
        ((45 : ℝ) - 1 - j) * (3 / 1000) * √52) : False := by
  have s0 : 0 < √(52 : ℝ) := by positivity
  have jr : (j : ℝ) ≤ 22 := by exact_mod_cast hj
  have j0 : (0 : ℝ) ≤ j := by positivity
  set L := 144 + 4 * (131 / 250) / 52 * (-144) + 16 * (397 / 1000) / 52 ^ 2 * T2
  -- the two comparisons with √52, at j = 0 and j = 22
  have cmp_lo : (18 + 44 * (3 / 1000)) * √52 < (144 + 4 * (131 / 250) / 52 * (-144) +
      16 * (397 / 1000) / 52 ^ 2 * (-576) : ℝ) := by
    apply mul_sqrt_lt 52 _ _ (by norm_num) (by norm_num); norm_num
  have cmp_hi : (144 + 4 * (131 / 250) / 52 * (-144) + 16 * (397 / 1000) / 52 ^ 2 * (2304 - 12 * (45 - 2 * 22)) +
      22 * (3 / 1000) * 0 : ℝ) < (20 - 22 * (3 / 1000)) * √52 := by
    apply lt_mul_sqrt 52 _ _ (by norm_num) (by norm_num); norm_num
  rw [abs_le] at hS
  obtain ⟨hS1, hS2⟩ := hS
  have Llo : (144 + 4 * (131 / 250) / 52 * (-144) + 16 * (397 / 1000) / 52 ^ 2 * (-576) : ℝ) ≤ L := by
    simp only [L]; nlinarith
  have Lhi : L ≤ 144 + 4 * (131 / 250) / 52 * (-144) + 16 * (397 / 1000) / 52 ^ 2 * (2304 - 12 * 45) +
      16 * (397 / 1000) / 52 ^ 2 * 24 * (j : ℝ) := by
    simp only [L]; nlinarith
  -- 18 < 2p - 44 < 20
  have s8 : √(52 : ℝ) < 8 := by
    rw [show (8 : ℝ) = √64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have js : 0 ≤ (j : ℝ) * √52 := mul_nonneg j0 s0.le
  have dn : 18 * √52 < (2 * (p : ℝ) - 44) * √52 := by nlinarith
  have key : ((j : ℝ) - 22) * (16 * (397 / 1000) / 52 ^ 2 * 24 - 3 / 1000 * √52) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
  have up : (2 * (p : ℝ) - 44) * √52 < 20 * √52 := by nlinarith
  have u2 : 2 * (p : ℝ) - 44 < 20 := lt_of_mul_lt_mul_right up s0.le
  have d2 : 18 < 2 * (p : ℝ) - 44 := lt_of_mul_lt_mul_right dn s0.le
  have a : (31 : ℝ) < p := by linarith
  have b : (p : ℝ) < 32 := by linarith
  have a' : 31 < p := by exact_mod_cast a
  have b' : p < 32 := by exact_mod_cast b
  omega

end LeapsInBounds.Proofs.BookRamseyRow4
