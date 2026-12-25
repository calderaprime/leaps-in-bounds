import LeapsInBounds.Proofs.BookRamseyCount

/-!
# Rousseau and Sheehan's bound for 29 more pairs of books

Rousseau and Sheehan ([*On Ramsey numbers for books*, 1978](https://doi.org/10.1002/jgt.3190020110)) proved
`R(B_m, B_n) ≤ 2(m + n) + 2` whenever `2(m + n) + 1 > (n - m)^2 / 3`. Each theorem here is that bound for one pair,
by `BookRamseyCount.counting`: at `2(m + n) + 2` vertices every possible red degree gives a vertex term below the
required one, which `decide` checks.
-/

namespace LeapsInBounds.Proofs.BookRamseyCountMore

open BookRamseyCount

/-- `R(B_6, B_13) ≤ 40`. -/
theorem upper_6_13 : BookRamsey.UpperBound 6 13 40 := counting 5 12 40 (by decide) (by decide)

/-- `R(B_6, B_14) ≤ 42`. -/
theorem upper_6_14 : BookRamsey.UpperBound 6 14 42 := counting 5 13 42 (by decide) (by decide)

/-- `R(B_6, B_15) ≤ 44`. -/
theorem upper_6_15 : BookRamsey.UpperBound 6 15 44 := counting 5 14 44 (by decide) (by decide)

/-- `R(B_6, B_16) ≤ 46`. -/
theorem upper_6_16 : BookRamsey.UpperBound 6 16 46 := counting 5 15 46 (by decide) (by decide)

/-- `R(B_6, B_17) ≤ 48`. -/
theorem upper_6_17 : BookRamsey.UpperBound 6 17 48 := counting 5 16 48 (by decide) (by decide)

/-- `R(B_6, B_18) ≤ 50`. -/
theorem upper_6_18 : BookRamsey.UpperBound 6 18 50 := counting 5 17 50 (by decide) (by decide)

/-- `R(B_7, B_13) ≤ 42`. -/
theorem upper_7_13 : BookRamsey.UpperBound 7 13 42 := counting 6 12 42 (by decide) (by decide)

/-- `R(B_7, B_14) ≤ 44`. -/
theorem upper_7_14 : BookRamsey.UpperBound 7 14 44 := counting 6 13 44 (by decide) (by decide)

/-- `R(B_7, B_15) ≤ 46`. -/
theorem upper_7_15 : BookRamsey.UpperBound 7 15 46 := counting 6 14 46 (by decide) (by decide)

/-- `R(B_7, B_16) ≤ 48`. -/
theorem upper_7_16 : BookRamsey.UpperBound 7 16 48 := counting 6 15 48 (by decide) (by decide)

/-- `R(B_7, B_17) ≤ 50`. -/
theorem upper_7_17 : BookRamsey.UpperBound 7 17 50 := counting 6 16 50 (by decide) (by decide)

/-- `R(B_7, B_18) ≤ 52`. -/
theorem upper_7_18 : BookRamsey.UpperBound 7 18 52 := counting 6 17 52 (by decide) (by decide)

/-- `R(B_7, B_19) ≤ 54`. -/
theorem upper_7_19 : BookRamsey.UpperBound 7 19 54 := counting 6 18 54 (by decide) (by decide)

/-- `R(B_8, B_15) ≤ 48`. -/
theorem upper_8_15 : BookRamsey.UpperBound 8 15 48 := counting 7 14 48 (by decide) (by decide)

/-- `R(B_8, B_16) ≤ 50`. -/
theorem upper_8_16 : BookRamsey.UpperBound 8 16 50 := counting 7 15 50 (by decide) (by decide)

/-- `R(B_8, B_17) ≤ 52`. -/
theorem upper_8_17 : BookRamsey.UpperBound 8 17 52 := counting 7 16 52 (by decide) (by decide)

/-- `R(B_8, B_18) ≤ 54`. -/
theorem upper_8_18 : BookRamsey.UpperBound 8 18 54 := counting 7 17 54 (by decide) (by decide)

/-- `R(B_8, B_19) ≤ 56`. -/
theorem upper_8_19 : BookRamsey.UpperBound 8 19 56 := counting 7 18 56 (by decide) (by decide)

/-- `R(B_8, B_20) ≤ 58`. -/
theorem upper_8_20 : BookRamsey.UpperBound 8 20 58 := counting 7 19 58 (by decide) (by decide)

/-- `R(B_9, B_15) ≤ 50`. -/
theorem upper_9_15 : BookRamsey.UpperBound 9 15 50 := counting 8 14 50 (by decide) (by decide)

/-- `R(B_9, B_16) ≤ 52`. -/
theorem upper_9_16 : BookRamsey.UpperBound 9 16 52 := counting 8 15 52 (by decide) (by decide)

/-- `R(B_9, B_17) ≤ 54`. -/
theorem upper_9_17 : BookRamsey.UpperBound 9 17 54 := counting 8 16 54 (by decide) (by decide)

/-- `R(B_9, B_18) ≤ 56`. -/
theorem upper_9_18 : BookRamsey.UpperBound 9 18 56 := counting 8 17 56 (by decide) (by decide)

/-- `R(B_9, B_19) ≤ 58`. -/
theorem upper_9_19 : BookRamsey.UpperBound 9 19 58 := counting 8 18 58 (by decide) (by decide)

/-- `R(B_9, B_20) ≤ 60`. -/
theorem upper_9_20 : BookRamsey.UpperBound 9 20 60 := counting 8 19 60 (by decide) (by decide)

/-- `R(B_10, B_17) ≤ 56`. -/
theorem upper_10_17 : BookRamsey.UpperBound 10 17 56 := counting 9 16 56 (by decide) (by decide)

/-- `R(B_10, B_18) ≤ 58`. -/
theorem upper_10_18 : BookRamsey.UpperBound 10 18 58 := counting 9 17 58 (by decide) (by decide)

/-- `R(B_10, B_19) ≤ 60`. -/
theorem upper_10_19 : BookRamsey.UpperBound 10 19 60 := counting 9 18 60 (by decide) (by decide)

/-- `R(B_10, B_20) ≤ 62`. -/
theorem upper_10_20 : BookRamsey.UpperBound 10 20 62 := counting 9 19 62 (by decide) (by decide)

end LeapsInBounds.Proofs.BookRamseyCountMore
