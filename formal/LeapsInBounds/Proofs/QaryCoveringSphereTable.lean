module

public import LeapsInBounds.Proofs.QaryCoveringSphere

/-!
# Sphere-covering lower bounds for `K_q(n, R)`, `q ∈ {2, 4, 5}`

Each theorem applies `QaryCoveringSphere.lowerBound_of_volumeFast`: a `q`-ary covering of
length `n` and radius `R` has at least `k` words when `(k - 1) V_q(n, R) < qⁿ`, where
`V_q(n, R) = ∑_{i ≤ R} C(n, i) (q - 1)^i` is the size of a Hamming ball. The value `k` is
`⌈qⁿ / V_q(n, R)⌉`, the classical sphere-covering bound, and each side condition is one
arithmetic check by `decide`.

`QaryCoveringSphere` generalizes `TernaryCoveringSphere` (daniel-munro, after A. Florath's
CoveringCodes library) and `QaryCoveringRadiusOne` (weiwenlan) to every `q` and `R`.
Written for the Leaps in Bounds registry by AI agents (Claude).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.QaryCoveringSphereTable

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringSphere

/-- `K_2(11, 1) ≥ 171`: `(171 - 1) · 12 < 2^11 = 2048`. -/
theorem lower_2_11_1 : LowerBound 2 11 1 171 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(11, 2) ≥ 31`: `(31 - 1) · 67 < 2^11 = 2048`. -/
theorem lower_2_11_2 : LowerBound 2 11 2 31 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(11, 3) ≥ 9`: `(9 - 1) · 232 < 2^11 = 2048`. -/
theorem lower_2_11_3 : LowerBound 2 11 3 9 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(13, 1) ≥ 586`: `(586 - 1) · 14 < 2^13 = 8192`. -/
theorem lower_2_13_1 : LowerBound 2 13 1 586 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(14, 2) ≥ 155`: `(155 - 1) · 106 < 2^14 = 16384`. -/
theorem lower_2_14_2 : LowerBound 2 14 2 155 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(14, 4) ≥ 12`: `(12 - 1) · 1471 < 2^14 = 16384`. -/
theorem lower_2_14_4 : LowerBound 2 14 4 12 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(15, 3) ≥ 57`: `(57 - 1) · 576 < 2^15 = 32768`. -/
theorem lower_2_15_3 : LowerBound 2 15 3 57 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(17, 1) ≥ 7282`: `(7282 - 1) · 18 < 2^17 = 131072`. -/
theorem lower_2_17_1 : LowerBound 2 17 1 7282 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(17, 2) ≥ 852`: `(852 - 1) · 154 < 2^17 = 131072`. -/
theorem lower_2_17_2 : LowerBound 2 17 2 852 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(17, 5) ≥ 14`: `(14 - 1) · 9402 < 2^17 = 131072`. -/
theorem lower_2_17_5 : LowerBound 2 17 5 14 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(17, 6) ≥ 7`: `(7 - 1) · 21778 < 2^17 = 131072`. -/
theorem lower_2_17_6 : LowerBound 2 17 6 7 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(19, 3) ≥ 452`: `(452 - 1) · 1160 < 2^19 = 524288`. -/
theorem lower_2_19_3 : LowerBound 2 19 3 452 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(19, 4) ≥ 105`: `(105 - 1) · 5036 < 2^19 = 524288`. -/
theorem lower_2_19_4 : LowerBound 2 19 4 105 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(20, 2) ≥ 4970`: `(4970 - 1) · 211 < 2^20 = 1048576`. -/
theorem lower_2_20_2 : LowerBound 2 20 2 4970 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(20, 6) ≥ 18`: `(18 - 1) · 60460 < 2^20 = 1048576`. -/
theorem lower_2_20_6 : LowerBound 2 20 6 18 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_2(21, 1) ≥ 95326`: `(95326 - 1) · 22 < 2^21 = 2097152`. -/
theorem lower_2_21_1 : LowerBound 2 21 1 95326 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(6, 2) ≥ 27`: `(27 - 1) · 154 < 4^6 = 4096`. -/
theorem lower_4_6_2 : LowerBound 4 6 2 27 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(7, 1) ≥ 745`: `(745 - 1) · 22 < 4^7 = 16384`. -/
theorem lower_4_7_1 : LowerBound 4 7 1 745 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(7, 2) ≥ 78`: `(78 - 1) · 211 < 4^7 = 16384`. -/
theorem lower_4_7_2 : LowerBound 4 7 2 78 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(7, 3) ≥ 15`: `(15 - 1) · 1156 < 4^7 = 16384`. -/
theorem lower_4_7_3 : LowerBound 4 7 3 15 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(7, 4) ≥ 5`: `(5 - 1) · 3991 < 4^7 = 16384`. -/
theorem lower_4_7_4 : LowerBound 4 7 4 5 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(8, 2) ≥ 237`: `(237 - 1) · 277 < 4^8 = 65536`. -/
theorem lower_4_8_2 : LowerBound 4 8 2 237 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(9, 1) ≥ 9363`: `(9363 - 1) · 28 < 4^9 = 262144`. -/
theorem lower_4_9_1 : LowerBound 4 9 1 9363 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(9, 2) ≥ 745`: `(745 - 1) · 352 < 4^9 = 262144`. -/
theorem lower_4_9_2 : LowerBound 4 9 2 745 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(9, 4) ≥ 21`: `(21 - 1) · 12826 < 4^9 = 262144`. -/
theorem lower_4_9_4 : LowerBound 4 9 4 21 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(9, 5) ≥ 7`: `(7 - 1) · 43444 < 4^9 = 262144`. -/
theorem lower_4_9_5 : LowerBound 4 9 5 7 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(10, 2) ≥ 2405`: `(2405 - 1) · 436 < 4^10 = 1048576`. -/
theorem lower_4_10_2 : LowerBound 4 10 2 2405 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(10, 6) ≥ 5`: `(5 - 1) · 235012 < 4^10 = 1048576`. -/
theorem lower_4_10_6 : LowerBound 4 10 6 5 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(11, 1) ≥ 123362`: `(123362 - 1) · 34 < 4^11 = 4194304`. -/
theorem lower_4_11_1 : LowerBound 4 11 1 123362 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(11, 2) ≥ 7929`: `(7929 - 1) · 529 < 4^11 = 4194304`. -/
theorem lower_4_11_2 : LowerBound 4 11 2 7929 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(11, 3) ≥ 842`: `(842 - 1) · 4984 < 4^11 = 4194304`. -/
theorem lower_4_11_3 : LowerBound 4 11 3 842 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(11, 5) ≥ 30`: `(30 - 1) · 143980 < 4^11 = 4194304`. -/
theorem lower_4_11_5 : LowerBound 4 11 5 30 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_4(11, 7) ≥ 4`: `(4 - 1) · 1202488 < 4^11 = 4194304`. -/
theorem lower_4_11_7 : LowerBound 4 11 7 4 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(4, 1) ≥ 37`: `(37 - 1) · 17 < 5^4 = 625`. -/
theorem lower_5_4_1 : LowerBound 5 4 1 37 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(5, 1) ≥ 149`: `(149 - 1) · 21 < 5^5 = 3125`. -/
theorem lower_5_5_1 : LowerBound 5 5 1 149 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(7, 1) ≥ 2694`: `(2694 - 1) · 29 < 5^7 = 78125`. -/
theorem lower_5_7_1 : LowerBound 5 7 1 2694 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(7, 3) ≥ 30`: `(30 - 1) · 2605 < 5^7 = 78125`. -/
theorem lower_5_7_3 : LowerBound 5 7 3 30 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(8, 1) ≥ 11838`: `(11838 - 1) · 33 < 5^8 = 390625`. -/
theorem lower_5_8_1 : LowerBound 5 8 1 11838 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(8, 2) ≥ 813`: `(813 - 1) · 481 < 5^8 = 390625`. -/
theorem lower_5_8_2 : LowerBound 5 8 2 813 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(8, 3) ≥ 97`: `(97 - 1) · 4065 < 5^8 = 390625`. -/
theorem lower_5_8_3 : LowerBound 5 8 3 97 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(8, 5) ≥ 5`: `(5 - 1) · 79329 < 5^8 = 390625`. -/
theorem lower_5_8_5 : LowerBound 5 8 5 5 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(9, 1) ≥ 52788`: `(52788 - 1) · 37 < 5^9 = 1953125`. -/
theorem lower_5_9_1 : LowerBound 5 9 1 52788 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(9, 3) ≥ 327`: `(327 - 1) · 5989 < 5^9 = 1953125`. -/
theorem lower_5_9_3 : LowerBound 5 9 3 327 :=
  lowerBound_of_volumeFast (by decide)

/-- `K_5(9, 4) ≥ 52`: `(52 - 1) · 38245 < 5^9 = 1953125`. -/
theorem lower_5_9_4 : LowerBound 5 9 4 52 :=
  lowerBound_of_volumeFast (by decide)

end LeapsInBounds.Proofs.QaryCoveringSphereTable
