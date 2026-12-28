module

public import LeapsInBounds.Proofs.QaryCoveringExcess

/-!
# Excess (van Wee-type) lower bounds for `K_q(n, R)`, `q ∈ {2, 4, 5}`

Each theorem applies `QaryCoveringExcess.lowerBound_of_excessFast` with a residue `e` and a
surplus `a`: every condition is a check on numbers, done at once by `decide`. Each value is the
least `M` with `e (qⁿ - M V_{R-1}) ≤ (n (q - 1) - R - a)(M V_R - qⁿ)`, above the sphere-covering
bound of `QaryCoveringSphereTable` for the same constant.

The general theorem generalizes `TernaryCoveringVanWee` (Deldor14) to every alphabet size and
radius; the method is G. J. M. van Wee's (1988, binary; 1991, `q`-ary).
Written for the Leaps in Bounds registry by AI agents (Claude).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.QaryCoveringExcessTable

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringExcess

/-- `K_2(8, 1) ≥ 32` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_8_1 : LowerBound 2 8 1 32 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(10, 1) ≥ 103` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_10_1 : LowerBound 2 10 1 103 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(10, 2) ≥ 21` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_10_2 : LowerBound 2 10 2 21 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(12, 1) ≥ 342` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_12_1 : LowerBound 2 12 1 342 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(12, 2) ≥ 61` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_12_2 : LowerBound 2 12 2 61 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(12, 3) ≥ 17` (residue `e = 3`, surplus `a = 0`). -/
theorem lower_2_12_3 : LowerBound 2 12 3 17 :=
  lowerBound_of_excessFast (e := 3) (a := 0) (by decide)

/-- `K_2(13, 2) ≥ 96` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_13_2 : LowerBound 2 13 2 96 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(13, 3) ≥ 25` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_13_3 : LowerBound 2 13 3 25 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(13, 4) ≥ 9` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_13_4 : LowerBound 2 13 4 9 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(14, 1) ≥ 1171` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_14_1 : LowerBound 2 14 1 1171 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(14, 3) ≥ 38` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_14_3 : LowerBound 2 14 3 38 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(15, 2) ≥ 307` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_15_2 : LowerBound 2 15 2 307 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(15, 4) ≥ 21` (residue `e = 4`, surplus `a = 0`). -/
theorem lower_2_15_4 : LowerBound 2 15 4 21 :=
  lowerBound_of_excessFast (e := 4) (a := 0) (by decide)

/-- `K_2(15, 5) ≥ 8` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_15_5 : LowerBound 2 15 5 8 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(16, 1) ≥ 4096` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_16_1 : LowerBound 2 16 1 4096 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(16, 2) ≥ 509` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_16_2 : LowerBound 2 16 2 509 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(16, 3) ≥ 111` (residue `e = 3`, surplus `a = 0`). -/
theorem lower_2_16_3 : LowerBound 2 16 3 111 :=
  lowerBound_of_excessFast (e := 3) (a := 0) (by decide)

/-- `K_2(16, 4) ≥ 31` (residue `e = 3`, surplus `a = 0`). -/
theorem lower_2_16_4 : LowerBound 2 16 4 31 :=
  lowerBound_of_excessFast (e := 3) (a := 0) (by decide)

/-- `K_2(16, 5) ≥ 11` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_16_5 : LowerBound 2 16 5 11 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(17, 3) ≥ 175` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_17_3 : LowerBound 2 17 3 175 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(17, 4) ≥ 46` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_17_4 : LowerBound 2 17 4 46 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(18, 1) ≥ 14564` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_18_1 : LowerBound 2 18 1 14564 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(18, 2) ≥ 1692` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_18_2 : LowerBound 2 18 2 1692 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(18, 3) ≥ 280` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_18_3 : LowerBound 2 18 3 280 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(18, 4) ≥ 69` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_18_4 : LowerBound 2 18 4 69 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(18, 5) ≥ 26` (residue `e = 5`, surplus `a = 0`). -/
theorem lower_2_18_5 : LowerBound 2 18 5 26 :=
  lowerBound_of_excessFast (e := 5) (a := 0) (by decide)

/-- `K_2(18, 6) ≥ 10` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_18_6 : LowerBound 2 18 6 10 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(19, 2) ≥ 2889` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_19_2 : LowerBound 2 19 2 2889 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(19, 5) ≥ 38` (residue `e = 4`, surplus `a = 0`). -/
theorem lower_2_19_5 : LowerBound 2 19 5 38 :=
  lowerBound_of_excessFast (e := 4) (a := 0) (by decide)

/-- `K_2(19, 6) ≥ 13` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_19_6 : LowerBound 2 19 6 13 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(19, 7) ≥ 7` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_19_7 : LowerBound 2 19 7 7 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(20, 1) ≥ 52429` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_20_1 : LowerBound 2 20 1 52429 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(20, 3) ≥ 889` (residue `e = 3`, surplus `a = 0`). -/
theorem lower_2_20_3 : LowerBound 2 20 3 889 :=
  lowerBound_of_excessFast (e := 3) (a := 0) (by decide)

/-- `K_2(20, 4) ≥ 201` (residue `e = 4`, surplus `a = 0`). -/
theorem lower_2_20_4 : LowerBound 2 20 4 201 :=
  lowerBound_of_excessFast (e := 4) (a := 0) (by decide)

/-- `K_2(20, 5) ≥ 55` (residue `e = 3`, surplus `a = 0`). -/
theorem lower_2_20_5 : LowerBound 2 20 5 55 :=
  lowerBound_of_excessFast (e := 3) (a := 0) (by decide)

/-- `K_2(20, 7) ≥ 9` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_20_7 : LowerBound 2 20 7 9 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(21, 2) ≥ 9893` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_21_2 : LowerBound 2 21 2 9893 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(21, 3) ≥ 1468` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_21_3 : LowerBound 2 21 3 1468 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(21, 4) ≥ 316` (residue `e = 3`, surplus `a = 0`). -/
theorem lower_2_21_4 : LowerBound 2 21 4 316 :=
  lowerBound_of_excessFast (e := 3) (a := 0) (by decide)

/-- `K_2(21, 5) ≥ 82` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_21_5 : LowerBound 2 21 5 82 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(21, 6) ≥ 32` (residue `e = 6`, surplus `a = 0`). -/
theorem lower_2_21_6 : LowerBound 2 21 6 32 :=
  lowerBound_of_excessFast (e := 6) (a := 0) (by decide)

/-- `K_2(21, 7) ≥ 12` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_21_7 : LowerBound 2 21 7 12 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(21, 8) ≥ 7` (residue `e = 5`, surplus `a = 0`). -/
theorem lower_2_21_8 : LowerBound 2 21 8 7 :=
  lowerBound_of_excessFast (e := 5) (a := 0) (by decide)

/-- `K_2(22, 1) ≥ 190651` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_22_1 : LowerBound 2 22 1 190651 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(22, 2) ≥ 17261` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_22_2 : LowerBound 2 22 2 17261 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(22, 3) ≥ 2443` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_22_3 : LowerBound 2 22 3 2443 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(22, 4) ≥ 501` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_2_22_4 : LowerBound 2 22 4 501 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_2(22, 5) ≥ 124` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_22_5 : LowerBound 2 22 5 124 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(22, 6) ≥ 46` (residue `e = 5`, surplus `a = 0`). -/
theorem lower_2_22_6 : LowerBound 2 22 6 46 :=
  lowerBound_of_excessFast (e := 5) (a := 0) (by decide)

/-- `K_2(22, 7) ≥ 16` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_22_7 : LowerBound 2 22 7 16 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_2(22, 8) ≥ 8` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_2_22_8 : LowerBound 2 22 8 8 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_4(6, 1) ≥ 228` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_4_6_1 : LowerBound 4 6 1 228 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_4(6, 3) ≥ 7` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_4_6_3 : LowerBound 4 6 3 7 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_4(8, 1) ≥ 2731` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_4_8_1 : LowerBound 4 8 1 2731 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_4(8, 3) ≥ 39` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_4_8_3 : LowerBound 4 8 3 39 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_4(8, 4) ≥ 10` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_4_8_4 : LowerBound 4 8 4 10 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_4(9, 3) ≥ 108` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_4_9_3 : LowerBound 4 9 3 108 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_4(10, 1) ≥ 34953` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_4_10_1 : LowerBound 4 10 1 34953 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_4(10, 3) ≥ 313` (residue `e = 3`, surplus `a = 0`). -/
theorem lower_4_10_3 : LowerBound 4 10 3 313 :=
  lowerBound_of_excessFast (e := 3) (a := 0) (by decide)

/-- `K_4(10, 4) ≥ 55` (residue `e = 2`, surplus `a = 2`). -/
theorem lower_4_10_4 : LowerBound 4 10 4 55 :=
  lowerBound_of_excessFast (e := 2) (a := 2) (by decide)

/-- `K_4(10, 5) ≥ 15` (residue `e = 3`, surplus `a = 2`). -/
theorem lower_4_10_5 : LowerBound 4 10 5 15 :=
  lowerBound_of_excessFast (e := 3) (a := 2) (by decide)

/-- `K_4(11, 4) ≥ 148` (residue `e = 4`, surplus `a = 0`). -/
theorem lower_4_11_4 : LowerBound 4 11 4 148 :=
  lowerBound_of_excessFast (e := 4) (a := 0) (by decide)

/-- `K_4(11, 6) ≥ 10` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_4_11_6 : LowerBound 4 11 6 10 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_5(6, 2) ≥ 64` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_5_6_2 : LowerBound 5 6 2 64 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_5(7, 2) ≥ 222` (residue `e = 1`, surplus `a = 0`). -/
theorem lower_5_7_2 : LowerBound 5 7 2 222 :=
  lowerBound_of_excessFast (e := 1) (a := 0) (by decide)

/-- `K_5(7, 4) ≥ 8` (residue `e = 1`, surplus `a = 3`). -/
theorem lower_5_7_4 : LowerBound 5 7 4 8 :=
  lowerBound_of_excessFast (e := 1) (a := 3) (by decide)

/-- `K_5(8, 4) ≥ 20` (residue `e = 3`, surplus `a = 0`). -/
theorem lower_5_8_4 : LowerBound 5 8 4 20 :=
  lowerBound_of_excessFast (e := 3) (a := 0) (by decide)

/-- `K_5(9, 2) ≥ 3362` (residue `e = 2`, surplus `a = 0`). -/
theorem lower_5_9_2 : LowerBound 5 9 2 3362 :=
  lowerBound_of_excessFast (e := 2) (a := 0) (by decide)

/-- `K_5(9, 5) ≥ 13` (residue `e = 1`, surplus `a = 4`). -/
theorem lower_5_9_5 : LowerBound 5 9 5 13 :=
  lowerBound_of_excessFast (e := 1) (a := 4) (by decide)

/-- `K_5(9, 6) ≥ 5` (residue `e = 2`, surplus `a = 3`). -/
theorem lower_5_9_6 : LowerBound 5 9 6 5 :=
  lowerBound_of_excessFast (e := 2) (a := 3) (by decide)

end LeapsInBounds.Proofs.QaryCoveringExcessTable
