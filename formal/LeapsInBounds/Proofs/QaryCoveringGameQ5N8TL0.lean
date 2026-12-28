module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N8TTable
public import LeapsInBounds.Proofs.QaryCoveringGameFast
import Mathlib.Tactic

/-!
# Layers 0-5 of table t for `K₅(8, 4) ≥ 25`

Checked by the kernel in chunks (one per number of codewords with one agreement).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL0

open LeapsInBounds.CoveringCode QaryCoveringGame

theorem chunk_0_0 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 0 = true := by decide +kernel
theorem chunk_0_1 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 1 = true := by decide +kernel
theorem chunk_0_2 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 2 = true := by decide +kernel
theorem chunk_0_3 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 3 = true := by decide +kernel
theorem chunk_0_4 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 4 = true := by decide +kernel
theorem chunk_0_5 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 5 = true := by decide +kernel
theorem chunk_0_6 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 6 = true := by decide +kernel
theorem chunk_0_7 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 7 = true := by decide +kernel
theorem chunk_0_8 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 8 = true := by decide +kernel
theorem chunk_0_9 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 9 = true := by decide +kernel
theorem chunk_0_10 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 10 = true := by decide +kernel
theorem chunk_0_11 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 11 = true := by decide +kernel
theorem chunk_0_12 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 12 = true := by decide +kernel
theorem chunk_0_13 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 13 = true := by decide +kernel
theorem chunk_0_14 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 14 = true := by decide +kernel
theorem chunk_0_15 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 15 = true := by decide +kernel
theorem chunk_0_16 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 16 = true := by decide +kernel
theorem chunk_0_17 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 17 = true := by decide +kernel
theorem chunk_0_18 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 18 = true := by decide +kernel
theorem chunk_0_19 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 19 = true := by decide +kernel
theorem chunk_0_20 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 20 = true := by decide +kernel
theorem chunk_0_21 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 21 = true := by decide +kernel
theorem chunk_0_22 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 22 = true := by decide +kernel
theorem chunk_0_23 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 23 = true := by decide +kernel
theorem chunk_0_24 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 0 24 = true := by decide +kernel
public theorem layer_0 : QaryCoveringGameFast.verifyLayer0 QaryCoveringGameQ5N8TTable.table 24 5 0 = true := by
  unfold QaryCoveringGameFast.verifyLayer0
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_0_0
  · exact chunk_0_1
  · exact chunk_0_2
  · exact chunk_0_3
  · exact chunk_0_4
  · exact chunk_0_5
  · exact chunk_0_6
  · exact chunk_0_7
  · exact chunk_0_8
  · exact chunk_0_9
  · exact chunk_0_10
  · exact chunk_0_11
  · exact chunk_0_12
  · exact chunk_0_13
  · exact chunk_0_14
  · exact chunk_0_15
  · exact chunk_0_16
  · exact chunk_0_17
  · exact chunk_0_18
  · exact chunk_0_19
  · exact chunk_0_20
  · exact chunk_0_21
  · exact chunk_0_22
  · exact chunk_0_23
  · exact chunk_0_24

theorem chunk_1_0 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 0 = true := by decide +kernel
theorem chunk_1_1 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 1 = true := by decide +kernel
theorem chunk_1_2 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 2 = true := by decide +kernel
theorem chunk_1_3 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 3 = true := by decide +kernel
theorem chunk_1_4 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 4 = true := by decide +kernel
theorem chunk_1_5 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 5 = true := by decide +kernel
theorem chunk_1_6 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 6 = true := by decide +kernel
theorem chunk_1_7 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 7 = true := by decide +kernel
theorem chunk_1_8 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 8 = true := by decide +kernel
theorem chunk_1_9 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 9 = true := by decide +kernel
theorem chunk_1_10 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 10 = true := by decide +kernel
theorem chunk_1_11 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 11 = true := by decide +kernel
theorem chunk_1_12 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 12 = true := by decide +kernel
theorem chunk_1_13 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 13 = true := by decide +kernel
theorem chunk_1_14 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 14 = true := by decide +kernel
theorem chunk_1_15 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 15 = true := by decide +kernel
theorem chunk_1_16 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 16 = true := by decide +kernel
theorem chunk_1_17 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 17 = true := by decide +kernel
theorem chunk_1_18 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 18 = true := by decide +kernel
theorem chunk_1_19 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 19 = true := by decide +kernel
theorem chunk_1_20 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 20 = true := by decide +kernel
theorem chunk_1_21 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 21 = true := by decide +kernel
theorem chunk_1_22 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 22 = true := by decide +kernel
theorem chunk_1_23 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 23 = true := by decide +kernel
theorem chunk_1_24 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 1 24 = true := by decide +kernel
public theorem layer_1 : QaryCoveringGameFast.verifyLayer0 QaryCoveringGameQ5N8TTable.table 24 5 1 = true := by
  unfold QaryCoveringGameFast.verifyLayer0
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_1_0
  · exact chunk_1_1
  · exact chunk_1_2
  · exact chunk_1_3
  · exact chunk_1_4
  · exact chunk_1_5
  · exact chunk_1_6
  · exact chunk_1_7
  · exact chunk_1_8
  · exact chunk_1_9
  · exact chunk_1_10
  · exact chunk_1_11
  · exact chunk_1_12
  · exact chunk_1_13
  · exact chunk_1_14
  · exact chunk_1_15
  · exact chunk_1_16
  · exact chunk_1_17
  · exact chunk_1_18
  · exact chunk_1_19
  · exact chunk_1_20
  · exact chunk_1_21
  · exact chunk_1_22
  · exact chunk_1_23
  · exact chunk_1_24

theorem chunk_2_0 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 0 = true := by decide +kernel
theorem chunk_2_1 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 1 = true := by decide +kernel
theorem chunk_2_2 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 2 = true := by decide +kernel
theorem chunk_2_3 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 3 = true := by decide +kernel
theorem chunk_2_4 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 4 = true := by decide +kernel
theorem chunk_2_5 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 5 = true := by decide +kernel
theorem chunk_2_6 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 6 = true := by decide +kernel
theorem chunk_2_7 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 7 = true := by decide +kernel
theorem chunk_2_8 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 8 = true := by decide +kernel
theorem chunk_2_9 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 9 = true := by decide +kernel
theorem chunk_2_10 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 10 = true := by decide +kernel
theorem chunk_2_11 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 11 = true := by decide +kernel
theorem chunk_2_12 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 12 = true := by decide +kernel
theorem chunk_2_13 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 13 = true := by decide +kernel
theorem chunk_2_14 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 14 = true := by decide +kernel
theorem chunk_2_15 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 15 = true := by decide +kernel
theorem chunk_2_16 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 16 = true := by decide +kernel
theorem chunk_2_17 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 17 = true := by decide +kernel
theorem chunk_2_18 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 18 = true := by decide +kernel
theorem chunk_2_19 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 19 = true := by decide +kernel
theorem chunk_2_20 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 20 = true := by decide +kernel
theorem chunk_2_21 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 21 = true := by decide +kernel
theorem chunk_2_22 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 22 = true := by decide +kernel
theorem chunk_2_23 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 23 = true := by decide +kernel
theorem chunk_2_24 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 2 24 = true := by decide +kernel
public theorem layer_2 : QaryCoveringGameFast.verifyLayer0 QaryCoveringGameQ5N8TTable.table 24 5 2 = true := by
  unfold QaryCoveringGameFast.verifyLayer0
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_2_0
  · exact chunk_2_1
  · exact chunk_2_2
  · exact chunk_2_3
  · exact chunk_2_4
  · exact chunk_2_5
  · exact chunk_2_6
  · exact chunk_2_7
  · exact chunk_2_8
  · exact chunk_2_9
  · exact chunk_2_10
  · exact chunk_2_11
  · exact chunk_2_12
  · exact chunk_2_13
  · exact chunk_2_14
  · exact chunk_2_15
  · exact chunk_2_16
  · exact chunk_2_17
  · exact chunk_2_18
  · exact chunk_2_19
  · exact chunk_2_20
  · exact chunk_2_21
  · exact chunk_2_22
  · exact chunk_2_23
  · exact chunk_2_24

theorem chunk_3_0 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 0 = true := by decide +kernel
theorem chunk_3_1 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 1 = true := by decide +kernel
theorem chunk_3_2 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 2 = true := by decide +kernel
theorem chunk_3_3 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 3 = true := by decide +kernel
theorem chunk_3_4 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 4 = true := by decide +kernel
theorem chunk_3_5 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 5 = true := by decide +kernel
theorem chunk_3_6 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 6 = true := by decide +kernel
theorem chunk_3_7 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 7 = true := by decide +kernel
theorem chunk_3_8 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 8 = true := by decide +kernel
theorem chunk_3_9 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 9 = true := by decide +kernel
theorem chunk_3_10 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 10 = true := by decide +kernel
theorem chunk_3_11 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 11 = true := by decide +kernel
theorem chunk_3_12 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 12 = true := by decide +kernel
theorem chunk_3_13 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 13 = true := by decide +kernel
theorem chunk_3_14 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 14 = true := by decide +kernel
theorem chunk_3_15 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 15 = true := by decide +kernel
theorem chunk_3_16 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 16 = true := by decide +kernel
theorem chunk_3_17 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 17 = true := by decide +kernel
theorem chunk_3_18 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 18 = true := by decide +kernel
theorem chunk_3_19 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 19 = true := by decide +kernel
theorem chunk_3_20 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 20 = true := by decide +kernel
theorem chunk_3_21 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 21 = true := by decide +kernel
theorem chunk_3_22 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 22 = true := by decide +kernel
theorem chunk_3_23 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 23 = true := by decide +kernel
theorem chunk_3_24 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 3 24 = true := by decide +kernel
public theorem layer_3 : QaryCoveringGameFast.verifyLayer0 QaryCoveringGameQ5N8TTable.table 24 5 3 = true := by
  unfold QaryCoveringGameFast.verifyLayer0
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_3_0
  · exact chunk_3_1
  · exact chunk_3_2
  · exact chunk_3_3
  · exact chunk_3_4
  · exact chunk_3_5
  · exact chunk_3_6
  · exact chunk_3_7
  · exact chunk_3_8
  · exact chunk_3_9
  · exact chunk_3_10
  · exact chunk_3_11
  · exact chunk_3_12
  · exact chunk_3_13
  · exact chunk_3_14
  · exact chunk_3_15
  · exact chunk_3_16
  · exact chunk_3_17
  · exact chunk_3_18
  · exact chunk_3_19
  · exact chunk_3_20
  · exact chunk_3_21
  · exact chunk_3_22
  · exact chunk_3_23
  · exact chunk_3_24

theorem chunk_4_0 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 0 = true := by decide +kernel
theorem chunk_4_1 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 1 = true := by decide +kernel
theorem chunk_4_2 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 2 = true := by decide +kernel
theorem chunk_4_3 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 3 = true := by decide +kernel
theorem chunk_4_4 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 4 = true := by decide +kernel
theorem chunk_4_5 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 5 = true := by decide +kernel
theorem chunk_4_6 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 6 = true := by decide +kernel
theorem chunk_4_7 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 7 = true := by decide +kernel
theorem chunk_4_8 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 8 = true := by decide +kernel
theorem chunk_4_9 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 9 = true := by decide +kernel
theorem chunk_4_10 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 10 = true := by decide +kernel
theorem chunk_4_11 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 11 = true := by decide +kernel
theorem chunk_4_12 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 12 = true := by decide +kernel
theorem chunk_4_13 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 13 = true := by decide +kernel
theorem chunk_4_14 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 14 = true := by decide +kernel
theorem chunk_4_15 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 15 = true := by decide +kernel
theorem chunk_4_16 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 16 = true := by decide +kernel
theorem chunk_4_17 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 17 = true := by decide +kernel
theorem chunk_4_18 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 18 = true := by decide +kernel
theorem chunk_4_19 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 19 = true := by decide +kernel
theorem chunk_4_20 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 20 = true := by decide +kernel
theorem chunk_4_21 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 21 = true := by decide +kernel
theorem chunk_4_22 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 22 = true := by decide +kernel
theorem chunk_4_23 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 23 = true := by decide +kernel
theorem chunk_4_24 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 4 24 = true := by decide +kernel
public theorem layer_4 : QaryCoveringGameFast.verifyLayer0 QaryCoveringGameQ5N8TTable.table 24 5 4 = true := by
  unfold QaryCoveringGameFast.verifyLayer0
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_4_0
  · exact chunk_4_1
  · exact chunk_4_2
  · exact chunk_4_3
  · exact chunk_4_4
  · exact chunk_4_5
  · exact chunk_4_6
  · exact chunk_4_7
  · exact chunk_4_8
  · exact chunk_4_9
  · exact chunk_4_10
  · exact chunk_4_11
  · exact chunk_4_12
  · exact chunk_4_13
  · exact chunk_4_14
  · exact chunk_4_15
  · exact chunk_4_16
  · exact chunk_4_17
  · exact chunk_4_18
  · exact chunk_4_19
  · exact chunk_4_20
  · exact chunk_4_21
  · exact chunk_4_22
  · exact chunk_4_23
  · exact chunk_4_24

theorem chunk_5_0 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 0 = true := by decide +kernel
theorem chunk_5_1 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 1 = true := by decide +kernel
theorem chunk_5_2 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 2 = true := by decide +kernel
theorem chunk_5_3 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 3 = true := by decide +kernel
theorem chunk_5_4 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 4 = true := by decide +kernel
theorem chunk_5_5 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 5 = true := by decide +kernel
theorem chunk_5_6 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 6 = true := by decide +kernel
theorem chunk_5_7 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 7 = true := by decide +kernel
theorem chunk_5_8 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 8 = true := by decide +kernel
theorem chunk_5_9 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 9 = true := by decide +kernel
theorem chunk_5_10 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 10 = true := by decide +kernel
theorem chunk_5_11 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 11 = true := by decide +kernel
theorem chunk_5_12 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 12 = true := by decide +kernel
theorem chunk_5_13 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 13 = true := by decide +kernel
theorem chunk_5_14 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 14 = true := by decide +kernel
theorem chunk_5_15 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 15 = true := by decide +kernel
theorem chunk_5_16 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 16 = true := by decide +kernel
theorem chunk_5_17 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 17 = true := by decide +kernel
theorem chunk_5_18 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 18 = true := by decide +kernel
theorem chunk_5_19 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 19 = true := by decide +kernel
theorem chunk_5_20 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 20 = true := by decide +kernel
theorem chunk_5_21 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 21 = true := by decide +kernel
theorem chunk_5_22 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 22 = true := by decide +kernel
theorem chunk_5_23 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 23 = true := by decide +kernel
theorem chunk_5_24 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 5 24 = true := by decide +kernel
public theorem layer_5 : QaryCoveringGameFast.verifyLayer0 QaryCoveringGameQ5N8TTable.table 24 5 5 = true := by
  unfold QaryCoveringGameFast.verifyLayer0
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_5_0
  · exact chunk_5_1
  · exact chunk_5_2
  · exact chunk_5_3
  · exact chunk_5_4
  · exact chunk_5_5
  · exact chunk_5_6
  · exact chunk_5_7
  · exact chunk_5_8
  · exact chunk_5_9
  · exact chunk_5_10
  · exact chunk_5_11
  · exact chunk_5_12
  · exact chunk_5_13
  · exact chunk_5_14
  · exact chunk_5_15
  · exact chunk_5_16
  · exact chunk_5_17
  · exact chunk_5_18
  · exact chunk_5_19
  · exact chunk_5_20
  · exact chunk_5_21
  · exact chunk_5_22
  · exact chunk_5_23
  · exact chunk_5_24

end LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL0
