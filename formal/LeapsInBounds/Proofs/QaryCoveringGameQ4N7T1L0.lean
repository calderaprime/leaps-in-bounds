module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1Table
public import LeapsInBounds.Proofs.QaryCoveringGame
import Mathlib.Tactic

/-!
# Layers 0-4 of table t1 for `K₄(7, 3) ≥ 19`

Checked by the kernel in chunks (one per number of codewords with one agreement).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L0

open LeapsInBounds.CoveringCode QaryCoveringGame

theorem chunk_0_0 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 0 = true := by decide +kernel
theorem chunk_0_1 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 1 = true := by decide +kernel
theorem chunk_0_2 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 2 = true := by decide +kernel
theorem chunk_0_3 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 3 = true := by decide +kernel
theorem chunk_0_4 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 4 = true := by decide +kernel
theorem chunk_0_5 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 5 = true := by decide +kernel
theorem chunk_0_6 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 6 = true := by decide +kernel
theorem chunk_0_7 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 7 = true := by decide +kernel
theorem chunk_0_8 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 8 = true := by decide +kernel
theorem chunk_0_9 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 9 = true := by decide +kernel
theorem chunk_0_10 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 10 = true := by decide +kernel
theorem chunk_0_11 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 11 = true := by decide +kernel
theorem chunk_0_12 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 12 = true := by decide +kernel
theorem chunk_0_13 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 13 = true := by decide +kernel
theorem chunk_0_14 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 14 = true := by decide +kernel
theorem chunk_0_15 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 15 = true := by decide +kernel
theorem chunk_0_16 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 16 = true := by decide +kernel
theorem chunk_0_17 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 17 = true := by decide +kernel
theorem chunk_0_18 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 0 18 = true := by decide +kernel
public theorem layer_0 : verifyLayer QaryCoveringGameQ4N7T1Table.table 18 4 4 0 = true := by
  rw [verifyLayer_eq_chunks]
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

theorem chunk_1_0 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 0 = true := by decide +kernel
theorem chunk_1_1 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 1 = true := by decide +kernel
theorem chunk_1_2 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 2 = true := by decide +kernel
theorem chunk_1_3 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 3 = true := by decide +kernel
theorem chunk_1_4 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 4 = true := by decide +kernel
theorem chunk_1_5 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 5 = true := by decide +kernel
theorem chunk_1_6 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 6 = true := by decide +kernel
theorem chunk_1_7 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 7 = true := by decide +kernel
theorem chunk_1_8 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 8 = true := by decide +kernel
theorem chunk_1_9 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 9 = true := by decide +kernel
theorem chunk_1_10 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 10 = true := by decide +kernel
theorem chunk_1_11 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 11 = true := by decide +kernel
theorem chunk_1_12 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 12 = true := by decide +kernel
theorem chunk_1_13 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 13 = true := by decide +kernel
theorem chunk_1_14 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 14 = true := by decide +kernel
theorem chunk_1_15 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 15 = true := by decide +kernel
theorem chunk_1_16 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 16 = true := by decide +kernel
theorem chunk_1_17 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 17 = true := by decide +kernel
theorem chunk_1_18 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 1 18 = true := by decide +kernel
public theorem layer_1 : verifyLayer QaryCoveringGameQ4N7T1Table.table 18 4 4 1 = true := by
  rw [verifyLayer_eq_chunks]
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

theorem chunk_2_0 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 0 = true := by decide +kernel
theorem chunk_2_1 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 1 = true := by decide +kernel
theorem chunk_2_2 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 2 = true := by decide +kernel
theorem chunk_2_3 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 3 = true := by decide +kernel
theorem chunk_2_4 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 4 = true := by decide +kernel
theorem chunk_2_5 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 5 = true := by decide +kernel
theorem chunk_2_6 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 6 = true := by decide +kernel
theorem chunk_2_7 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 7 = true := by decide +kernel
theorem chunk_2_8 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 8 = true := by decide +kernel
theorem chunk_2_9 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 9 = true := by decide +kernel
theorem chunk_2_10 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 10 = true := by decide +kernel
theorem chunk_2_11 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 11 = true := by decide +kernel
theorem chunk_2_12 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 12 = true := by decide +kernel
theorem chunk_2_13 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 13 = true := by decide +kernel
theorem chunk_2_14 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 14 = true := by decide +kernel
theorem chunk_2_15 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 15 = true := by decide +kernel
theorem chunk_2_16 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 16 = true := by decide +kernel
theorem chunk_2_17 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 17 = true := by decide +kernel
theorem chunk_2_18 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 2 18 = true := by decide +kernel
public theorem layer_2 : verifyLayer QaryCoveringGameQ4N7T1Table.table 18 4 4 2 = true := by
  rw [verifyLayer_eq_chunks]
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

theorem chunk_3_0 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 0 = true := by decide +kernel
theorem chunk_3_1 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 1 = true := by decide +kernel
theorem chunk_3_2 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 2 = true := by decide +kernel
theorem chunk_3_3 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 3 = true := by decide +kernel
theorem chunk_3_4 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 4 = true := by decide +kernel
theorem chunk_3_5 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 5 = true := by decide +kernel
theorem chunk_3_6 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 6 = true := by decide +kernel
theorem chunk_3_7 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 7 = true := by decide +kernel
theorem chunk_3_8 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 8 = true := by decide +kernel
theorem chunk_3_9 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 9 = true := by decide +kernel
theorem chunk_3_10 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 10 = true := by decide +kernel
theorem chunk_3_11 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 11 = true := by decide +kernel
theorem chunk_3_12 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 12 = true := by decide +kernel
theorem chunk_3_13 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 13 = true := by decide +kernel
theorem chunk_3_14 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 14 = true := by decide +kernel
theorem chunk_3_15 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 15 = true := by decide +kernel
theorem chunk_3_16 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 16 = true := by decide +kernel
theorem chunk_3_17 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 17 = true := by decide +kernel
theorem chunk_3_18 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 3 18 = true := by decide +kernel
public theorem layer_3 : verifyLayer QaryCoveringGameQ4N7T1Table.table 18 4 4 3 = true := by
  rw [verifyLayer_eq_chunks]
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

theorem chunk_4_0 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 0 = true := by decide +kernel
theorem chunk_4_1 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 1 = true := by decide +kernel
theorem chunk_4_2 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 2 = true := by decide +kernel
theorem chunk_4_3 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 3 = true := by decide +kernel
theorem chunk_4_4 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 4 = true := by decide +kernel
theorem chunk_4_5 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 5 = true := by decide +kernel
theorem chunk_4_6 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 6 = true := by decide +kernel
theorem chunk_4_7 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 7 = true := by decide +kernel
theorem chunk_4_8 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 8 = true := by decide +kernel
theorem chunk_4_9 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 9 = true := by decide +kernel
theorem chunk_4_10 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 10 = true := by decide +kernel
theorem chunk_4_11 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 11 = true := by decide +kernel
theorem chunk_4_12 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 12 = true := by decide +kernel
theorem chunk_4_13 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 13 = true := by decide +kernel
theorem chunk_4_14 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 14 = true := by decide +kernel
theorem chunk_4_15 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 15 = true := by decide +kernel
theorem chunk_4_16 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 16 = true := by decide +kernel
theorem chunk_4_17 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 17 = true := by decide +kernel
theorem chunk_4_18 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 4 18 = true := by decide +kernel
public theorem layer_4 : verifyLayer QaryCoveringGameQ4N7T1Table.table 18 4 4 4 = true := by
  rw [verifyLayer_eq_chunks]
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

end LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L0
