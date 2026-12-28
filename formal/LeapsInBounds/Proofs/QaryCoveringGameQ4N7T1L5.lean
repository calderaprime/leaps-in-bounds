module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1Table
public import LeapsInBounds.Proofs.QaryCoveringGame
import Mathlib.Tactic

/-!
# Layers 5-5 of table t1 for `K₄(7, 3) ≥ 19`

Checked by the kernel in chunks (one per number of codewords with one agreement).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L5

open LeapsInBounds.CoveringCode QaryCoveringGame

theorem chunk_5_0 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 0 = true := by decide +kernel
theorem chunk_5_1 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 1 = true := by decide +kernel
theorem chunk_5_2 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 2 = true := by decide +kernel
theorem chunk_5_3 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 3 = true := by decide +kernel
theorem chunk_5_4 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 4 = true := by decide +kernel
theorem chunk_5_5 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 5 = true := by decide +kernel
theorem chunk_5_6 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 6 = true := by decide +kernel
theorem chunk_5_7 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 7 = true := by decide +kernel
theorem chunk_5_8 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 8 = true := by decide +kernel
theorem chunk_5_9 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 9 = true := by decide +kernel
theorem chunk_5_10 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 10 = true := by decide +kernel
theorem chunk_5_11 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 11 = true := by decide +kernel
theorem chunk_5_12 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 12 = true := by decide +kernel
theorem chunk_5_13 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 13 = true := by decide +kernel
theorem chunk_5_14 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 14 = true := by decide +kernel
theorem chunk_5_15 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 15 = true := by decide +kernel
theorem chunk_5_16 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 16 = true := by decide +kernel
theorem chunk_5_17 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 17 = true := by decide +kernel
theorem chunk_5_18 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 5 18 = true := by decide +kernel
public theorem layer_5 : verifyLayer QaryCoveringGameQ4N7T1Table.table 18 4 4 5 = true := by
  rw [verifyLayer_eq_chunks]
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

end LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L5
