module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1Table
public import LeapsInBounds.Proofs.QaryCoveringGame
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L7A
import Mathlib.Tactic

/-!
# Layers 7-7 of table t1 for `K₅(9, 5) ≥ 19`

Checked by the kernel in chunks (one per number of codewords with one agreement).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L7

open LeapsInBounds.CoveringCode QaryCoveringGame

theorem chunk_7_10 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 10 = true := by decide +kernel
theorem chunk_7_11 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 11 = true := by decide +kernel
theorem chunk_7_12 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 12 = true := by decide +kernel
theorem chunk_7_13 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 13 = true := by decide +kernel
theorem chunk_7_14 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 14 = true := by decide +kernel
theorem chunk_7_15 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 15 = true := by decide +kernel
theorem chunk_7_16 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 16 = true := by decide +kernel
theorem chunk_7_17 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 17 = true := by decide +kernel
theorem chunk_7_18 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 7 18 = true := by decide +kernel
public theorem layer_7 : verifyLayer QaryCoveringGameQ5N9T1Table.table 18 5 3 7 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_0
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_1
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_2
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_3
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_4
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_5
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_6
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_7
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_8
  · exact QaryCoveringGameQ5N9T1L7A.chunk_7_9
  · exact chunk_7_10
  · exact chunk_7_11
  · exact chunk_7_12
  · exact chunk_7_13
  · exact chunk_7_14
  · exact chunk_7_15
  · exact chunk_7_16
  · exact chunk_7_17
  · exact chunk_7_18

end LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L7
