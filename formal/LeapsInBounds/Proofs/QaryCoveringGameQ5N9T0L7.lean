module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T0Table
public import LeapsInBounds.Proofs.QaryCoveringGame
import Mathlib.Tactic

/-!
# Layers 7-7 of table t0 for `K₅(9, 5) ≥ 19`

Checked by the kernel in chunks (one per number of codewords with one agreement).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N9T0L7

open LeapsInBounds.CoveringCode QaryCoveringGame

theorem chunk_7_0 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 0 = true := by decide +kernel
theorem chunk_7_1 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 1 = true := by decide +kernel
theorem chunk_7_2 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 2 = true := by decide +kernel
theorem chunk_7_3 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 3 = true := by decide +kernel
theorem chunk_7_4 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 4 = true := by decide +kernel
theorem chunk_7_5 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 5 = true := by decide +kernel
theorem chunk_7_6 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 6 = true := by decide +kernel
theorem chunk_7_7 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 7 = true := by decide +kernel
theorem chunk_7_8 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 8 = true := by decide +kernel
theorem chunk_7_9 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 9 = true := by decide +kernel
theorem chunk_7_10 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 10 = true := by decide +kernel
theorem chunk_7_11 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 11 = true := by decide +kernel
theorem chunk_7_12 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 12 = true := by decide +kernel
theorem chunk_7_13 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 13 = true := by decide +kernel
theorem chunk_7_14 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 14 = true := by decide +kernel
theorem chunk_7_15 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 15 = true := by decide +kernel
theorem chunk_7_16 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 16 = true := by decide +kernel
theorem chunk_7_17 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 17 = true := by decide +kernel
theorem chunk_7_18 : chunk QaryCoveringGameQ5N9T0Table.table 18 5 0 7 18 = true := by decide +kernel
public theorem layer_7 : verifyLayer QaryCoveringGameQ5N9T0Table.table 18 5 0 7 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_7_0
  · exact chunk_7_1
  · exact chunk_7_2
  · exact chunk_7_3
  · exact chunk_7_4
  · exact chunk_7_5
  · exact chunk_7_6
  · exact chunk_7_7
  · exact chunk_7_8
  · exact chunk_7_9
  · exact chunk_7_10
  · exact chunk_7_11
  · exact chunk_7_12
  · exact chunk_7_13
  · exact chunk_7_14
  · exact chunk_7_15
  · exact chunk_7_16
  · exact chunk_7_17
  · exact chunk_7_18

end LeapsInBounds.Proofs.QaryCoveringGameQ5N9T0L7
