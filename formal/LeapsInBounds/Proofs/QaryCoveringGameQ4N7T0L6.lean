module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T0Table
public import LeapsInBounds.Proofs.QaryCoveringGame
import Mathlib.Tactic

/-!
# Layers 6-6 of table t0 for `K₄(7, 3) ≥ 19`

Checked by the kernel in chunks (one per number of codewords with one agreement).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ4N7T0L6

open LeapsInBounds.CoveringCode QaryCoveringGame

theorem chunk_6_0 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 0 = true := by decide +kernel
theorem chunk_6_1 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 1 = true := by decide +kernel
theorem chunk_6_2 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 2 = true := by decide +kernel
theorem chunk_6_3 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 3 = true := by decide +kernel
theorem chunk_6_4 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 4 = true := by decide +kernel
theorem chunk_6_5 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 5 = true := by decide +kernel
theorem chunk_6_6 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 6 = true := by decide +kernel
theorem chunk_6_7 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 7 = true := by decide +kernel
theorem chunk_6_8 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 8 = true := by decide +kernel
theorem chunk_6_9 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 9 = true := by decide +kernel
theorem chunk_6_10 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 10 = true := by decide +kernel
theorem chunk_6_11 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 11 = true := by decide +kernel
theorem chunk_6_12 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 12 = true := by decide +kernel
theorem chunk_6_13 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 13 = true := by decide +kernel
theorem chunk_6_14 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 14 = true := by decide +kernel
theorem chunk_6_15 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 15 = true := by decide +kernel
theorem chunk_6_16 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 16 = true := by decide +kernel
theorem chunk_6_17 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 17 = true := by decide +kernel
theorem chunk_6_18 : chunk QaryCoveringGameQ4N7T0Table.table 18 4 0 6 18 = true := by decide +kernel
public theorem layer_6 : verifyLayer QaryCoveringGameQ4N7T0Table.table 18 4 0 6 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_6_0
  · exact chunk_6_1
  · exact chunk_6_2
  · exact chunk_6_3
  · exact chunk_6_4
  · exact chunk_6_5
  · exact chunk_6_6
  · exact chunk_6_7
  · exact chunk_6_8
  · exact chunk_6_9
  · exact chunk_6_10
  · exact chunk_6_11
  · exact chunk_6_12
  · exact chunk_6_13
  · exact chunk_6_14
  · exact chunk_6_15
  · exact chunk_6_16
  · exact chunk_6_17
  · exact chunk_6_18

end LeapsInBounds.Proofs.QaryCoveringGameQ4N7T0L6
