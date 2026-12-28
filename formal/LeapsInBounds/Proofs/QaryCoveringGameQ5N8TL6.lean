module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N8TTable
public import LeapsInBounds.Proofs.QaryCoveringGameFast
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL6A
import Mathlib.Tactic

/-!
# Layers 6-6 of table t for `K₅(8, 4) ≥ 25`

Checked by the kernel in chunks (one per number of codewords with one agreement).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL6

open LeapsInBounds.CoveringCode QaryCoveringGame

theorem chunk_6_12 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 12 = true := by decide +kernel
theorem chunk_6_13 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 13 = true := by decide +kernel
theorem chunk_6_14 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 14 = true := by decide +kernel
theorem chunk_6_15 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 15 = true := by decide +kernel
theorem chunk_6_16 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 16 = true := by decide +kernel
theorem chunk_6_17 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 17 = true := by decide +kernel
theorem chunk_6_18 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 18 = true := by decide +kernel
theorem chunk_6_19 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 19 = true := by decide +kernel
theorem chunk_6_20 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 20 = true := by decide +kernel
theorem chunk_6_21 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 21 = true := by decide +kernel
theorem chunk_6_22 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 22 = true := by decide +kernel
theorem chunk_6_23 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 23 = true := by decide +kernel
theorem chunk_6_24 : QaryCoveringGameFast.chunk0 QaryCoveringGameQ5N8TTable.table 24 5 6 24 = true := by decide +kernel
public theorem layer_6 : QaryCoveringGameFast.verifyLayer0 QaryCoveringGameQ5N8TTable.table 24 5 6 = true := by
  unfold QaryCoveringGameFast.verifyLayer0
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_0
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_1
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_2
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_3
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_4
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_5
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_6
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_7
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_8
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_9
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_10
  · exact QaryCoveringGameQ5N8TL6A.chunk_6_11
  · exact chunk_6_12
  · exact chunk_6_13
  · exact chunk_6_14
  · exact chunk_6_15
  · exact chunk_6_16
  · exact chunk_6_17
  · exact chunk_6_18
  · exact chunk_6_19
  · exact chunk_6_20
  · exact chunk_6_21
  · exact chunk_6_22
  · exact chunk_6_23
  · exact chunk_6_24

end LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL6
