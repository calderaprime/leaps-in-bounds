module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1Table
public import LeapsInBounds.Proofs.QaryCoveringGameChain
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L8A
import Mathlib.Tactic

/-!
# Last layer (8) of table t1 for QaryCoveringGameQ5N9

In the last column only codewords with three agreements matter, so the declared states of the
minimum-class-size table also pass the plain check, which is cheaper (`QaryCoveringGameChain.chunk_of_zero`).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L8

open LeapsInBounds.CoveringCode QaryCoveringGame QaryCoveringGameChain

theorem chunk_8_10 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 10 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_8_11 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 11 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_8_12 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 12 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_8_13 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 13 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_8_14 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 14 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_8_15 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 15 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_8_16 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 16 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_8_17 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 17 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_8_18 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 18 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem layer_8 : verifyLayer QaryCoveringGameQ5N9T1Table.table 18 5 3 8 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_0
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_1
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_2
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_3
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_4
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_5
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_6
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_7
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_8
  · exact QaryCoveringGameQ5N9T1L8A.chunk_8_9
  · exact chunk_8_10
  · exact chunk_8_11
  · exact chunk_8_12
  · exact chunk_8_13
  · exact chunk_8_14
  · exact chunk_8_15
  · exact chunk_8_16
  · exact chunk_8_17
  · exact chunk_8_18

end LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L8
