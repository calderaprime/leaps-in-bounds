module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1Table
public import LeapsInBounds.Proofs.QaryCoveringGameChain
import Mathlib.Tactic

/-!
# Last layer (6) of table t1 for QaryCoveringGameQ4N7

In the last column only codewords with three agreements matter, so the declared states of the
minimum-class-size table also pass the plain check, which is cheaper (`QaryCoveringGameChain.chunk_of_zero`).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L6

open LeapsInBounds.CoveringCode QaryCoveringGame QaryCoveringGameChain

theorem chunk_6_0 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 0 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_1 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 1 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_2 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 2 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_3 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 3 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_4 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 4 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_5 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 5 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_6 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 6 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_7 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 7 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_8 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 8 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_9 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 9 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_10 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 10 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_11 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 11 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_12 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 12 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_13 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 13 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_14 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 14 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_15 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 15 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_16 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 16 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_17 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 17 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

theorem chunk_6_18 : chunk QaryCoveringGameQ4N7T1Table.table 18 4 4 6 18 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem layer_6 : verifyLayer QaryCoveringGameQ4N7T1Table.table 18 4 4 6 = true := by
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

end LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L6
