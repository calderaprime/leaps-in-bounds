module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1Table
public import LeapsInBounds.Proofs.QaryCoveringGameChain
import Mathlib.Tactic

/-!
# Last layer (8) of table t1 for QaryCoveringGameQ5N9

In the last column only codewords with three agreements matter, so the declared states of the
minimum-class-size table also pass the plain check, which is cheaper (`QaryCoveringGameChain.chunk_of_zero`).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L8A

open LeapsInBounds.CoveringCode QaryCoveringGame QaryCoveringGameChain

public theorem chunk_8_0 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 0 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_1 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 1 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_2 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 2 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_3 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 3 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_4 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 4 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_5 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 5 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_6 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 6 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_7 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 7 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_8 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 8 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

public theorem chunk_8_9 : chunk QaryCoveringGameQ5N9T1Table.table 18 5 3 8 9 = true :=
  chunk_of_zero _ _ _ _ _ _ (by decide +kernel)

end LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L8A
