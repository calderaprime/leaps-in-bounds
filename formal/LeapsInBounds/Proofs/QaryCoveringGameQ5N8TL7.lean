module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N8TTable
public import LeapsInBounds.Proofs.QaryCoveringGameFastLast
import Mathlib.Tactic

/-!
# Layer 7 (the last column) of the table for `K₅(8, 4) ≥ 25`

In the last column every next state is declared, so a declared state only needs fewer than five
codewords with three agreements (`QaryCoveringGameFastLast.lastOK`, `verifyLayer0_last`).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL7

open LeapsInBounds.CoveringCode QaryCoveringGame

public theorem last : QaryCoveringGameFastLast.lastOK QaryCoveringGameQ5N8TTable.table 24 5 8 = true := by
  decide +kernel

public theorem layer_7 : QaryCoveringGameFast.verifyLayer0 QaryCoveringGameQ5N8TTable.table 24 5 7 = true :=
  QaryCoveringGameFastLast.verifyLayer0_last (n := 8) (by norm_num) last

end LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL7
