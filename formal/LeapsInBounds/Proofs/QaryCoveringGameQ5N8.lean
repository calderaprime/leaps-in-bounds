module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL0
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL6
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N8TL7
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N8TTable
public import LeapsInBounds.Proofs.QaryCoveringGameFast
import Mathlib.Tactic

/-!
# `K₅(8, 4) ≥ 25` by the partition-matrix game

The table is checked with the cheaper check of `QaryCoveringGameFast` in the `TL*` modules (`lowerBound_game0`). This equals the published bound of W. Haas, I. Halupczok and J.-C. Schlage-Puchta (2009).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N8

open LeapsInBounds.CoveringCode QaryCoveringGame

public theorem verify_t : QaryCoveringGameFast.verify0 QaryCoveringGameQ5N8TTable.table 24 5 8 = true := by
  unfold QaryCoveringGameFast.verify0
  simp only [List.all_eq_true, List.mem_range]
  intro d hd
  interval_cases d
  · exact QaryCoveringGameQ5N8TL0.layer_0
  · exact QaryCoveringGameQ5N8TL0.layer_1
  · exact QaryCoveringGameQ5N8TL0.layer_2
  · exact QaryCoveringGameQ5N8TL0.layer_3
  · exact QaryCoveringGameQ5N8TL0.layer_4
  · exact QaryCoveringGameQ5N8TL0.layer_5
  · exact QaryCoveringGameQ5N8TL6.layer_6
  · exact QaryCoveringGameQ5N8TL7.layer_7

public theorem start : inG QaryCoveringGameQ5N8TTable.table 24 0 (24, 0, 0, 0) = true := by decide +kernel

/-- `K₅(8, 4) ≥ 25`. -/
public theorem lower : LowerBound 5 8 4 25 :=
  QaryCoveringGameFast.lowerBound_game0 rfl (by norm_num) verify_t start

end LeapsInBounds.Proofs.QaryCoveringGameQ5N8
