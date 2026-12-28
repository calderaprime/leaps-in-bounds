module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T0L0
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T0L5
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T0L6
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L0
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L5
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1L6
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T0Table
public import LeapsInBounds.Proofs.QaryCoveringGameQ4N7T1Table
public import LeapsInBounds.Proofs.QaryCoveringGameChain
import Mathlib.Tactic

/-!
# `K₄(7, 3) ≥ 19` by the partition-matrix game

HHS Theorem 9 with the chain `0 < 4` (`QaryCoveringGameChain.lowerBound_game_chain`); the tables are checked in the `T0L*` / `T1L*` modules. This equals the published bound of W. Haas, I. Halupczok and J.-C. Schlage-Puchta (2009).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ4N7

open LeapsInBounds.CoveringCode QaryCoveringGame

public theorem verify_t0 : verify QaryCoveringGameQ4N7T0Table.table 18 4 7 0 = true := by
  rw [verify_eq_layers]
  simp only [List.all_eq_true, List.mem_range]
  intro d hd
  interval_cases d
  · exact QaryCoveringGameQ4N7T0L0.layer_0
  · exact QaryCoveringGameQ4N7T0L0.layer_1
  · exact QaryCoveringGameQ4N7T0L0.layer_2
  · exact QaryCoveringGameQ4N7T0L0.layer_3
  · exact QaryCoveringGameQ4N7T0L0.layer_4
  · exact QaryCoveringGameQ4N7T0L5.layer_5
  · exact QaryCoveringGameQ4N7T0L6.layer_6

public theorem verify_t1 : verify QaryCoveringGameQ4N7T1Table.table 18 4 7 4 = true := by
  rw [verify_eq_layers]
  simp only [List.all_eq_true, List.mem_range]
  intro d hd
  interval_cases d
  · exact QaryCoveringGameQ4N7T1L0.layer_0
  · exact QaryCoveringGameQ4N7T1L0.layer_1
  · exact QaryCoveringGameQ4N7T1L0.layer_2
  · exact QaryCoveringGameQ4N7T1L0.layer_3
  · exact QaryCoveringGameQ4N7T1L0.layer_4
  · exact QaryCoveringGameQ4N7T1L5.layer_5
  · exact QaryCoveringGameQ4N7T1L6.layer_6

public theorem start_t1 : inG QaryCoveringGameQ4N7T1Table.table 18 0 (18, 0, 0, 0) = true := by decide +kernel

public theorem first_t0 : ∀ s < 4, inG QaryCoveringGameQ4N7T0Table.table 18 1 (18 - s, s, 0, 0) = true := by decide +kernel

/-- `K₄(7, 3) ≥ 19`. -/
public theorem lower : LowerBound 4 7 3 19 :=
  QaryCoveringGameChain.lowerBound_game_chain rfl (by norm_num) verify_t0 verify_t1 start_t1 first_t0

end LeapsInBounds.Proofs.QaryCoveringGameQ4N7
