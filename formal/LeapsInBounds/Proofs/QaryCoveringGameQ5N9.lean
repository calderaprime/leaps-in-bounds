module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T0L0
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T0L7
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T0L8
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L0
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L7
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1L8
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T0Table
public import LeapsInBounds.Proofs.QaryCoveringGameQ5N9T1Table
public import LeapsInBounds.Proofs.QaryCoveringGameChain
import Mathlib.Tactic

/-!
# `K₅(9, 5) ≥ 19` by the partition-matrix game

HHS Theorem 9 with the chain `0 < 3` (`QaryCoveringGameChain.lowerBound_game_chain`); the tables are checked in the `T0L*` / `T1L*` modules. This equals the published bound of W. Haas, I. Halupczok and J.-C. Schlage-Puchta (2009).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ5N9

open LeapsInBounds.CoveringCode QaryCoveringGame

public theorem verify_t0 : verify QaryCoveringGameQ5N9T0Table.table 18 5 9 0 = true := by
  rw [verify_eq_layers]
  simp only [List.all_eq_true, List.mem_range]
  intro d hd
  interval_cases d
  · exact QaryCoveringGameQ5N9T0L0.layer_0
  · exact QaryCoveringGameQ5N9T0L0.layer_1
  · exact QaryCoveringGameQ5N9T0L0.layer_2
  · exact QaryCoveringGameQ5N9T0L0.layer_3
  · exact QaryCoveringGameQ5N9T0L0.layer_4
  · exact QaryCoveringGameQ5N9T0L0.layer_5
  · exact QaryCoveringGameQ5N9T0L0.layer_6
  · exact QaryCoveringGameQ5N9T0L7.layer_7
  · exact QaryCoveringGameQ5N9T0L8.layer_8

public theorem verify_t1 : verify QaryCoveringGameQ5N9T1Table.table 18 5 9 3 = true := by
  rw [verify_eq_layers]
  simp only [List.all_eq_true, List.mem_range]
  intro d hd
  interval_cases d
  · exact QaryCoveringGameQ5N9T1L0.layer_0
  · exact QaryCoveringGameQ5N9T1L0.layer_1
  · exact QaryCoveringGameQ5N9T1L0.layer_2
  · exact QaryCoveringGameQ5N9T1L0.layer_3
  · exact QaryCoveringGameQ5N9T1L0.layer_4
  · exact QaryCoveringGameQ5N9T1L0.layer_5
  · exact QaryCoveringGameQ5N9T1L0.layer_6
  · exact QaryCoveringGameQ5N9T1L7.layer_7
  · exact QaryCoveringGameQ5N9T1L8.layer_8

public theorem start_t1 : inG QaryCoveringGameQ5N9T1Table.table 18 0 (18, 0, 0, 0) = true := by decide +kernel

public theorem first_t0 : ∀ s < 3, inG QaryCoveringGameQ5N9T0Table.table 18 1 (18 - s, s, 0, 0) = true := by decide +kernel

/-- `K₅(9, 5) ≥ 19`. -/
public theorem lower : LowerBound 5 9 5 19 :=
  QaryCoveringGameChain.lowerBound_game_chain rfl (by norm_num) verify_t0 verify_t1 start_t1 first_t0

end LeapsInBounds.Proofs.QaryCoveringGameQ5N9
