module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGame
import Mathlib.Tactic

/-!
# `K₄(8, 4) ≥ 12` by the partition-matrix game

A table of winning states for `QaryCoveringGame.lowerBound_game` (`q = 4`, `n = 8`, `M = 11` codewords,
radius `n - 4`), computed outside Lean and checked by the kernel in chunks (one per layer and
number of codewords with one agreement). Game of W. Haas, I. Halupczok and J.-C. Schlage-Puchta
(2009).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameQ4N8

open LeapsInBounds.CoveringCode QaryCoveringGame

/-- Winning states for `q = 4`, `n = 8`, `M = 11`. -/
@[expose] public def table : ℕ :=
  0x100000000000000000000000000000000100300000000000000000000000000000100300700000000000000000000000000100300700f00000000000000000000000100300700f01f00000000000000000000100300700f01f03f00000000000000000100300700f01f03f07f00000000000000100300700f01f03f07f0ff00000000000100300700f01f03f07f0ff1ff00000000100300700f01f03f07f0ff1ff3ff00000100300700f01f03f07f0ff1ff3ff7ff00100300700f01f03f07f0ff1ff3ff7fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100300700f01f03f07f0ff1ff00000000100300700f01f03f07f0ff1ff3ff00000100300700f01f03f07f0ff1ff3ff7ff00100300700f01f03f07f0ff1ff3ff7fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff00000000000000000000000007f0ff1ff3ff00000000000700f01f03f07f0ff1ff3ff7ff00100300700f01f03f07f0ff1ff3ff7fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000f0ff00000000000000000000000303f1ff3ff7ff00000000000000703f07f0ff1ff3ff7fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000303f1ff00000000000000000000000707f3ff7fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100f00000000000000000000000000101f0fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000100f07f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001

theorem chunk_0_0 : chunk table 11 4 0 0 0 = true := by decide +kernel
theorem chunk_0_1 : chunk table 11 4 0 0 1 = true := by decide +kernel
theorem chunk_0_2 : chunk table 11 4 0 0 2 = true := by decide +kernel
theorem chunk_0_3 : chunk table 11 4 0 0 3 = true := by decide +kernel
theorem chunk_0_4 : chunk table 11 4 0 0 4 = true := by decide +kernel
theorem chunk_0_5 : chunk table 11 4 0 0 5 = true := by decide +kernel
theorem chunk_0_6 : chunk table 11 4 0 0 6 = true := by decide +kernel
theorem chunk_0_7 : chunk table 11 4 0 0 7 = true := by decide +kernel
theorem chunk_0_8 : chunk table 11 4 0 0 8 = true := by decide +kernel
theorem chunk_0_9 : chunk table 11 4 0 0 9 = true := by decide +kernel
theorem chunk_0_10 : chunk table 11 4 0 0 10 = true := by decide +kernel
theorem chunk_0_11 : chunk table 11 4 0 0 11 = true := by decide +kernel

theorem layer_0 : verifyLayer table 11 4 0 0 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_0_0
  · exact chunk_0_1
  · exact chunk_0_2
  · exact chunk_0_3
  · exact chunk_0_4
  · exact chunk_0_5
  · exact chunk_0_6
  · exact chunk_0_7
  · exact chunk_0_8
  · exact chunk_0_9
  · exact chunk_0_10
  · exact chunk_0_11

theorem chunk_1_0 : chunk table 11 4 0 1 0 = true := by decide +kernel
theorem chunk_1_1 : chunk table 11 4 0 1 1 = true := by decide +kernel
theorem chunk_1_2 : chunk table 11 4 0 1 2 = true := by decide +kernel
theorem chunk_1_3 : chunk table 11 4 0 1 3 = true := by decide +kernel
theorem chunk_1_4 : chunk table 11 4 0 1 4 = true := by decide +kernel
theorem chunk_1_5 : chunk table 11 4 0 1 5 = true := by decide +kernel
theorem chunk_1_6 : chunk table 11 4 0 1 6 = true := by decide +kernel
theorem chunk_1_7 : chunk table 11 4 0 1 7 = true := by decide +kernel
theorem chunk_1_8 : chunk table 11 4 0 1 8 = true := by decide +kernel
theorem chunk_1_9 : chunk table 11 4 0 1 9 = true := by decide +kernel
theorem chunk_1_10 : chunk table 11 4 0 1 10 = true := by decide +kernel
theorem chunk_1_11 : chunk table 11 4 0 1 11 = true := by decide +kernel

theorem layer_1 : verifyLayer table 11 4 0 1 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_1_0
  · exact chunk_1_1
  · exact chunk_1_2
  · exact chunk_1_3
  · exact chunk_1_4
  · exact chunk_1_5
  · exact chunk_1_6
  · exact chunk_1_7
  · exact chunk_1_8
  · exact chunk_1_9
  · exact chunk_1_10
  · exact chunk_1_11

theorem chunk_2_0 : chunk table 11 4 0 2 0 = true := by decide +kernel
theorem chunk_2_1 : chunk table 11 4 0 2 1 = true := by decide +kernel
theorem chunk_2_2 : chunk table 11 4 0 2 2 = true := by decide +kernel
theorem chunk_2_3 : chunk table 11 4 0 2 3 = true := by decide +kernel
theorem chunk_2_4 : chunk table 11 4 0 2 4 = true := by decide +kernel
theorem chunk_2_5 : chunk table 11 4 0 2 5 = true := by decide +kernel
theorem chunk_2_6 : chunk table 11 4 0 2 6 = true := by decide +kernel
theorem chunk_2_7 : chunk table 11 4 0 2 7 = true := by decide +kernel
theorem chunk_2_8 : chunk table 11 4 0 2 8 = true := by decide +kernel
theorem chunk_2_9 : chunk table 11 4 0 2 9 = true := by decide +kernel
theorem chunk_2_10 : chunk table 11 4 0 2 10 = true := by decide +kernel
theorem chunk_2_11 : chunk table 11 4 0 2 11 = true := by decide +kernel

theorem layer_2 : verifyLayer table 11 4 0 2 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_2_0
  · exact chunk_2_1
  · exact chunk_2_2
  · exact chunk_2_3
  · exact chunk_2_4
  · exact chunk_2_5
  · exact chunk_2_6
  · exact chunk_2_7
  · exact chunk_2_8
  · exact chunk_2_9
  · exact chunk_2_10
  · exact chunk_2_11

theorem chunk_3_0 : chunk table 11 4 0 3 0 = true := by decide +kernel
theorem chunk_3_1 : chunk table 11 4 0 3 1 = true := by decide +kernel
theorem chunk_3_2 : chunk table 11 4 0 3 2 = true := by decide +kernel
theorem chunk_3_3 : chunk table 11 4 0 3 3 = true := by decide +kernel
theorem chunk_3_4 : chunk table 11 4 0 3 4 = true := by decide +kernel
theorem chunk_3_5 : chunk table 11 4 0 3 5 = true := by decide +kernel
theorem chunk_3_6 : chunk table 11 4 0 3 6 = true := by decide +kernel
theorem chunk_3_7 : chunk table 11 4 0 3 7 = true := by decide +kernel
theorem chunk_3_8 : chunk table 11 4 0 3 8 = true := by decide +kernel
theorem chunk_3_9 : chunk table 11 4 0 3 9 = true := by decide +kernel
theorem chunk_3_10 : chunk table 11 4 0 3 10 = true := by decide +kernel
theorem chunk_3_11 : chunk table 11 4 0 3 11 = true := by decide +kernel

theorem layer_3 : verifyLayer table 11 4 0 3 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_3_0
  · exact chunk_3_1
  · exact chunk_3_2
  · exact chunk_3_3
  · exact chunk_3_4
  · exact chunk_3_5
  · exact chunk_3_6
  · exact chunk_3_7
  · exact chunk_3_8
  · exact chunk_3_9
  · exact chunk_3_10
  · exact chunk_3_11

theorem chunk_4_0 : chunk table 11 4 0 4 0 = true := by decide +kernel
theorem chunk_4_1 : chunk table 11 4 0 4 1 = true := by decide +kernel
theorem chunk_4_2 : chunk table 11 4 0 4 2 = true := by decide +kernel
theorem chunk_4_3 : chunk table 11 4 0 4 3 = true := by decide +kernel
theorem chunk_4_4 : chunk table 11 4 0 4 4 = true := by decide +kernel
theorem chunk_4_5 : chunk table 11 4 0 4 5 = true := by decide +kernel
theorem chunk_4_6 : chunk table 11 4 0 4 6 = true := by decide +kernel
theorem chunk_4_7 : chunk table 11 4 0 4 7 = true := by decide +kernel
theorem chunk_4_8 : chunk table 11 4 0 4 8 = true := by decide +kernel
theorem chunk_4_9 : chunk table 11 4 0 4 9 = true := by decide +kernel
theorem chunk_4_10 : chunk table 11 4 0 4 10 = true := by decide +kernel
theorem chunk_4_11 : chunk table 11 4 0 4 11 = true := by decide +kernel

theorem layer_4 : verifyLayer table 11 4 0 4 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_4_0
  · exact chunk_4_1
  · exact chunk_4_2
  · exact chunk_4_3
  · exact chunk_4_4
  · exact chunk_4_5
  · exact chunk_4_6
  · exact chunk_4_7
  · exact chunk_4_8
  · exact chunk_4_9
  · exact chunk_4_10
  · exact chunk_4_11

theorem chunk_5_0 : chunk table 11 4 0 5 0 = true := by decide +kernel
theorem chunk_5_1 : chunk table 11 4 0 5 1 = true := by decide +kernel
theorem chunk_5_2 : chunk table 11 4 0 5 2 = true := by decide +kernel
theorem chunk_5_3 : chunk table 11 4 0 5 3 = true := by decide +kernel
theorem chunk_5_4 : chunk table 11 4 0 5 4 = true := by decide +kernel
theorem chunk_5_5 : chunk table 11 4 0 5 5 = true := by decide +kernel
theorem chunk_5_6 : chunk table 11 4 0 5 6 = true := by decide +kernel
theorem chunk_5_7 : chunk table 11 4 0 5 7 = true := by decide +kernel
theorem chunk_5_8 : chunk table 11 4 0 5 8 = true := by decide +kernel
theorem chunk_5_9 : chunk table 11 4 0 5 9 = true := by decide +kernel
theorem chunk_5_10 : chunk table 11 4 0 5 10 = true := by decide +kernel
theorem chunk_5_11 : chunk table 11 4 0 5 11 = true := by decide +kernel

theorem layer_5 : verifyLayer table 11 4 0 5 = true := by
  rw [verifyLayer_eq_chunks]
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  interval_cases b
  · exact chunk_5_0
  · exact chunk_5_1
  · exact chunk_5_2
  · exact chunk_5_3
  · exact chunk_5_4
  · exact chunk_5_5
  · exact chunk_5_6
  · exact chunk_5_7
  · exact chunk_5_8
  · exact chunk_5_9
  · exact chunk_5_10
  · exact chunk_5_11

theorem chunk_6_0 : chunk table 11 4 0 6 0 = true := by decide +kernel
theorem chunk_6_1 : chunk table 11 4 0 6 1 = true := by decide +kernel
theorem chunk_6_2 : chunk table 11 4 0 6 2 = true := by decide +kernel
theorem chunk_6_3 : chunk table 11 4 0 6 3 = true := by decide +kernel
theorem chunk_6_4 : chunk table 11 4 0 6 4 = true := by decide +kernel
theorem chunk_6_5 : chunk table 11 4 0 6 5 = true := by decide +kernel
theorem chunk_6_6 : chunk table 11 4 0 6 6 = true := by decide +kernel
theorem chunk_6_7 : chunk table 11 4 0 6 7 = true := by decide +kernel
theorem chunk_6_8 : chunk table 11 4 0 6 8 = true := by decide +kernel
theorem chunk_6_9 : chunk table 11 4 0 6 9 = true := by decide +kernel
theorem chunk_6_10 : chunk table 11 4 0 6 10 = true := by decide +kernel
theorem chunk_6_11 : chunk table 11 4 0 6 11 = true := by decide +kernel

theorem layer_6 : verifyLayer table 11 4 0 6 = true := by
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

theorem chunk_7_0 : chunk table 11 4 0 7 0 = true := by decide +kernel
theorem chunk_7_1 : chunk table 11 4 0 7 1 = true := by decide +kernel
theorem chunk_7_2 : chunk table 11 4 0 7 2 = true := by decide +kernel
theorem chunk_7_3 : chunk table 11 4 0 7 3 = true := by decide +kernel
theorem chunk_7_4 : chunk table 11 4 0 7 4 = true := by decide +kernel
theorem chunk_7_5 : chunk table 11 4 0 7 5 = true := by decide +kernel
theorem chunk_7_6 : chunk table 11 4 0 7 6 = true := by decide +kernel
theorem chunk_7_7 : chunk table 11 4 0 7 7 = true := by decide +kernel
theorem chunk_7_8 : chunk table 11 4 0 7 8 = true := by decide +kernel
theorem chunk_7_9 : chunk table 11 4 0 7 9 = true := by decide +kernel
theorem chunk_7_10 : chunk table 11 4 0 7 10 = true := by decide +kernel
theorem chunk_7_11 : chunk table 11 4 0 7 11 = true := by decide +kernel

theorem layer_7 : verifyLayer table 11 4 0 7 = true := by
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

public theorem verify_table : verify table 11 4 8 0 = true := by
  rw [verify_eq_layers]
  simp only [List.all_eq_true, List.mem_range]
  intro d hd
  interval_cases d
  · exact layer_0
  · exact layer_1
  · exact layer_2
  · exact layer_3
  · exact layer_4
  · exact layer_5
  · exact layer_6
  · exact layer_7

public theorem start : inG table 11 0 (11, 0, 0, 0) = true := by decide +kernel

/-- `K₄(8, 4) ≥ 12`. -/
public theorem lower : LowerBound 4 8 4 12 :=
  lowerBound_game rfl (by norm_num) verify_table start

end LeapsInBounds.Proofs.QaryCoveringGameQ4N8
