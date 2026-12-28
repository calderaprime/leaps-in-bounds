module

public import LeapsInBounds.Proofs.QaryCoveringGreedy
public import LeapsInBounds.Proofs.QaryCoveringPropagation
public import LeapsInBounds.Proofs.QaryCoveringShellLPQ2N20
public import LeapsInBounds.Proofs.TernaryCoveringBlassLitsyn

/-!
# Lower bounds moved between covering-code constants

Each theorem applies the elementary inequalities of `QaryCoveringPropagation` (deleting or prefixing
a coordinate, enlarging the radius or the alphabet) and `QaryCoveringGreedy.lowerBound_append`
(in this pull request: `K_q(n₁ + n₂, R₁ + R₂ + 1) ≥ min(K_q(n₁, R₁), K_q(n₂, R₂))`) to lower bounds
certified by other modules; the source theorem is named in each proof.
Written for the Leaps in Bounds registry by AI agents (Claude).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.QaryCoveringPropagationTable

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringPropagation

/-- `K_2(19, 1) ≥ 26228`. -/
theorem lower_2_19_1 : LowerBound 2 19 1 26228 :=
  lowerBound_mono (lowerBound_of_succ_length (by norm_num) LeapsInBounds.Proofs.QaryCoveringShellLPQ2N20.lower_2_20_1) (by norm_num)

/-- `K_3(14, 7) ≥ 9`. -/
theorem lower_3_14_7 : LowerBound 3 14 7 9 :=
  lowerBound_mono (LeapsInBounds.Proofs.QaryCoveringGreedy.lowerBound_append (lowerBound_mono LeapsInBounds.Proofs.TernaryCoveringBlassLitsyn.lower_7_3 (by norm_num)) (lowerBound_mono LeapsInBounds.Proofs.TernaryCoveringBlassLitsyn.lower_7_3 (by norm_num)) : LowerBound 3 14 7 9) (by norm_num)

end LeapsInBounds.Proofs.QaryCoveringPropagationTable
