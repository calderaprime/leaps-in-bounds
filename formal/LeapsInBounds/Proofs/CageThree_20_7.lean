module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowThree
public import LeapsInBounds.Proofs.CageRange_20_7
import Mathlib.Tactic

/-!
# `n(20, 7) ≥ M(20, 3) + 9 = 7630`

`CageRange_20_7` proves `n(20, 7) ≥ M(20, 3) + 8`. The orders `M(20, 3) + e`, `8 ≤ e < 9`, are excluded
by window certificates with a fourth column (Theorem CW3, `CageWindowThree`).
-/

public section

set_option maxHeartbeats 2000000
-- one declaration at a time: the kernel checks are large, and run in parallel they need too much memory
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageThree

open LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_excess_20_3_8 : ¬ Excess G 20 3 8 :=
  no_excess_of_cert3 10000000
    [(-65473069, -63296083), (-7066715, -2879202), (58352270, 60362799)]
    ⟨⟨100000000000000, [0, 1, 0],
      [[47741580345379, 0, 0, 0], [-1282397805093, 68338133624, 1522259, -5009397], [-2582047765551, -946095443, -137797117, 0], [33246261375, 809871778, 4302771, -282006]], 3650⟩,
    4302771, 0, [0, 0, 0], [],
    []⟩
    ⟨⟨1000000000000000, [0, -1, 0],
      [[-477414526211204, 0, 0, 0], [12824211081740, -682905909811, 17809065, 0], [25820743107189, 9830023932, 1411511260, -21065461], [-332312501897, -7744055873, -18389102, -16825210]], -3649⟩,
    1411511260, 0, [0, 0, 0], [],
    []⟩
    (by decide +kernel)

/-- `n(20, 7) ≥ M(20, 3) + 9 = 7630`. -/
theorem lower_20_7 : Cage.LowerBound 20 7 7630 := by
  refine lower_of_prior 20 3 8 9 7629 7630 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_20_7 fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact no_excess_20_3_8 h

end LeapsInBounds.Proofs.CageThree
