module

public import LeapsInBounds.Proofs.CageWindowThree
import Mathlib.Tactic

/-!
# Third-moment window certificates for cages, `(d, g) = (12, 7)`, part 1
-/

public section

set_option maxHeartbeats 2000000
-- one declaration at a time: the kernel checks are large, and run in parallel they need too much memory
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageThree

open LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_excess_12_3_5 : ¬ Excess G 12 3 5 :=
  no_excess_of_cert3 10000000
    [(-50903485, -48535557), (-7206785, -2703038), (43606523, 45742343)]
    ⟨⟨10000000000000, [0, 1, 0],
      [[4615182427683, 0, 0, 0], [-217591413702, 20192131746, 2439317, -7643589], [-440336170254, -500924843, -118968435, 0], [9616695955, 382630179, 6508006, -716168]], 744⟩,
    6508006, 0, [0, 0, 0], [],
    []⟩
    ⟨⟨10000000000000, [0, -1, 0],
      [[-4615108001456, 0, 0, 0], [217597477183, -20161579511, 3008362, 0], [440343309556, 525100200, 124120453, -4222429], [-9615291866, -360390883, -1443041, -3148571]], -743⟩,
    124120453, 0, [0, 0, 0], [],
    []⟩
    (by decide +kernel)

theorem no_excess_12_3_6 : ¬ Excess G 12 3 6 :=
  no_excess_of_cert3 10000000
    [(-51121512, -48276580), (-7664915, -2254828), (43376339, 45941495)]
    ⟨⟨100000000000, [0, 0, 1],
      [[30875879646, 0, 0, 0], [11716467403, -105978501, 651512, 0], [2185467009, -26427679, 651512, 0], [49277323, 1591531, -87645, -9632]], 490⟩,
    651512, 0, [0, 0, 0], [],
    []⟩
    ⟨⟨10000000000000, [0, 0, -1],
      [[-3087280260864, 0, 0, 0], [-1172049859645, 10867678834, -176973863, -3806842], [-218192844768, 2898452951, -48912930, -1009795], [-4725367064, 94775118, 0, 0]], -489⟩,
    0, 0, [0, 0, 0], [],
    []⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.CageThree
