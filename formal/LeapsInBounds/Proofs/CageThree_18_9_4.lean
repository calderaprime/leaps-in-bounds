module

public import LeapsInBounds.Proofs.CageWindowThree
import Mathlib.Tactic

/-!
# Third-moment window certificates for cages, `(d, g) = (18, 9)`, part 4
-/

public section

set_option maxHeartbeats 2000000
-- one declaration at a time: the kernel checks are large, and run in parallel they need too much memory
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageThree

open LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_excess_18_4_14 : ¬ Excess G 18 4 14 :=
  no_excess_of_cert3 100000000
    [(-686004646, -680072765), (-300000001, -285253785), (213725770, 227625229), (652447537, 657532661)]
    ⟨⟨10000000000000000, [0, 0, 0, 1],
      [[1667661188900685, 0, 0, 0], [608573038135938, -439568548216, 210039020, 0], [138201636233564, -170254605427, 210039020, 0], [19263483338567, -25911207230, 89162899, 0], [1104289292929, 1162888850, -12065741, -234824]], 15647⟩,
    210039020, 0, [0, 0, 0, 0], [],
    []⟩
    ⟨⟨10000000000000000, [0, 0, 0, -1],
      [[-1667657789196933, 0, 0, 0], [-608577039143776, 442842513130, -731318422, -2970028], [-138199812404737, 173521843819, -312585666, -979396], [-19259699532251, 29168853839, -51177274, -150908], [-1101207121847, 2096567880, 0, 0]], -15646⟩,
    0, 0, [0, 0, 0, 0], [],
    []⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.CageThree
