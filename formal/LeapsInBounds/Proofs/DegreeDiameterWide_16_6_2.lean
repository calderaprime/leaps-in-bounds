module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (16, 6)`, part 2
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_16_6_11 : ¬ DefE G 16 6 11 :=
  no_defE_of_cert 1000000000
    [(-7045196857, -7043644902), (-5029724916, -5024938131), (-2007600932, -2000633503), (1463576518, 1470113940), (4673532808, 4677530414), (6932896390, 6934089171)]
    ⟨100000000000000, [1, 0, 1, 0, 1, 0],
      [[49966268575285, 879938312, 3160], [-47540878299, 1852684418, 7045], [-32245868252, -60249195, -3298], [-49752676209, 2978973, 7045], [-28689794956, -163892, 53], [-56895335461, 9567, -1867]], 6505010⟩
    ⟨100000000000000, [-1, 0, -1, 0, -1, 0],
      [[-49966267634331, -879941439, 4431], [47540839683, -1852692333, -10714], [32245889131, 60249961, 4431], [49752671286, -2978893, -7343], [28689795369, 163883, 10], [56895335444, -9566, 1856]], -6505009⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
