module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (10, 7)`, part 6
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_10_7_17 : ¬ Reg G 10 7 17 :=
  no_reg_of_cert2 1000000000
    [(-5592819758, -5590735967), (-4397812128, -4391141274), (-2533546937, -2523068566), (-249801728, -238493954), (2101494543, 2110500306), (4136139643, 4141152258), (5513355120, 5514778441)]
    ⟨100000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[49944794356580, 1658334758, 14950], [-40345905700, 3619446031, -11569], [-56479644543, -193041774, 14950], [-38524317601, 15785110, -7399], [-59105861973, -1445704, 10256], [-34297055473, 138164, -38], [-67620882415, -13843, -5224]], 2986473⟩
    ⟨1000000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-499447905526215, -16583037822, 54515, -471], [403456191651, -36193645992, 7379, -2317], [564799002098, 1930322044, -108213, 20], [385242619073, -157850499, 54515, 20], [591058718554, 14457434, -96908, -41], [342970538335, -1382235, -948, 20], [676208828451, 138418, 52634, 2]], -2986472⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
