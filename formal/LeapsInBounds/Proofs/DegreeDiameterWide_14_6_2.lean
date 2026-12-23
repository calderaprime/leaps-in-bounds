module

public import LeapsInBounds.Proofs.RegularWindowSmall

/-!
# Window certificates for `(d, k) = (14, 6)`, part 2
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_14_6_13 : ¬ DefE G 14 6 13 :=
  no_defE_of_cert 1000000000
    [(-6564901879, -6562253134), (-4699686088, -4691554203), (-1891351232, -1879577699), (1343582873, 1354581244), (4340105066, 4346810344), (6451123705, 6453121003)]
    ⟨10000000000000, [1, 0, 1, 0, 1, 0],
      [[4995178486331, 143354120, 1201], [-6789522007, 304302923, 1951], [-4610903002, -11375563, -915], [-7105101141, 647859, 1951], [-4103008966, -41038, 19], [-8125954624, 2764, -629]], 2813256⟩
    ⟨10000000000000, [-1, 0, -1, 0, -1, 0],
      [[-4995178177619, -143356249, 1281], [6789508282, -304307208, -3032], [4610912325, 11376017, 1281], [7105098864, -647813, -2054], [4103009113, 41033, 4], [8125954635, -2764, 625]], -2813255⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
