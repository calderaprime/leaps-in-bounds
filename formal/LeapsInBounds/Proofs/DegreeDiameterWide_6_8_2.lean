module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
public import LeapsInBounds.Proofs.RegularWindowThreeFast

/-!
# Window certificates for `(d, k) = (6, 8)`, part 2
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_6_8_12 : ¬ Reg G 6 8 12 :=
  no_reg_of_cert3F 1000000000
    [(-4243411304, -4240396919), (-3554766882, -3545025726), (-2439069082, -2423263586), (-1005348395, -987015652), (573339804, 590054452), (2092933911, 2104962419), (3352112520, 3358410390), (4182377029, 4184107021)]
    ⟨10000000000000, [2, 1, 2, 1, 2, 1, 2, 1],
      [[14989261028407, 695775030, 13963], [-14204121951, 1639699768, 12067], [-10504335264, -152527223, -11581], [-14546341006, 22105269, 13963], [-10037625193, -3602691, -10956], [-15220311557, 622059, 9741], [-8947380454, -107669, -19], [-17429579470, 19799, -16346]], 878444⟩
    ⟨1000000000000, [-2, -1, -2, -1, -2, -1, -2, -1],
      [[-1498925625918, -69579233, 1628], [1420377137, -163981741, -2379], [1050485498, 15256163, 1628], [1454623065, -2210997, -1881], [1003765133, 360703, 1244], [1522031040, -62257, -1031], [894738122, 10746, 24], [1742957868, -1980, 1628]], -878443⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow
