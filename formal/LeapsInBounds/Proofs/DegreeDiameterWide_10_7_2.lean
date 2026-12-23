module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (10, 7)`, part 2
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_10_7_13 : ¬ Reg G 10 7 13 := by
  intro h
  have hm : moore 10 7 = 5978711 := by decide +kernel
  have n : Fintype.card V = 5978698 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-5592575358, -5590981874), (-4397028762, -4391927537), (-2532314920, -2524302079), (-248470877, -239823786), (2102555229, 2109441970), (4136730312, 4140563483), (5513522888, 5514611309)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[49944793077630, 1658317224, 15111], [-40345805694, 3619409313, -11670], [-56479800401, -193037781, 15111], [-38524276842, 15785282, -7402], [-59105903278, -1445766, 10258], [-34297055584, 138198, -39], [-67620861393, -13848, -5225]], 2986475⟩
    (by decide +kernel)
  have b2 := H ⟨10000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-4994479052303, -165829680, 595], [4034564446, -361936880, 296], [5647993589, 19303173, -1164], [3852424810, -1578542, 595], [5910590860, 144564, -985], [3429705458, -13821, -7], [6762086159, 1386, 525]], -2986474⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
