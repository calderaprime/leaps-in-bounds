module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (8, 7)`, part 4
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_8_7_15 : ¬ Reg G 8 7 15 := by
  intro h
  have hm : moore 8 7 = 1098057 := by decide +kernel
  have n : Fintype.card V = 1098042 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-4941346445, -4937332302), (-3903801344, -3891101079), (-2268839036, -2249149428), (-253070316, -232044465), (1829699512, 1846324250), (3635447799, 3644659370), (4858972142, 4861581341)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[49883147947223, 4358791301, 0, -1], [-85660413693, 9762684853, -272558, 0], [-119500726029, -660553666, 1, -7770], [-81844283677, 69622822, -187238, -2704], [-125056333335, -7976950, -26455, -849], [-72898530838, 1027772, -107514, -245], [-143121723852, -121121, -170227, -42], [0, 0, -33447, 0], [0, 0, -10389, 0]], 547948⟩
    (by decide +kernel)
  have b2 := H ⟨10000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-4988310785343, -435416259, -8070], [8567912679, -975986487, 1004], [11951006523, 66170992, -15662], [8184755166, -6917522, 743], [12505749045, 812145, -13374], [7289880669, -99003, -5446], [14312177656, 12762, 1004], [0, 0, -1379], [0, 0, -576]], -547947⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
