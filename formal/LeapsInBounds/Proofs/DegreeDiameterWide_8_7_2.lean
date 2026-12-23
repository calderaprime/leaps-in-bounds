module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (8, 7)`, part 2
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_8_7_13 : ¬ Reg G 8 7 13 := by
  intro h
  have hm : moore 8 7 = 1098057 := by decide +kernel
  have n : Fintype.card V = 1098044 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-4941080742, -4937601839), (-3902958076, -3891951279), (-2267527911, -2250463765), (-251667176, -233444949), (1830810646, 1845218648), (3636064095, 3644047422), (4859146812, 4861408114)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨1000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[498831303086, 43545547, 1213], [-856804613, 97606768, -1057], [-1195082492, -6617964, 1213], [-818477592, 691806, -691], [-1250575803, -81199, 829], [-728988163, 9887, -6], [-1431216495, -1274, -639]], 547949⟩
    (by decide +kernel)
  have b2 := H ⟨1000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-498831066287, -43544971, 539], [856790187, -97599660, 641], [1195101728, 6616760, -1088], [818474029, -691763, 603], [1250576353, 81216, -806], [728988127, -9904, 0], [1431216480, 1276, 641]], -547948⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
