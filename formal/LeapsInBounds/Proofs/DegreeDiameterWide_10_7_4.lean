module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (10, 7)`, part 4
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_10_7_15 : ¬ Reg G 10 7 15 := by
  intro h
  have hm : moore 10 7 = 5978711 := by decide +kernel
  have n : Fintype.card V = 5978696 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-5592697583, -5590858946), (-4397420492, -4391534455), (-2532930951, -2523685349), (-249136284, -239158855), (2102024926, 2109971176), (4136435010, 4140857902), (5513439015, 5514694886)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[49944793648568, 1658325508, 15028], [-40345853224, 3619426509, -11613], [-56479727921, -193039667, 15028], [-38524296525, 15785202, -7400], [-59105882604, -1445735, 10257], [-34297055534, 138182, -39], [-67620871900, -13845, -5224]], 2986474⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-49944790479757, -1658299872, 6057], [40345663647, -3619373512, 3792], [56479909144, 193031789, -11959], [38524262198, -15785308, 6057], [59105888276, 1445558, -9890], [34297054642, -138194, -55], [67620872056, 13856, 5247]], -2986473⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
