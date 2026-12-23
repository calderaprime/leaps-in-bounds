module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (12, 7)`, part 2
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_12_7_15 : ¬ Reg G 12 7 15 := by
  intro h
  have hm : moore 12 7 = 23384605 := by decide +kernel
  have n : Fintype.card V = 23384590 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-61758938652, -61749060277), (-48410606328, -48378730721), (-27717482875, -27666954576), (-2479263891, -2424316170), (23438765699, 23482768204), (45834287365, 45858865786), (60981836934, 60988829504)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[49969689127296, 762162391, 2707], [-22109077867, 1636209700, -1970], [-31020741514, -71921544, 2707], [-21105330457, 4828935, -1236], [-32464469802, -362598, 1857], [-18784140677, 28490, -4], [-37133872731, -2335, -706]], 11685963⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-49969688569456, -762158518, 1035], [22109048785, -1636203146, 457], [31020762721, 71920763, -2141], [21105326118, -4828985, 1035], [32464470494, 362590, -1804], [18784140537, -28491, -8], [37133872760, 2336, 709]], -11685962⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
