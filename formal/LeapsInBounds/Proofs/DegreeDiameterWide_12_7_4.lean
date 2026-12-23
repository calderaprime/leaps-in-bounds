module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (12, 7)`, part 4
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_12_7_17 : ¬ Reg G 12 7 17 := by
  intro h
  have hm : moore 12 7 = 23384605 := by decide +kernel
  have n : Fintype.card V = 23384588 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-61759596170, -61748400675), (-48412729289, -48376603586), (-27720850284, -27663584849), (-2482927772, -2420653658), (23435830472, 23485699996), (45832647390, 45860502940), (60981370286, 60989295199)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[49969689220111, 762163581, 2701], [-22109084360, 1636211920, -1966], [-31020731118, -71921748, 2701], [-21105333450, 4828919, -1236], [-32464466118, -362594, 1857], [-18784140670, 28489, -4], [-37133874148, -2335, -706]], 11685962⟩
    (by decide +kernel)
  have b2 := H ⟨1000000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-499696885642874, -7621588038, 10464], [221090515142, -16362036307, 5603], [310207579420, 719207651, -21762], [211053284268, -48289764, 10464], [324644668186, 3625840, -18080], [187841405385, -284901, -72], [371338741745, 23357, 7085]], -11685961⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
