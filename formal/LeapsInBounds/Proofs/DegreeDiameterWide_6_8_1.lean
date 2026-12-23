module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (6, 8)`, part 1
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_6_8_11 : ¬ Reg G 6 8 11 := by
  intro h
  have hm : moore 6 8 = 585937 := by decide +kernel
  have n : Fintype.card V = 585926 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-4243286758, -4240523586), (-3554362988, -3545433663), (-2438411724, -2423923486), (-1004584230, -987779366), (574037617, 589359267), (2093436640, 2104462718), (3352375933, 3358148965), (4182449419, 4184035243)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000, [0, 1, 0, 1, 0, 1, 1, -1],
      [[52929091872148, -14518252011, 61108], [425277087339, -14963498802, 61107], [-1355284779900, 3532808564, 61110], [-1492502144477, 761246160, -852745], [-996065543356, 331313802, -679344], [-381215749299, 39176175, -878063], [-99535942648, -3360919, -365418], [133638345101, -3485751, -168526], [0, 0, -78736], [0, 0, -50789], [0, -8773, -2661], [0, 0, -2733]], 310043⟩
    (by decide +kernel)
  have b2 := H ⟨100000000000000, [0, -1, 0, -1, 0, -1, -1, 1],
      [[-52929069724787, 14516665530, -1598763], [-425259642892, 14961489995, -384474], [1355290006701, -3535840790, -925305], [1492503609643, -764701437, -46938], [996065997110, -334984103, -198560], [381215806128, -42882166, 0], [99535932926, -345209, -29523], [-133638351795, 0, -124468], [0, 0, 0], [0, -705843, 0], [0, 0, -5277], [0, 0, -1125]], -310042⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
