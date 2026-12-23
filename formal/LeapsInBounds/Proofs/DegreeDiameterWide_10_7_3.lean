module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (10, 7)`, part 3
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_10_7_14 : ¬ Reg G 10 7 14 := by
  intro h
  have hm : moore 10 7 = 5978711 := by decide +kernel
  have n : Fintype.card V = 5978697 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-5592636476, -5590920416), (-4397224639, -4391731008), (-2532622941, -2523993721), (-248803575, -239491317), (2102290088, 2109706583), (4136582669, 4140710700), (5513480954, 5514653100)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨10000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[4994479219738959, 165827201410, 0], [-4034565247388, 361934502468, -2361128], [-5647982005002, -19306639242, 0], [-3852426802350, 1574952084, -2303582], [-5910589187651, -148326797, -530907], [-3429705574782, 10064456, -499956], [-6762086656460, -5142510, -490901], [0, 0, -40076], [0, -417505, 0], [0, 0, -7969], [0, 0, -1454]], 2986474⟩
    (by decide +kernel)
  have b2 := H ⟨10000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-4994479050251, -165829829, 600], [4034565361, -361937107, 338], [5647992263, 19303176, -1180], [3852425507, -1578536, 600], [5910589846, 144560, -987], [3429705461, -13820, -6], [6762086683, 1386, 525]], -2986473⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
