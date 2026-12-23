module

public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo

/-!
# Window certificates for `(d, k) = (3, 8)`, part 1
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_defE_3_8_0 : ¬ DefE G 3 8 0 :=
  no_defE_of_cert 1000000000
    [(-2712567965, -2712567960), (-2313676313, -2313676308), (-1618933552, -1618933547), (-704100727, -704100722), (311433263, 311433268), (1291740423, 1291740428), (2104879310, 2104879315), (2641225543, 2641225548)]
    ⟨1000000, [0, 0, 0, 0, 0, 0, 1, 0],
      [[130065, -615, 0], [89203, 1212, 0], [26077, 1295, 0], [-20028, 650, 0], [-36988, 61, 0], [-31785, -186, 0], [-17828, -168, 0], [-5742, -65, 0]], 105⟩
    ⟨1000000, [0, 0, 0, 0, 0, 0, -1, 0],
      [[-129738, 615, 0], [-89203, -1212, 0], [-26077, -1295, 0], [20028, -650, 0], [36988, -61, 0], [31785, 186, 0], [17828, 168, 0], [5742, 65, 0]], -104⟩
    (by decide +kernel)

theorem no_defE_3_8_2 : ¬ DefE G 3 8 2 := by
  intro h
  have hm : moore 3 8 = 766 := by decide +kernel
  have n : Fintype.card V = 764 := by have := h.card; omega
  obtain ⟨N, total, H⟩ := cert_sum_small h (DW := 1000000000)
    (win := [(-2719629872, -2704980927), (-2335065447, -2291684114), (-1651184291, -1586465150), (-739772106, -668611932), (279802762, 342652868), (1269341913, 1313723782), (2093259115, 2116240235), (2638048614, 2644324549)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000, [1, 0, 0, 0, 0, 0, 0, 0],
      [[5654100, 132536, -5461], [-5242903, 32, 343], [4100241, -50124, 1792], [-3122511, 67018, -2646], [2001154, -53522, 2176], [-1335872, 42008, -1768], [627710, -21185, 905], [-366612, 13153, -567]], 44⟩
    (by decide +kernel)
  have b2 := H ⟨100000000, [-1, 0, 0, 0, 0, 0, 0, 0],
      [[-5649837, -133084, 4156], [5240511, 216, 474], [-4098960, 50059, -2268], [3121921, -67074, 2923], [-2000928, 53614, -2333], [1335819, -42091, 1846], [-627709, 21230, -936], [366624, -13185, 585]], -43⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

theorem no_reg_3_8_4 : ¬ Reg G 3 8 4 := by
  intro h
  have hm : moore 3 8 = 766 := by decide +kernel
  have n : Fintype.card V = 762 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 100000000)
    (win := [(-272624860, -269675896), (-235615248, -226874295), (-168369991, -155329083), (-77609271, -63286495), (24744722, 37374583), (124638220, 133542080), (208133823, 212737822), (263478874, 264735017)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000, [0, 0, 0, 0, 0, 0, 0, 1],
      [[9272372, 26450, -268], [8217876, -24822, 326], [6294697, -40538, 502], [4282353, -37182, 502], [2586341, -26450, 394], [1352656, -15276, 229], [571539, -6860, 91], [156946, -1951, 21]], 68⟩
    (by decide +kernel)
  have b2 := H ⟨100000000, [0, 0, 0, 0, 0, 0, 0, -1],
      [[-9266768, -26648, 0], [-8217629, 24787, -303], [-6295058, 40579, -527], [-4281182, 37223, -628], [-2586131, 26476, -398], [-1352904, 15294, -205], [-571423, 6872, -117], [-156845, 1955, -41]], -67⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow
