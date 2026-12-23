module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
public import LeapsInBounds.Proofs.RegularWindowThreeFast
public import LeapsInBounds.Proofs.DegreeDiameterWindow_15_7
import Mathlib.Tactic

/-!
# `N(15, 7) ≤ M(15, 7) - 32 = 121630934`

Every order from `M(15, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_15_7_26 : ¬ Reg G 15 7 26 := by
  intro h
  have hm : moore 15 7 = 121630966 := by decide +kernel
  have n : Fintype.card V = 121630940 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-69597121479, -69588986680), (-54389214560, -54362751451), (-30950085005, -30907731963), (-2485096084, -2438650984), (26670778846, 26708204085), (51827418943, 51848409269), (68829420803, 68835406260)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨100000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[49985263525324333, 297630415237, 320438, 0], [-10729419891968, 629029685614, -247354, 1], [-15086960905808, -21879023777, 320439, -530], [-10239845608645, 1158265481, -144945, -306], [-15789763838654, -68447406, 229808, -14], [-9111163783837, 4250167, -343, -13], [-18057397260135, -273008, -63683, 0]], 60799062⟩
    (by decide +kernel)
  have b2 := H ⟨10000000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-4998526338809296, -29762923943, 12787], [1072942655438, -62902810930, 8434], [1508697358059, 2187919530, -28201], [1023984614176, -115809891, 12787], [1578976469211, 6845598, -22749], [911116379893, -424221, -43], [1805739728514, 27314, 6378]], -60799061⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

theorem no_reg_15_7_28 : ¬ Reg G 15 7 28 := by
  intro h
  have hm : moore 15 7 = 121630966 := by decide +kernel
  have n : Fintype.card V = 121630938 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 10000000000)
    (win := [(-69597434007, -69588673454), (-54390231645, -54361732908), (-30951713536, -30906102561), (-2486882656, -2436864849), (26669338802, 26709642911), (51826611110, 51849216078), (68829190419, 68835636295)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨1000000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[499852634692856827, 2976292867090, -1], [-107294231533442, 6290273174025, -4818929], [-150869696781816, -218802967393, -1], [-102398465241797, 11569056278, -4801600], [-157897641017093, -696847637, -1055565], [-91111638154266, 30129358, -882178], [-180573974091509, -15024165, -623151], [0, 0, -63063], [0, -878092, 0], [0, 0, -5459], [0, 0, -906]], 60799061⟩
    (by decide +kernel)
  have b2 := H ⟨10000000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-4998526338744995, -29762926355, 12859], [1072942695240, -62902815435, 9243], [1508697295742, 2187919534, -28446], [1023984642180, -115809815, 12859], [1578976423103, 6845558, -22770], [911116379943, -424219, -39], [1805739741251, 27314, 6377]], -60799060⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

theorem no_reg_15_7_30 : ¬ Reg G 15 7 30 :=
  no_reg_of_cert3F 10000000000
    [(-69597746508, -69588360201), (-54391248676, -54360714311), (-30953342036, -30904473126), (-2488669246, -2435078730), (26667898713, 26711081691), (51825803239, 51850022850), (68828960021, 68835866318)]
    ⟨1000000000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[499852634724174763, 2976294245169, -1], [-107294224904978, 6290273570863, -4782658], [-150869687400974, -218803234637, -1], [-102398467633031, 11568655523, -4804017], [-157897636331541, -697283828, -1058374], [-91111638155157, 29689078, -884112], [-180573975364448, -15464397, -623265], [0, 0, -63309], [0, -909539, 0], [0, 0, -5469], [0, 0, -906]], 60799060⟩
    ⟨1000000000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-499852633889503265, -2976292810263, -1], [107294259136119, -6290281188128, -734397], [150869732245808, 218789493422, -3781132], [102398464745670, -11583707693, 0], [157897638515151, 681857885, -3474226], [91111637834626, -45153729, -602365], [180573975420616, 128, 0], [0, 0, -68983], [0, -195091, -40673], [0, 0, 0], [0, 0, -229]], -60799059⟩
    (by decide +kernel)

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(15, 7) ≤ M(15, 7) - 32 = 121630934`. -/
theorem upper_15_7 : DegreeDiameter.UpperBound 15 7 121630934 := by
  have ht : 32 ≤ ∑ j ∈ Finset.range 7, (15 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 15 7 32 121630934 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_15_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_10 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_12 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_15_7_14 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_15_7_16 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_18 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_20 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_22 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_24 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_26 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_28 h
  · exact absurd even (by decide)
  · exact no_reg_15_7_30 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWide
