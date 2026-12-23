module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegularWindowBound
public import LeapsInBounds.Proofs.RegularWindowSmall
public import LeapsInBounds.Proofs.RegularWindowTwo
public import LeapsInBounds.Proofs.DegreeDiameterWindow_9_7
import Mathlib.Tactic

/-!
# `N(9, 7) ≤ M(9, 7) - 18 = 2696320`

Every order from `M(9, 7)` down to the bound is excluded by a window certificate (see
`RegularWindowGeneral` and `RegularWindowThreeGraph`), or has the wrong parity.
-/

public section

set_option maxHeartbeats 40000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_reg_9_7_16 : ¬ Reg G 9 7 16 := by
  intro h
  have hm : moore 9 7 = 2696338 := by decide +kernel
  have n : Fintype.card V = 2696322 := by have := h.card; omega
  obtain ⟨r, F⟩ := two_facts h (by omega) (by omega) (by omega) (by omega)
  obtain ⟨N, total, H⟩ := cert_sum_two h F (by omega) (DW := 1000000000)
    (win := [(-5277110623, -5274283933), (-4158123787, -4149121964), (-2404869185, -2390812502), (-250995683, -235899041), (1970117795, 1982100940), (3893772689, 3900428463), (5196454554, 5198342276)]) (by decide +kernel)
  rw [n] at total H
  have b1 := H ⟨10000000000000, [0, 1, 0, 1, 0, 1, 0],
      [[4992153197723, 261049355, 4011], [-5742542732, 576379611, -3252], [-8026192783, -34412436, 4011], [-5484294482, 3157793, -2111], [-8399178597, -324897, 2754], [-4883448388, 34798, -14], [-9610581511, -3923, -1690]], 1346351⟩
    (by decide +kernel)
  have b2 := H ⟨10000000000000, [0, -1, 0, -1, 0, -1, 0],
      [[-4992152216908, -261039832, -1349], [5742478445, -576355727, 154], [8026272409, 34405484, -4416], [5484280000, -3161707, 323], [8399181553, 321023, -3980], [4883447936, -38748, -1401], [9610581541, 0, 323], [0, 0, -264], [0, -491, -139]], -1346350⟩
    (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Cert.wt, List.getD_cons_zero,
    List.getD_cons_succ] at total b1 b2
  omega

end LeapsInBounds.Proofs.RegularWindow

namespace LeapsInBounds.Proofs.DegreeDiameterWide

open LeapsInBounds.Proofs.RegularWindow

/-- `N(9, 7) ≤ M(9, 7) - 18 = 2696320`. -/
theorem upper_9_7 : DegreeDiameter.UpperBound 9 7 2696320 := by
  have ht : 18 ≤ ∑ j ∈ Finset.range 7, (9 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 9 7 18 2696320 (by decide) (by omega) (by omega) ht
    (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_defE_9_7_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_7_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_7_4 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_7_6 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_defE_9_7_8 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact no_reg_9_7_10 h
  · exact absurd even (by decide)
  · exact no_reg_9_7_12 h
  · exact absurd even (by decide)
  · exact no_reg_9_7_14 h
  · exact absurd even (by decide)
  · exact no_reg_9_7_16 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.DegreeDiameterWide
