module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(13, 9) ≥ M(13, 4) + 12 = 24518`

Every order from the Moore order `M(13, 4) = 24506` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-580454427, -573224833), (-261026074, -243235887), (172049047, 188636683), (545614224, 551641267)]

private def za1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, 1],
      [[17516676416, 0, 0], [7427863536, -10835585, 22653], [1974136839, -4842945, 22653], [321106306, -915393, 3125], [19839693, -34168, 757]], 0⟩, 22653, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨100000000000, [0, 0, 0, -1],
      [[-17516590204, 0, 0], [-7427945323, 10874602, -34809], [-1974060685, 4887267, -17316], [-321089735, 961542, -3304], [-19814494, 80589, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 13 4 10 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 13 4 10 0 2 4 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 13 4 10 10 2 1 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-579755713, -573973344), (-259259047, -245030363), (173731958, 186999273), (546233117, 551054119)]

private def za2 : CCert :=
  ⟨⟨100000000000, [1, 0, 0, 0],
      [[13413895011, 0, 0], [-5931854550, 8896817, -39394], [1757002178, -5431548, 25661], [-327356209, 1230000, -6090], [33951529, -150987, 663]], 0⟩, 25661, [0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨100000000000, [-1, 0, 0, 0],
      [[-13413795826, 0, 0], [5931625013, -8799642, 4121], [-1756862782, 5513144, -16425], [327402710, -1144250, 4121], [-33889887, 235980, -797]], 0⟩, 4121, [0, 0, 0, 0]⟩

private theorem zp2 : rangePos 13 4 8 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 13 4 8 8 2 1 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(13, 9) ≥ M(13, 4) + 12 = 24518`. -/
theorem lower_13_9 : Cage.LowerBound 13 9 24518 := by
  refine lower_of_no_excess_odd 13 4 12 24518 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 2) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 3) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
