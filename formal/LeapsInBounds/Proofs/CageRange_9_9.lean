module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageRange
import Mathlib.Tactic

/-!
# `n(9, 9) ≥ M(9, 4) + 10 = 5276`

Every order from the Moore order `M(9, 4) = 5266` up to the bound is excluded by window
certificates in range form (`CageRange`): 2 pair(s) of certificates and 0 list(s) of cuts,
each made for one excess and used for a range of smaller ones; odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageRange

open LeapsInBounds.Proofs.CageWindow

private def zw1 : List (ℤ × ℤ) :=
  [(-479943574, -469145047), (-226197958, -199999999), (129524145, 153586872), (441756133, 450419429)]

private def za1 : CCert :=
  ⟨⟨10000000000, [0, 0, 0, 1],
      [[1886722634, 0, 0], [943347824, -3049174, 7355], [299224805, -1561329, 7355], [57858319, -315795, 2584], [3733578, 29174, -2362]], 0⟩, 7355, [0, 0, 0, 0]⟩

private def zb1 : CCert :=
  ⟨⟨10000000000, [0, 0, 0, -1],
      [[-1886622650, 0, 0], [-943378043, 3117888, -21334], [-299187716, 1626070, -12439], [-57781941, 380742, -2818], [-3673779, 35986, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp1 : rangePos 9 4 8 100000000 zw1 za1 zb1 = true := by decide +kernel

private theorem zr1_1 : rangeAll 9 4 8 0 2 2 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private theorem zr1_2 : rangeAll 9 4 8 6 2 2 100000000 zw1 za1 zb1 = true := by
  decide +kernel

private def zw2 : List (ℤ × ℤ) :=
  [(-477382610, -471991998), (-219703527, -206626186), (135674098, 147688870), (444006656, 448334699)]

private def za2 : CCert :=
  ⟨⟨10000000000, [0, 0, 0, 1],
      [[1886652269, 0, 0], [943287442, -3097565, 16344], [299162801, -1604009, 16344], [57781011, -358717, 3487], [3686494, -14063, 1336]], 0⟩, 16344, [0, 0, 0, 0]⟩

private def zb2 : CCert :=
  ⟨⟨10000000000, [0, 0, 0, -1],
      [[-1886628674, 0, 0], [-943297384, 3112596, -22169], [-299139035, 1620976, -12497], [-57771542, 376202, -2809], [-3674737, 31626, 0]], 0⟩, 0, [0, 0, 0, 0]⟩

private theorem zp2 : rangePos 9 4 4 100000000 zw2 za2 zb2 = true := by decide +kernel

private theorem zr2_1 : rangeAll 9 4 4 4 2 1 100000000 zw2 za2 zb2 = true := by
  decide +kernel

/-- `n(9, 9) ≥ M(9, 4) + 10 = 5276`. -/
theorem lower_9_9 : Cage.LowerBound 9 9 5276 := by
  refine lower_of_no_excess_odd 9 4 10 5276 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) fun e he even m G _ h => ?_
  interval_cases e
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_1 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw2 za2 zb2 zp2 zr2_1 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 0) (by decide) rfl h
  · exact absurd even (by decide)
  · exact no_excess_of_range 100000000 zw1 za1 zb1 zp1 zr1_2 (j := 1) (by decide) rfl h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageRange
