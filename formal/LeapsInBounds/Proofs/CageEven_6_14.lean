module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(6, 14) ≥ M + 16 = 39078`

A graph of this kind with at most `M + 15` vertices, `M = 39062`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 14 is excluded by window certificates
(`CageEvenRange`): 0 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(92357, 105901), (765235, 789636), (1618006, 1628866)]
private theorem hw1 : winOK 6 7 7 100000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000, [0, 0, 1], [1484451255, 376665131, 24993158, -6766640, -2040179, -208771, 2051], [1229, 1229, 95]⟩
private theorem hp1_0 : posOK 6 7 7 100000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000, [0, 0, -1], [9, -32, -1, 1, 0, 0, 0], [0, 0, 0]⟩
private theorem hp1_1 : posOK 6 7 7 100000 w1 c1_1 = true := by decide +kernel
private def c1_2 : ECert := ⟨10000000, [0, 1, 0], [3652722, 169160, -105983, 5039, 2348, -181, -1], [8, -3, 0]⟩
private theorem hp1_2 : posOK 6 7 7 100000 w1 c1_2 = true := by decide +kernel
private def c1_3 : ECert := ⟨100000, [0, -1, 0], [-35090, -1404, 1117, -39, -21, 2, 0], [0, 0, 0]⟩
private theorem hp1_3 : posOK 6 7 7 100000 w1 c1_3 = true := by decide +kernel
private def c1_4 : ECert := ⟨10000000000, [1, 0, 0], [5284757480, -461491962, 97820459, 5090563, 360316, 519192, 20149], [-10876, 2752, 633]⟩
private theorem hp1_4 : posOK 6 7 7 100000 w1 c1_4 = true := by decide +kernel
private def c1_5 : ECert := ⟨1000000000, [-1, 0, 0], [-381915973, 75451361, -3924385, 661032, 196461, -6890, 5489], [26, -46, 26]⟩
private theorem hp1_5 : posOK 6 7 7 100000 w1 c1_5 = true := by decide +kernel
private def c1_6 : ECert := ⟨100000000000, [1, 3, -3], [124646702409, -9489808091, -2680608864, 459082498, 145981776, 8105579, 467708], [19971, -91939, 970]⟩
private theorem hp1_6 : posOK 6 7 7 100000 w1 c1_6 = true := by decide +kernel
private def s1 : List ECert := [c1_0, c1_1, c1_2, c1_3, c1_4, c1_5, c1_6]
private theorem ha1 : AllPos 6 7 7 100000 w1 s1 := by
  simp only [s1, AllPos]
  exact ⟨hp1_0, hp1_1, hp1_2, hp1_3, hp1_4, hp1_5, hp1_6, trivial⟩
private theorem hn1_0 : cutsNo 6 7 7 1 [0, 1, 2, 3, 4, 5, 6, 7] s1 = true := by decide +kernel

/-- `n(6, 14) ≥ 39078`. -/
public theorem lower_6_14 : Cage.LowerBound 6 14 39078 :=
  lower_of_no_evenExcess 6 7 14 39078 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 8, e ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel
    have he := key eps (by omega)
    exact not_cuts (r := 1) (by decide) (by decide) hw1 rfl ha1 hn1_0 he h

end LeapsInBounds.Proofs.CageEven
