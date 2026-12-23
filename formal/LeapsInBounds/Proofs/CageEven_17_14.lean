module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(17, 14) ≥ M + 30 = 35791424`

A graph of this kind with at most `M + 29` vertices, `M = 35791394`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 28 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(3157673, 3180337), (24858908, 24899745), (51942581, 51960757)]
private theorem hw1 : winOK 17 7 12 1000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000000, [0, 0, 1], [93878915045373, 9523751314757, 183998487753, -23098095670, -2238217887, -89390298, -1383971], [84878, 7799, 191]⟩
private theorem hp1_0 : posOK 17 7 12 1000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨10000000000000000000, [0, 0, -1], [-937931616983474144, -95183931321265208, -1836636898986004, 231190165653320, 22395254114162, 894717407899, 13887627567], [-844901656, -76077466, 0]⟩
private theorem hp1_1 : posOK 17 7 12 1000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 17 7 12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(315578891, 318222681), (2485550523, 2490314464), (5194106643, 5196226798)]
private theorem hw2 : winOK 17 7 14 100000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000000, [0, 0, 1], [939027948, 95252431, 1840916, -230923, -22379, -894, -14], [1, 0, 0]⟩
private theorem hp2_0 : posOK 17 7 14 100000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000, [0, 0, -1], [-937819, -95177, -1836, 231, 22, 1, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 17 7 14 100000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨1000000000000000000, [0, 1, 0], [341600496770209341, 6629372528248231, -1129267998363462, 7074157164391, 2139948751833, -67328574969, -853572305], [303644724, -26607182, 953158]⟩
private theorem hp2_2 : posOK 17 7 14 100000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨100000000, [0, -1, 0], [-34086123, -658317, 113216, -689, -213, 7, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 17 7 14 100000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨1000000000000000000000, [1, 0, 0], [565281238011971842498, -16105582211991587213, 948240419111152812, 16209608788328363, 109871633862661, 157441475257372, 2280047687868], [-385610522604, 21791013185, 1844594286]⟩
private theorem hp2_4 : posOK 17 7 14 100000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000000000, [-1, 0, 0], [-56450165445229, 1615430652904, -94519569986, -1601932898, -9798090, -15670090, -223649], [38865, -1859, 136]⟩
private theorem hp2_5 : posOK 17 7 14 100000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨10000000000000000, [-5, -8, 8], [-48025195124920277, 1040366459087673, 57870327052036, -3210447456671, -354883719956, -9583251000, -153271866], [1903932, 1842496, 23940]⟩
private theorem hp2_6 : posOK 17 7 14 100000000 w2 c2_6 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6]
private theorem ha2 : AllPos 17 7 14 100000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, trivial⟩
private theorem hn2_0 : cutsNo 17 7 14 1 [5, 13, 14] s2 = true := by decide +kernel

/-- `n(17, 14) ≥ 35791424`. -/
public theorem lower_17_14 : Cage.LowerBound 17 14 35791424 :=
  lower_of_no_evenExcess 17 7 28 35791424 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 15, e ∈ [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12] ++ [5, 13, 14] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h

end LeapsInBounds.Proofs.CageEven
