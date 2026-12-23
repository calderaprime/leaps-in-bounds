module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(7, 16) ≥ M + 40 = 671886`

A graph of this kind with at most `M + 39` vertices, `M = 671846`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 38 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 1 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(0, 4343), (34481876, 35815566), (119276071, 120719587), (204575085, 205127473)]
private theorem hw1 : winOK 7 8 18 10000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000000, [0, 0, 0, 1], [893722474776, 230597618020, 21149723719, -1481879023, -810633967, -133763881, -11201081, -246870], [29737, 29737, 419]⟩
private theorem hp1_0 : posOK 7 8 18 10000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000, [0, 0, 0, -1], [-79868639254, -21476283395, -1851089510, 192157573, 88387461, 14592439, 1318112, 52979], [-7055, -2283, -180]⟩
private theorem hp1_1 : posOK 7 8 18 10000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 7 8 18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(0, 4839), (34444993, 35852799), (119235717, 120759445), (204559564, 205142644)]
private theorem hw2 : winOK 7 8 19 10000000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000, [0, 0, 0, 1], [89417882, 23067326, 2116230, -147979, -81029, -13371, -1119, -25], [3, 3, 0]⟩
private theorem hp2_0 : posOK 7 8 19 10000000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000, [0, 0, 0, -1], [48, -21, -2, 0, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 7 8 19 10000000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000, [0, 0, 1, 0], [33569, 3559, -401, -20, 15, 1, 0, 0], [0, 0, 0]⟩
private theorem hp2_2 : posOK 7 8 19 10000000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, 0, -1, 0], [-130, -23, 6, 1, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 7 8 19 10000000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨10000000000000, [0, 1, 0, 0], [4243874543021, -199634373808, -7951807795, 11718903675, -1019854224, 150142369, 13866730, 627786], [-96232, -55439, 29309]⟩
private theorem hp2_4 : posOK 7 8 19 10000000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨100000000000000, [0, -1, 0, 0], [-40546712026143, 2311615942145, 132110264869, -108421538011, 11658763951, -1259122665, -99253045, -645329], [598633, 598633, -306248]⟩
private theorem hp2_5 : posOK 7 8 19 10000000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨100000000000, [1, 0, 0, 0], [24441273899, -2303975586, 530131585, -39198562, 10590793, -401708, 177613, 6234], [-3386, 803, -191]⟩
private theorem hp2_6 : posOK 7 8 19 10000000 w2 c2_6 = true := by decide +kernel
private def c2_7 : ECert := ⟨100000000000000, [-1, 0, 0, 0], [-17252793094808, 3502067582931, -330443783575, 72474179732, -5048139306, 1321884465, -27808921, 15164681], [90551, -293318, 90551]⟩
private theorem hp2_7 : posOK 7 8 19 10000000 w2 c2_7 = true := by decide +kernel
private def c2_8 : ECert := ⟨10000000, [2, -2, 1, 2], [796525, 630843, 103312, -39677, 3455, -600, -31, -1], [0, 0, 0]⟩
private theorem hp2_8 : posOK 7 8 19 10000000 w2 c2_8 = true := by decide +kernel
private def c2_9 : ECert := ⟨1000000000000, [-1, 0, -1, 1], [-412611260307, 23533132014, 2997319391, 802592298, -276257864, -13754003, -1181490, -33464], [3248, -666, 3248]⟩
private theorem hp2_9 : posOK 7 8 19 10000000 w2 c2_9 = true := by decide +kernel
private def c2_10 : ECert := ⟨10000000000000, [-2, -4, -3, 4], [-26081215486504, 1493867496611, 194089051231, -28498997492, -4009776100, -1195432280, -85711454, -3332699], [275542, 290740, -35750]⟩
private theorem hp2_10 : posOK 7 8 19 10000000 w2 c2_10 = true := by decide +kernel
private def c2_11 : ECert := ⟨10000000000000, [5, 0, 6, -6], [23268636383116, -1022253060055, -206293577670, -39809627444, 16253601705, 987796106, 73050004, 4230559], [0, -16395, -181114]⟩
private theorem hp2_11 : posOK 7 8 19 10000000 w2 c2_11 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6, c2_7, c2_8, c2_9, c2_10, c2_11]
private theorem ha2 : AllPos 7 8 19 10000000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, hp2_7, hp2_8, hp2_9, hp2_10, hp2_11, trivial⟩
private theorem hn2_0 : cutsNo 7 8 19 2 [10, 11, 19] s2 = true := by decide +kernel

/-- `n(7, 16) ≥ 671886`. -/
public theorem lower_7_16 : Cage.LowerBound 7 16 671886 :=
  lower_of_no_evenExcess 7 8 38 671886 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 20, e ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18] ++ [10, 11, 19] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 2) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h

end LeapsInBounds.Proofs.CageEven
