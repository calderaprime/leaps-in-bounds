module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(11, 14) ≥ M + 32 = 2222254`

A graph of this kind with at most `M + 31` vertices, `M = 2222222`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 30 is excluded by window certificates
(`CageEvenRange`): 1 pair(s) of certificates and 2 list(s) of cuts.
-/

set_option maxHeartbeats 2000000
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(1958918272, 2002427815), (15510358234, 15588759545), (32452322182, 32487213952)]
private theorem hw1 : winOK 11 7 9 1000000000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨1000000000000000, [0, 1, 0], [348036710133707, 9891483760965, -2839808690577, 37491612558, 14106617492, -676447762, -11146400], [7704758, -1115850, 65349]⟩
private theorem hp1_0 : posOK 11 7 9 1000000000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨1000000000000000000, [0, -1, 0], [-346040397652784842, -9691827296375936, 2859764254015583, -35496519213952, -13907246092440, 696214508724, 12943056698], [-7509014410, 1321390076, 139635827]⟩
private theorem hp1_1 : posOK 11 7 9 1000000000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 11 7 9 [0, 1, 2, 3, 4, 6, 9] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(195650, 200487), (1550598, 1559312), (3245036, 3248916)]
private theorem hw2 : winOK 11 7 10 100000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨1000000000000000, [0, 0, 1], [100933707438815, 15493779334608, 441737806698, -99267038810, -14908316945, -934105849, -22134391], [2422953, 355340, 27685]⟩
private theorem hp2_0 : posOK 11 7 10 100000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨1000000, [0, 0, -1], [-100583, -15459, -438, 100, 15, 1, 0], [0, 0, 0]⟩
private theorem hp2_1 : posOK 11 7 10 100000 w2 c2_1 = true := by decide +kernel
private def c2_2 : ECert := ⟨100000000000, [0, 1, 0], [34817067385, 990489332, -283847020, 3762573, 1412000, -67512, -1103], [770, -112, 6]⟩
private theorem hp2_2 : posOK 11 7 10 100000 w2 c2_2 = true := by decide +kernel
private def c2_3 : ECert := ⟨1000, [0, -1, 0], [-218, -10, 3, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp2_3 : posOK 11 7 10 100000 w2 c2_3 = true := by decide +kernel
private def c2_4 : ECert := ⟨1000000000000, [1, 0, 0], [553266884547, -25161551424, 2420426505, 64010180, 1025046, 1632704, 35294], [-9916, 980, 126]⟩
private theorem hp2_4 : posOK 11 7 10 100000 w2 c2_4 = true := by decide +kernel
private def c2_5 : ECert := ⟨1000000000000, [-1, 0, 0], [-550908120753, 25397422091, -2396857401, -61653804, -789566, -1609351, -33172], [10116, -760, 93]⟩
private theorem hp2_5 : posOK 11 7 10 100000 w2 c2_5 = true := by decide +kernel
private def c2_6 : ECert := ⟨1000000000000000, [1, 2, -2], [1045643245581659, -36549076393072, -4160946976332, 335700464264, 58872289273, 2129905948, 55623656], [474559, -2177985, -17961]⟩
private theorem hp2_6 : posOK 11 7 10 100000 w2 c2_6 = true := by decide +kernel
private def s2 : List ECert := [c2_0, c2_1, c2_2, c2_3, c2_4, c2_5, c2_6]
private theorem ha2 : AllPos 11 7 10 100000 w2 s2 := by
  simp only [s2, AllPos]
  exact ⟨hp2_0, hp2_1, hp2_2, hp2_3, hp2_4, hp2_5, hp2_6, trivial⟩
private theorem hn2_0 : cutsNo 11 7 10 1 [5, 7, 8, 10] s2 = true := by decide +kernel
private def w3 : List (ℤ × ℤ) := [(1944503, 2017023), (15484182, 15614856), (32440640, 32498797)]
private theorem hw3 : winOK 11 7 15 1000000 w3 = true := by decide +kernel
private def c3_0 : ECert := ⟨100000000, [0, 0, 1], [12749989, 1815033, 70739, -7270, -1225, -67, 0], [0, 0, 0]⟩
private theorem hp3_0 : posOK 11 7 15 1000000 w3 c3_0 = true := by decide +kernel
private def c3_1 : ECert := ⟨10000000000000, [0, 0, -1], [-1004591474422, -154463571126, -4370012020, 997403895, 149556623, 9388025, 225615], [-23805, -3269, 0]⟩
private theorem hp3_1 : posOK 11 7 15 1000000 w3 c3_1 = true := by decide +kernel
private def c3_2 : ECert := ⟨100000, [0, 1, 0], [45168, 2026, -180, 14, 2, 0, 0], [0, 0, 0]⟩
private theorem hp3_2 : posOK 11 7 15 1000000 w3 c3_2 = true := by decide +kernel
private def c3_3 : ECert := ⟨1000, [0, -1, 0], [-217, -10, 3, 0, 0, 0, 0], [0, 0, 0]⟩
private theorem hp3_3 : posOK 11 7 15 1000000 w3 c3_3 = true := by decide +kernel
private def c3_4 : ECert := ⟨10000000000000, [1, 0, 0], [5538353074881, -251047419711, 24261083791, 645777904, 10817765, 16383334, 358059], [-98794, 9759, 1261]⟩
private theorem hp3_4 : posOK 11 7 15 1000000 w3 c3_4 = true := by decide +kernel
private def c3_5 : ECert := ⟨1000000000000000, [-1, 0, 0], [-415048683146824, 38983300006231, -1038278824216, 74192504343, 12782724774, -264336748, 89101979], [49643, -214473, 49643]⟩
private theorem hp3_5 : posOK 11 7 15 1000000 w3 c3_5 = true := by decide +kernel
private def c3_6 : ECert := ⟨10000000000000, [-1, -2, 2], [-10428962644311, 368238523717, 41884246632, -3329536506, -585978866, -21027028, -531515], [-1953, 23445, 1790]⟩
private theorem hp3_6 : posOK 11 7 15 1000000 w3 c3_6 = true := by decide +kernel
private def s3 : List ECert := [c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6]
private theorem ha3 : AllPos 11 7 15 1000000 w3 s3 := by
  simp only [s3, AllPos]
  exact ⟨hp3_0, hp3_1, hp3_2, hp3_3, hp3_4, hp3_5, hp3_6, trivial⟩
private theorem hn3_0 : cutsNo 11 7 15 1 [11, 12, 13, 14, 15] s3 = true := by decide +kernel

/-- `n(11, 14) ≥ 2222254`. -/
public theorem lower_11_14 : Cage.LowerBound 11 14 2222254 :=
  lower_of_no_evenExcess 11 7 30 2222254 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 16, e ∈ [0, 1, 2, 3, 4, 6, 9] ++ ([5, 7, 8, 10] ++ [11, 12, 13, 14, 15]) := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw2 rfl ha2 hn2_0 he h
    · exact not_cuts (r := 1) (by decide) (by decide) hw3 rfl ha3 hn3_0 he h

end LeapsInBounds.Proofs.CageEven
