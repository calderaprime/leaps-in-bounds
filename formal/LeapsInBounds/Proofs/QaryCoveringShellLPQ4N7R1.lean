module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# The lower bound `K_4(7, 1) ≥ 746` from shell sums and integer programming over local counts

The theorem derives a chain of local inequalities `r ≤ ∑ i, l[i] * A_u(i)` (`A_u(i)` = number of
codewords at distance `i` from the word `u`) with the rules of
`LeapsInBounds.Proofs.QaryCoveringShellLP`: the covering inequality (`valid_cover`), the sum of an
inequality over the spheres of a fixed radius around each word (`valid_shellT`), and integer steps
(`valid_tree`): an inequality that every vector of natural numbers bounded by the sphere sizes
satisfies whenever it satisfies earlier inequalities of the chain, proved by a branch-and-bound
certificate that the kernel checks. Averaging the last inequality over all words gives the bound
(`lowerBound_of_valid`). The chain was computed by integer programming (column generation over
the integer points, OR-Tools CP-SAT), the certificates by linear-programming branch and bound;
everything was re-checked in exact integer arithmetic. This is the method of linear inequalities
for covering codes (van Wee 1988, Zhang 1991) with the integer hull taken at every round;
`QaryCoveringShellLP` generalizes `TernaryCoveringShellCG` (ramuza0113-sketch) to every alphabet
size.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ4N7R1

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_4_7_list : List (ℕ × ℕ) := [(0, 1), (1, 21), (2, 189), (3, 945), (4, 2835), (5, 5103), (6, 5103), (7, 2187)]

theorem vols_4_7 : ∀ p ∈ vols_4_7_list, sphereVol 4 7 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_7_1 : List (List ℕ) :=
   [[0, 21, 0, 0, 0, 0, 0, 0],
    [1, 2, 18, 0, 0, 0, 0, 0],
    [0, 2, 4, 15, 0, 0, 0, 0],
    [0, 0, 3, 6, 12, 0, 0, 0],
    [0, 0, 0, 4, 8, 9, 0, 0],
    [0, 0, 0, 0, 5, 10, 6, 0],
    [0, 0, 0, 0, 0, 6, 12, 3],
    [0, 0, 0, 0, 0, 0, 7, 14]]

theorem tabOK_4_7_1 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 4 i (7 - i) 1 j ≤ (tab_4_7_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_7_2 : List (List ℕ) :=
   [[0, 0, 189, 0, 0, 0, 0, 0],
    [0, 18, 36, 135, 0, 0, 0, 0],
    [1, 4, 34, 60, 90, 0, 0, 0],
    [0, 3, 12, 48, 72, 54, 0, 0],
    [0, 0, 6, 24, 60, 72, 27, 0],
    [0, 0, 0, 10, 40, 70, 60, 9],
    [0, 0, 0, 0, 15, 60, 78, 36],
    [0, 0, 0, 0, 0, 21, 84, 84]]

theorem tabOK_4_7_2 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 4 i (7 - i) 2 j ≤ (tab_4_7_2.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 3 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_7_3 : List (List ℕ) :=
   [[0, 0, 0, 945, 0, 0, 0, 0],
    [0, 0, 135, 270, 540, 0, 0, 0],
    [0, 15, 60, 240, 360, 270, 0, 0],
    [1, 6, 48, 152, 306, 324, 108, 0],
    [0, 4, 24, 102, 248, 324, 216, 27],
    [0, 0, 10, 60, 180, 320, 285, 90],
    [0, 0, 0, 20, 120, 285, 340, 180],
    [0, 0, 0, 0, 35, 210, 420, 280]]

theorem tabOK_4_7_3 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 4 i (7 - i) 3 j ≤ (tab_4_7_3.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 4 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_7_4 : List (List ℕ) :=
   [[0, 0, 0, 0, 2835, 0, 0, 0],
    [0, 0, 0, 540, 1080, 1215, 0, 0],
    [0, 0, 90, 360, 900, 1080, 405, 0],
    [0, 12, 72, 306, 744, 972, 648, 81],
    [1, 8, 60, 248, 610, 936, 756, 216],
    [0, 5, 40, 180, 520, 890, 840, 360],
    [0, 0, 15, 120, 420, 840, 960, 480],
    [0, 0, 0, 35, 280, 840, 1120, 560]]

theorem tabOK_4_7_4 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 4 i (7 - i) 4 j ≤ (tab_4_7_4.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 5 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_7_5 : List (List ℕ) :=
   [[0, 0, 0, 0, 0, 5103, 0, 0],
    [0, 0, 0, 0, 1215, 2430, 1458, 0],
    [0, 0, 0, 270, 1080, 1890, 1620, 243],
    [0, 0, 54, 324, 972, 1728, 1539, 486],
    [0, 9, 72, 324, 936, 1602, 1512, 648],
    [1, 10, 70, 320, 890, 1532, 1560, 720],
    [0, 6, 60, 285, 840, 1560, 1632, 720],
    [0, 0, 21, 210, 840, 1680, 1680, 672]]

theorem tabOK_4_7_5 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 4 i (7 - i) 5 j ≤ (tab_4_7_5.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 6 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_7_6 : List (List ℕ) :=
   [[0, 0, 0, 0, 0, 0, 5103, 0],
    [0, 0, 0, 0, 0, 1458, 2916, 729],
    [0, 0, 0, 0, 405, 1620, 2106, 972],
    [0, 0, 0, 108, 648, 1539, 1836, 972],
    [0, 0, 27, 216, 756, 1512, 1728, 864],
    [0, 6, 60, 285, 840, 1560, 1632, 720],
    [1, 12, 78, 340, 960, 1632, 1504, 576],
    [0, 7, 84, 420, 1120, 1680, 1344, 448]]

theorem tabOK_4_7_6 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 4 i (7 - i) 6 j ≤ (tab_4_7_6.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 7 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_7_7 : List (List ℕ) :=
   [[0, 0, 0, 0, 0, 0, 0, 2187],
    [0, 0, 0, 0, 0, 0, 729, 1458],
    [0, 0, 0, 0, 0, 243, 972, 972],
    [0, 0, 0, 0, 81, 486, 972, 648],
    [0, 0, 0, 27, 216, 648, 864, 432],
    [0, 0, 9, 90, 360, 720, 720, 288],
    [0, 3, 36, 180, 480, 720, 576, 192],
    [1, 14, 84, 280, 560, 672, 448, 128]]

theorem tabOK_4_7_7 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 4 i (7 - i) 7 j ≤ (tab_4_7_7.getD i []).getD j 0 := by decide +kernel

def tree_4_7_1_1 : BTree :=
  (.leaf 1 [1] [] [])

def tree_4_7_1_4 : BTree :=
  (.split 0 0
   (.leaf 2520 [74970,360270,110790,87570,49680,5400,0,1080] [] [2313360])
   (.leaf 2 [0,0,120,82,31,23,2] [4228] []))

def tree_4_7_1_5 : BTree :=
  (.split 0 0
   (.leaf 360 [22680,65006,5246,5616,8722,0,2222,0,41] [] [941766,0,6,2])
   (.leaf 1000000 [0,0,47217151,28203791,8591396,9993156,0,223629,0,64] [1236480576] []))

/-- The covering inequality. -/
theorem v0 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [1, 1] 1 := valid_cover hC _ (by decide)

theorem s0k1 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [21, 3, 2] 21 :=
  valid_shellT 1 tab_4_7_1 tabOK_4_7_1 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

/-- Step 1 of the chain. -/
theorem v1 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [21, 3, 2] 21 :=
  valid_tree vols_4_7_list vols_4_7 [([21, 3, 2], 21)]
    (fun u => ⟨s0k1 hC u, trivial⟩) _ _
    tree_4_7_1_1 (by decide +kernel)

theorem s0k2 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [0, 18, 5, 3] 189 :=
  valid_shellT 2 tab_4_7_2 tabOK_4_7_2 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s0k3 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 15, 7, 4] 945 :=
  valid_shellT 3 tab_4_7_3 tabOK_4_7_3 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s0k4 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 12, 9, 5] 2835 :=
  valid_shellT 4 tab_4_7_4 tabOK_4_7_4 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s0k5 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 0, 9, 11, 6] 5103 :=
  valid_shellT 5 tab_4_7_5 tabOK_4_7_5 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s0k7 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 0, 0, 0, 3, 15] 2187 :=
  valid_shellT 7 tab_4_7_7 tabOK_4_7_7 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s1k5 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 108, 171, 191, 138, 42] 107163 :=
  valid_shellT 5 tab_4_7_5 tabOK_4_7_5 (v1 hC) _ _ (by decide +kernel) (by decide +kernel)

/-- Step 4 of the chain. -/
theorem v4 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [2114, 1250, 1027, 658, 409, 204, 72, 18] 156932 :=
  valid_tree vols_4_7_list vols_4_7 [([1, 1], 1), ([21, 3, 2], 21), ([0, 18, 5, 3], 189), ([0, 0, 15, 7, 4], 945), ([0, 0, 0, 12, 9, 5], 2835), ([0, 0, 0, 0, 9, 11, 6], 5103), ([0, 0, 0, 0, 0, 0, 3, 15], 2187), ([0, 0, 0, 108, 171, 191, 138, 42], 107163)]
    (fun u => ⟨v0 hC u, s0k1 hC u, s0k2 hC u, s0k3 hC u, s0k4 hC u, s0k5 hC u, s0k7 hC u, s1k5 hC u, trivial⟩) _ _
    tree_4_7_1_4 (by decide +kernel)

theorem s0k6 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 0, 0, 6, 13, 7] 5103 :=
  valid_shellT 6 tab_4_7_6 tabOK_4_7_6 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s4k7 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [39366, 78732, 137052, 213921, 308286, 419607, 547290, 690810] 343210284 :=
  valid_shellT 7 tab_4_7_7 tabOK_4_7_7 (v4 hC) _ _ (by decide +kernel) (by decide +kernel)

/-- Step 5 of the chain. -/
theorem v5 {C : Finset (Word 4 7)} (hC : IsCovering 1 C) :
    Valid C [1239, 867, 668, 456, 300, 180, 96, 48] 133710 :=
  valid_tree vols_4_7_list vols_4_7 [([1, 1], 1), ([21, 3, 2], 21), ([0, 18, 5, 3], 189), ([0, 0, 15, 7, 4], 945), ([0, 0, 0, 12, 9, 5], 2835), ([0, 0, 0, 0, 9, 11, 6], 5103), ([0, 0, 0, 0, 0, 6, 13, 7], 5103), ([0, 0, 0, 0, 0, 0, 3, 15], 2187), ([0, 0, 0, 108, 171, 191, 138, 42], 107163), ([39366, 78732, 137052, 213921, 308286, 419607, 547290, 690810], 343210284)]
    (fun u => ⟨v0 hC u, s0k1 hC u, s0k2 hC u, s0k3 hC u, s0k4 hC u, s0k5 hC u, s0k6 hC u, s0k7 hC u, s1k5 hC u, s4k7 hC u, trivial⟩) _ _
    tree_4_7_1_5 (by decide +kernel)

/-- `K_4(7, 1) ≥ 746`. -/
theorem lower_4_7_1 : LowerBound 4 7 1 746 :=
  lowerBound_of_valid [1239, 867, 668, 456, 300, 180, 96, 48] 133710 (fun _ hC => v5 hC) (by decide +kernel)

end LeapsInBounds.Proofs.QaryCoveringShellLPQ4N7R1
