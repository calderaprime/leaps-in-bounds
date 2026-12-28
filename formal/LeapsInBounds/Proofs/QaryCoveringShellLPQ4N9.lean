module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_4(9, R)` from shell sums and integer programming over local counts

Each theorem derives a chain of local inequalities `r ≤ ∑ i, l[i] * A_u(i)` (`A_u(i)` = number of
codewords at distance `i` from the word `u`) with the rules of
`LeapsInBounds.Proofs.QaryCoveringShellLP`: the covering inequality (`valid_cover`), the sum of an
inequality over the spheres around each word (`valid_shellT`, radii 1 to 3), and integer steps
(`valid_tree`): an inequality that every vector of natural numbers bounded by the sphere sizes
satisfies whenever it satisfies earlier inequalities of the chain, proved by a branch-and-bound
certificate that the kernel checks. Averaging the last inequality over all words gives the bound
(`lowerBound_of_valid`). The chains and certificates were computed by exact integer programming
(column generation over the integer points, OR-Tools CP-SAT) and re-checked in exact arithmetic.
This is the method of linear inequalities for covering codes (van Wee 1988, Zhang 1991) with the
integer hull taken at every round; `QaryCoveringShellLP` generalizes
`TernaryCoveringShellCG` (ramuza0113-sketch) to every alphabet size.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ4N9

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_4_9_list : List (ℕ × ℕ) := [(0, 1), (1, 27), (2, 324), (3, 2268), (4, 10206), (5, 30618), (6, 61236), (7, 78732), (8, 59049), (9, 19683)]

theorem vols_4_9 : ∀ p ∈ vols_4_9_list, sphereVol 4 9 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_9_1 : List (List ℕ) :=
   [[0, 27, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 24, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 4, 21, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 6, 18, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 8, 15, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 10, 12, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 12, 9, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 14, 6, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 16, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 18]]

theorem tabOK_4_9_1 : ∀ i ∈ range (9 + 1), ∀ j ∈ range (9 + 1),
    tp 4 i (9 - i) 1 j ≤ (tab_4_9_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_9_2 : List (List ℕ) :=
   [[0, 0, 324, 0, 0, 0, 0, 0, 0, 0],
    [0, 24, 48, 252, 0, 0, 0, 0, 0, 0],
    [1, 4, 46, 84, 189, 0, 0, 0, 0, 0],
    [0, 3, 12, 66, 108, 135, 0, 0, 0, 0],
    [0, 0, 6, 24, 84, 120, 90, 0, 0, 0],
    [0, 0, 0, 10, 40, 100, 120, 54, 0, 0],
    [0, 0, 0, 0, 15, 60, 114, 108, 27, 0],
    [0, 0, 0, 0, 0, 21, 84, 126, 84, 9],
    [0, 0, 0, 0, 0, 0, 28, 112, 136, 48],
    [0, 0, 0, 0, 0, 0, 0, 36, 144, 144]]

theorem tabOK_4_9_2 : ∀ i ∈ range (9 + 1), ∀ j ∈ range (9 + 1),
    tp 4 i (9 - i) 2 j ≤ (tab_4_9_2.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 3 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_9_3 : List (List ℕ) :=
   [[0, 0, 0, 2268, 0, 0, 0, 0, 0, 0],
    [0, 0, 252, 504, 1512, 0, 0, 0, 0, 0],
    [0, 21, 84, 462, 756, 945, 0, 0, 0, 0],
    [1, 6, 66, 224, 621, 810, 540, 0, 0, 0],
    [0, 4, 24, 138, 392, 720, 720, 270, 0, 0],
    [0, 0, 10, 60, 240, 560, 750, 540, 108, 0],
    [0, 0, 0, 20, 120, 375, 700, 702, 324, 27],
    [0, 0, 0, 0, 35, 210, 546, 784, 567, 126],
    [0, 0, 0, 0, 0, 56, 336, 756, 784, 336],
    [0, 0, 0, 0, 0, 0, 84, 504, 1008, 672]]

theorem tabOK_4_9_3 : ∀ i ∈ range (9 + 1), ∀ j ∈ range (9 + 1),
    tp 4 i (9 - i) 3 j ≤ (tab_4_9_3.getD i []).getD j 0 := by decide +kernel

def tree_4_9_2_1 : BTree :=
  (.split 5 86
    (.leaf 2520 [16020,60,0,1620] [] [1080,0,0,0,0,0,0,0,0,0,0])
    (.split 0 0
      (.split 2 1
        (.split 1 0
          (.leaf 3 [0,2,9,0] [18] [195,249,2769,0,0,0,0,0,0,0,0,0,0])
          (.leaf 2520 [0,0,574,1496] [7294,151] [0,17136,0,0,0,0,0,0,0,0,0,0]))
        (.leaf 15 [0,1,3,9] [6,0] [0,0,0,0,0,0,0,0,0,0,0]))
      (.split 5 226
        (.leaf 11 [0,0,0,7] [737,0] [4,0,0,0,0,0,0,0,0,0,0])
        (.leaf 1 [0,0,0,0] [6,67,0] [0,0,0,0,0,0,0,0,0,0]))))

/-- `K_4(9, 2) ≥ 746`. -/
theorem lower_4_9_2 : LowerBound 4 9 2 746 := by
  refine lowerBound_of_valid [67, 169, 74, 47, 18, 6] 1429 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [27, 27, 6, 3] 27 :=
    valid_shellT 1 tab_4_9_1 tabOK_4_9_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k2 : Valid C [324, 72, 51, 15, 6] 324 :=
    valid_shellT 2 tab_4_9_2 tabOK_4_9_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k3 : Valid C [0, 252, 105, 73, 28, 10] 2268 :=
    valid_shellT 3 tab_4_9_3 tabOK_4_9_3 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [67, 169, 74, 47, 18, 6] 1429 :=
    valid_tree vols_4_9_list vols_4_9 [([1, 1, 1], 1), ([27, 27, 6, 3], 27), ([324, 72, 51, 15, 6], 324), ([0, 252, 105, 73, 28, 10], 2268)]
      (fun u => ⟨h0 u, s0 u, s0k2 u, s0k3 u, trivial⟩) _ _
      tree_4_9_2_1 (by decide +kernel)
  exact h1

end LeapsInBounds.Proofs.QaryCoveringShellLPQ4N9
