module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_2(15, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ2N15

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_2_15_list : List (ℕ × ℕ) := [(0, 1), (1, 15), (2, 105), (3, 455), (4, 1365), (5, 3003), (6, 5005), (7, 6435), (8, 6435), (9, 5005), (10, 3003), (11, 1365), (12, 455), (13, 105), (14, 15), (15, 1)]

theorem vols_2_15 : ∀ p ∈ vols_2_15_list, sphereVol 2 15 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_2_15_1 : List (List ℕ) :=
   [[0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 0, 7, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 5, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 3, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0]]

theorem tabOK_2_15_1 : ∀ i ∈ range (15 + 1), ∀ j ∈ range (15 + 1),
    tp 2 i (15 - i) 1 j ≤ (tab_2_15_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_2_15_2 : List (List ℕ) :=
   [[0, 0, 105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 14, 0, 91, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 26, 0, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 3, 0, 36, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 6, 0, 44, 0, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 10, 0, 50, 0, 45, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 15, 0, 54, 0, 36, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 21, 0, 56, 0, 28, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 28, 0, 56, 0, 21, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 36, 0, 54, 0, 15, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 45, 0, 50, 0, 10, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 0, 44, 0, 6, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 36, 0, 3, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 26, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 91, 0, 14, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105, 0, 0]]

theorem tabOK_2_15_2 : ∀ i ∈ range (15 + 1), ∀ j ∈ range (15 + 1),
    tp 2 i (15 - i) 2 j ≤ (tab_2_15_2.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 3 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_2_15_3 : List (List ℕ) :=
   [[0, 0, 0, 455, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 91, 0, 364, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 13, 0, 156, 0, 286, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 36, 0, 198, 0, 220, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 4, 0, 66, 0, 220, 0, 165, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 10, 0, 100, 0, 225, 0, 120, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 20, 0, 135, 0, 216, 0, 84, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 35, 0, 168, 0, 196, 0, 56, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 56, 0, 196, 0, 168, 0, 35, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 84, 0, 216, 0, 135, 0, 20, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 120, 0, 225, 0, 100, 0, 10, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 165, 0, 220, 0, 66, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 220, 0, 198, 0, 36, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 286, 0, 156, 0, 13, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 364, 0, 91, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 455, 0, 0, 0]]

theorem tabOK_2_15_3 : ∀ i ∈ range (15 + 1), ∀ j ∈ range (15 + 1),
    tp 2 i (15 - i) 3 j ≤ (tab_2_15_3.getD i []).getD j 0 := by decide +kernel

def tree_2_15_2_1 : BTree :=
  (.leaf 3 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_15_2_2 : BTree :=
  (.leaf 4 [2,1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_15_2_3 : BTree :=
  (.leaf 5 [1,1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_15_2_4 : BTree :=
  (.leaf 1 [1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_15_2_5 : BTree :=
  (.leaf 2520 [48,24,96,1260,120,60] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

/-- `K_2(15, 2) ≥ 309`. -/
theorem lower_2_15_2 : LowerBound 2 15 2 309 := by
  refine lowerBound_of_valid [84, 84, 28, 28, 7, 7, 1, 1] 555 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [15, 15, 2, 3] 15 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [6, 6, 1, 1] 6 :=
    valid_tree vols_2_15_list vols_2_15 [([1, 1, 1], 1), ([15, 15, 2, 3], 15)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_15_2_1 (by decide +kernel)
  have s1 : Valid C [90, 20, 25, 3, 4] 90 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [25, 7, 7, 1, 1] 25 :=
    valid_tree vols_2_15_list vols_2_15 [([1, 1, 1], 1), ([6, 6, 1, 1], 6), ([90, 20, 25, 3, 4], 90)]
      (fun u => ⟨h0 u, h1 u, s1 u, trivial⟩) _ _
      tree_2_15_2_2 (by decide +kernel)
  have s2 : Valid C [105, 123, 27, 33, 4, 5] 375 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [28, 28, 7, 7, 1, 1] 82 :=
    valid_tree vols_2_15_list vols_2_15 [([6, 6, 1, 1], 6), ([25, 7, 7, 1, 1], 25), ([105, 123, 27, 33, 4, 5], 375)]
      (fun u => ⟨h1 u, h2 u, s2 u, trivial⟩) _ _
      tree_2_15_2_3 (by decide +kernel)
  have s3 : Valid C [420, 126, 147, 33, 39, 5, 6] 1230 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h3 _ _ (by decide +kernel) (by decide +kernel)
  have h4 : Valid C [420, 126, 147, 33, 39, 5, 6] 1230 :=
    valid_tree vols_2_15_list vols_2_15 [([420, 126, 147, 33, 39, 5, 6], 1230)]
      (fun u => ⟨s3 u, trivial⟩) _ _
      tree_2_15_2_4 (by decide +kernel)
  have s4 : Valid C [1890, 2478, 681, 909, 187, 255, 30, 42] 18450 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h4 _ _ (by decide +kernel) (by decide +kernel)
  have h5 : Valid C [84, 84, 28, 28, 7, 7, 1, 1] 555 :=
    valid_tree vols_2_15_list vols_2_15 [([1, 1, 1], 1), ([90, 20, 25, 3, 4], 90), ([105, 123, 27, 33, 4, 5], 375), ([28, 28, 7, 7, 1, 1], 82), ([420, 126, 147, 33, 39, 5, 6], 1230), ([1890, 2478, 681, 909, 187, 255, 30, 42], 18450)]
      (fun u => ⟨h0 u, s1 u, s2 u, h3 u, s3 u, s4 u, trivial⟩) _ _
      tree_2_15_2_5 (by decide +kernel)
  exact h5

def tree_2_15_3_1 : BTree :=
  (.leaf 20 [3,1,6] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_15_3_2 : BTree :=
  (.split 4 3
    (.split 3 1
      (.leaf 1000000 [0,37065,161875,14372] [] [46877,82432,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
      (.leaf 1000000 [0,41346,163461,9615] [18269] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
    (.leaf 60 [9,3,10,0] [10] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))

/-- `K_2(15, 3) ≥ 60`. -/
theorem lower_2_15_3 : LowerBound 2 15 3 60 := by
  refine lowerBound_of_valid [30, 11, 11, 4, 4, 1, 1] 30 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [15, 15, 15, 3, 4] 15 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k2 : Valid C [105, 105, 27, 39, 6, 10] 105 :=
    valid_shellT 2 tab_2_15_2 tabOK_2_15_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [33, 33, 9, 12, 2, 3] 33 :=
    valid_tree vols_2_15_list vols_2_15 [([1, 1, 1, 1], 1), ([15, 15, 15, 3, 4], 15), ([105, 105, 27, 39, 6, 10], 105)]
      (fun u => ⟨h0 u, s0 u, s0k2 u, trivial⟩) _ _
      tree_2_15_3_1 (by decide +kernel)
  have s0k3 : Valid C [455, 91, 169, 37, 70, 10, 20] 455 :=
    valid_shellT 3 tab_2_15_3 tabOK_2_15_3 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s1 : Valid C [495, 159, 222, 51, 81, 10, 18] 495 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [30, 11, 11, 4, 4, 1, 1] 30 :=
    valid_tree vols_2_15_list vols_2_15 [([1, 1, 1, 1], 1), ([455, 91, 169, 37, 70, 10, 20], 455), ([33, 33, 9, 12, 2, 3], 33), ([495, 159, 222, 51, 81, 10, 18], 495)]
      (fun u => ⟨h0 u, s0k3 u, h1 u, s1 u, trivial⟩) _ _
      tree_2_15_3_2 (by decide +kernel)
  exact h2

def tree_2_15_5_1 : BTree :=
  (.leaf 6 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_15_5_2 : BTree :=
  (.leaf 7 [2,1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_15_5_3 : BTree :=
  (.split 5 1
    (.split 3 0
      (.split 6 2
        (.split 4 0
          (.split 1 0
            (.split 2 0
              (.split 0 0
                (.leaf 8 [1,1] [] [16,16,16,16,10,8,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
                (.leaf 1 [0,0] [14] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
              (.leaf 1 [0,0] [14] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
            (.leaf 1 [0,0] [14] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
          (.leaf 360 [148,28] [141] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
        (.leaf 1 [1,0] [2] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
      (.leaf 11 [0,1] [27] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
    (.leaf 11 [0,1] [14] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))

/-- `K_2(15, 5) ≥ 9`. -/
theorem lower_2_15_5 : LowerBound 2 15 5 9 := by
  refine lowerBound_of_valid [14, 14, 14, 9, 8, 4, 3, 1, 1] 14 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [15, 15, 15, 15, 15, 5, 6] 15 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [3, 3, 3, 3, 3, 1, 1] 3 :=
    valid_tree vols_2_15_list vols_2_15 [([1, 1, 1, 1, 1, 1], 1), ([15, 15, 15, 15, 15, 5, 6], 15)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_15_5_1 (by decide +kernel)
  have s1 : Valid C [45, 45, 45, 45, 23, 25, 6, 7] 45 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [8, 8, 8, 8, 4, 4, 1, 1] 8 :=
    valid_tree vols_2_15_list vols_2_15 [([1, 1, 1, 1, 1, 1], 1), ([3, 3, 3, 3, 3, 1, 1], 3), ([45, 45, 45, 45, 23, 25, 6, 7], 45)]
      (fun u => ⟨h0 u, h1 u, s1 u, trivial⟩) _ _
      tree_2_15_5_2 (by decide +kernel)
  have s2 : Valid C [120, 120, 120, 72, 76, 30, 33, 7, 8] 120 :=
    valid_shellT 1 tab_2_15_1 tabOK_2_15_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [14, 14, 14, 9, 8, 4, 3, 1, 1] 14 :=
    valid_tree vols_2_15_list vols_2_15 [([8, 8, 8, 8, 4, 4, 1, 1], 8), ([120, 120, 120, 72, 76, 30, 33, 7, 8], 120)]
      (fun u => ⟨h2 u, s2 u, trivial⟩) _ _
      tree_2_15_5_3 (by decide +kernel)
  exact h3

end LeapsInBounds.Proofs.QaryCoveringShellLPQ2N15
