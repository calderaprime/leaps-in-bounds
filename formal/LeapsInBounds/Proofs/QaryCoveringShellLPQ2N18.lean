module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_2(18, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ2N18

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_2_18_list : List (ℕ × ℕ) := [(0, 1), (1, 18), (2, 153), (3, 816), (4, 3060), (5, 8568), (6, 18564), (7, 31824), (8, 43758), (9, 48620), (10, 43758), (11, 31824), (12, 18564), (13, 8568), (14, 3060), (15, 816), (16, 153), (17, 18), (18, 1)]

theorem vols_2_18 : ∀ p ∈ vols_2_18_list, sphereVol 2 18 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_2_18_1 : List (List ℕ) :=
   [[0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 8, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 7, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 5, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 3, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0]]

theorem tabOK_2_18_1 : ∀ i ∈ range (18 + 1), ∀ j ∈ range (18 + 1),
    tp 2 i (18 - i) 1 j ≤ (tab_2_18_1.getD i []).getD j 0 := by decide +kernel

def tree_2_18_2_1 : BTree :=
  (.leaf 3 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_2_2 : BTree :=
  (.leaf 4 [1,1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_2_3 : BTree :=
  (.leaf 5 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_2_4 : BTree :=
  (.leaf 6 [1,1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

/-- `K_2(18, 2) ≥ 1702`. -/
theorem lower_2_18_2 : LowerBound 2 18 2 1702 := by
  refine lowerBound_of_valid [120, 36, 36, 8, 8, 1, 1] 418 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [18, 18, 2, 3] 18 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [7, 7, 1, 1] 7 :=
    valid_tree vols_2_18_list vols_2_18 [([1, 1, 1], 1), ([18, 18, 2, 3], 18)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_18_2_1 (by decide +kernel)
  have s1 : Valid C [126, 24, 30, 3, 4] 126 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [34, 8, 8, 1, 1] 34 :=
    valid_tree vols_2_18_list vols_2_18 [([1, 1, 1], 1), ([7, 7, 1, 1], 7), ([126, 24, 30, 3, 4], 126)]
      (fun u => ⟨h0 u, h1 u, s1 u, trivial⟩) _ _
      tree_2_18_2_2 (by decide +kernel)
  have s2 : Valid C [144, 170, 32, 39, 4, 5] 612 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [36, 36, 8, 8, 1, 1] 130 :=
    valid_tree vols_2_18_list vols_2_18 [([34, 8, 8, 1, 1], 34), ([144, 170, 32, 39, 4, 5], 612)]
      (fun u => ⟨h2 u, s2 u, trivial⟩) _ _
      tree_2_18_2_3 (by decide +kernel)
  have s3 : Valid C [648, 172, 200, 39, 46, 5, 6] 2340 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h3 _ _ (by decide +kernel) (by decide +kernel)
  have h4 : Valid C [120, 36, 36, 8, 8, 1, 1] 418 :=
    valid_tree vols_2_18_list vols_2_18 [([34, 8, 8, 1, 1], 34), ([36, 36, 8, 8, 1, 1], 130), ([648, 172, 200, 39, 46, 5, 6], 2340)]
      (fun u => ⟨h2 u, h3 u, s3 u, trivial⟩) _ _
      tree_2_18_2_4 (by decide +kernel)
  exact h4

def tree_2_18_3_1 : BTree :=
  (.leaf 4 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_3_2 : BTree :=
  (.leaf 120 [6,23] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_3_3 : BTree :=
  (.leaf 3 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

/-- `K_2(18, 3) ≥ 282`. -/
theorem lower_2_18_3 : LowerBound 2 18 3 282 := by
  refine lowerBound_of_valid [121, 47, 47, 13, 13, 2, 2] 121 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [18, 18, 18, 3, 4] 18 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [5, 5, 5, 1, 1] 5 :=
    valid_tree vols_2_18_list vols_2_18 [([1, 1, 1, 1], 1), ([18, 18, 18, 3, 4], 18)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_18_3_1 (by decide +kernel)
  have s1 : Valid C [90, 90, 26, 30, 4, 5] 90 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [19, 19, 6, 6, 1, 1] 19 :=
    valid_tree vols_2_18_list vols_2_18 [([18, 18, 18, 3, 4], 18), ([90, 90, 26, 30, 4, 5], 90)]
      (fun u => ⟨s0 u, s1 u, trivial⟩) _ _
      tree_2_18_3_2 (by decide +kernel)
  have s2 : Valid C [342, 121, 134, 33, 38, 5, 6] 342 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [121, 47, 47, 13, 13, 2, 2] 121 :=
    valid_tree vols_2_18_list vols_2_18 [([19, 19, 6, 6, 1, 1], 19), ([342, 121, 134, 33, 38, 5, 6], 342)]
      (fun u => ⟨h2 u, s2 u, trivial⟩) _ _
      tree_2_18_3_3 (by decide +kernel)
  exact h3

def tree_2_18_4_1 : BTree :=
  (.leaf 5 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_4_2 : BTree :=
  (.leaf 360 [12,58] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_4_3 : BTree :=
  (.leaf 14 [3,2,2] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

/-- `K_2(18, 4) ≥ 71`. -/
theorem lower_2_18_4 : LowerBound 2 18 4 71 := by
  refine lowerBound_of_valid [37, 37, 18, 18, 6, 6, 1, 1] 37 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [18, 18, 18, 18, 4, 5] 18 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [4, 4, 4, 4, 1, 1] 4 :=
    valid_tree vols_2_18_list vols_2_18 [([1, 1, 1, 1, 1], 1), ([18, 18, 18, 18, 4, 5], 18)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_18_4_1 (by decide +kernel)
  have s1 : Valid C [72, 72, 72, 27, 30, 5, 6] 72 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [13, 13, 13, 5, 5, 1, 1] 13 :=
    valid_tree vols_2_18_list vols_2_18 [([18, 18, 18, 18, 4, 5], 18), ([72, 72, 72, 27, 30, 5, 6], 72)]
      (fun u => ⟨s0 u, s1 u, trivial⟩) _ _
      tree_2_18_4_2 (by decide +kernel)
  have s2 : Valid C [234, 234, 106, 114, 34, 38, 6, 7] 234 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [37, 37, 18, 18, 6, 6, 1, 1] 37 :=
    valid_tree vols_2_18_list vols_2_18 [([4, 4, 4, 4, 1, 1], 4), ([13, 13, 13, 5, 5, 1, 1], 13), ([234, 234, 106, 114, 34, 38, 6, 7], 234)]
      (fun u => ⟨h1 u, h2 u, s2 u, trivial⟩) _ _
      tree_2_18_4_3 (by decide +kernel)
  exact h3

def tree_2_18_6_1 : BTree :=
  (.leaf 7 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_6_2 : BTree :=
  (.leaf 8 [1,1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_18_6_3 : BTree :=
  (.split 7 0
    (.split 5 1
      (.leaf 9 [0,1,1] [] [6,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
      (.leaf 1 [0,0,0] [10] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
    (.leaf 2520 [1620,720,225] [585] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))

def tree_2_18_6_4 : BTree :=
  (.leaf 10000 [1200,342,171,228,914] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

/-- `K_2(18, 6) ≥ 11`. -/
theorem lower_2_18_6 : LowerBound 2 18 6 11 := by
  refine lowerBound_of_valid [32, 32, 32, 23, 21, 13, 11, 5, 4, 1, 1] 32 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [18, 18, 18, 18, 18, 18, 6, 7] 18 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [3, 3, 3, 3, 3, 3, 1, 1] 3 :=
    valid_tree vols_2_18_list vols_2_18 [([1, 1, 1, 1, 1, 1, 1], 1), ([18, 18, 18, 18, 18, 18, 6, 7], 18)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_18_6_1 (by decide +kernel)
  have s1 : Valid C [54, 54, 54, 54, 54, 28, 30, 7, 8] 54 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [8, 8, 8, 8, 8, 4, 4, 1, 1] 8 :=
    valid_tree vols_2_18_list vols_2_18 [([1, 1, 1, 1, 1, 1, 1], 1), ([3, 3, 3, 3, 3, 3, 1, 1], 3), ([54, 54, 54, 54, 54, 28, 30, 7, 8], 54)]
      (fun u => ⟨h0 u, h1 u, s1 u, trivial⟩) _ _
      tree_2_18_6_2 (by decide +kernel)
  have s2 : Valid C [144, 144, 144, 144, 88, 92, 36, 39, 8, 9] 144 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [17, 17, 17, 17, 11, 10, 5, 4, 1, 1] 17 :=
    valid_tree vols_2_18_list vols_2_18 [([1, 1, 1, 1, 1, 1, 1], 1), ([8, 8, 8, 8, 8, 4, 4, 1, 1], 8), ([144, 144, 144, 144, 88, 92, 36, 39, 8, 9], 144)]
      (fun u => ⟨h0 u, h2 u, s2 u, trivial⟩) _ _
      tree_2_18_6_3 (by decide +kernel)
  have s3 : Valid C [306, 306, 306, 216, 208, 120, 108, 46, 42, 9, 10] 306 :=
    valid_shellT 1 tab_2_18_1 tabOK_2_18_1 h3 _ _ (by decide +kernel) (by decide +kernel)
  have h4 : Valid C [32, 32, 32, 23, 21, 13, 11, 5, 4, 1, 1] 32 :=
    valid_tree vols_2_18_list vols_2_18 [([1, 1, 1, 1, 1, 1, 1], 1), ([3, 3, 3, 3, 3, 3, 1, 1], 3), ([144, 144, 144, 144, 88, 92, 36, 39, 8, 9], 144), ([17, 17, 17, 17, 11, 10, 5, 4, 1, 1], 17), ([306, 306, 306, 216, 208, 120, 108, 46, 42, 9, 10], 306)]
      (fun u => ⟨h0 u, h1 u, s2 u, h3 u, s3 u, trivial⟩) _ _
      tree_2_18_6_4 (by decide +kernel)
  exact h4

end LeapsInBounds.Proofs.QaryCoveringShellLPQ2N18
