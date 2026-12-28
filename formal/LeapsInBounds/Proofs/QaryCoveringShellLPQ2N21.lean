module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_2(21, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ2N21

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_2_21_list : List (ℕ × ℕ) := [(0, 1), (1, 21), (2, 210), (3, 1330), (4, 5985), (5, 20349), (6, 54264), (7, 116280), (8, 203490), (9, 293930), (10, 352716), (11, 352716), (12, 293930), (13, 203490), (14, 116280), (15, 54264), (16, 20349), (17, 5985), (18, 1330), (19, 210), (20, 21), (21, 1)]

theorem vols_2_21 : ∀ p ∈ vols_2_21_list, sphereVol 2 21 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_2_21_1 : List (List ℕ) :=
   [[0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 8, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 7, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 5, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 3, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0]]

theorem tabOK_2_21_1 : ∀ i ∈ range (21 + 1), ∀ j ∈ range (21 + 1),
    tp 2 i (21 - i) 1 j ≤ (tab_2_21_1.getD i []).getD j 0 := by decide +kernel

def tree_2_21_5_1 : BTree :=
  (.leaf 6 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_21_5_2 : BTree :=
  (.leaf 7 [5,1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_21_5_3 : BTree :=
  (.leaf 8 [4,1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

/-- `K_2(21, 5) ≥ 85`. -/
theorem lower_2_21_5 : LowerBound 2 21 5 85 := by
  refine lowerBound_of_valid [41, 41, 41, 23, 23, 7, 7, 1, 1] 41 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [21, 21, 21, 21, 21, 5, 6] 21 :=
    valid_shellT 1 tab_2_21_1 tabOK_2_21_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [4, 4, 4, 4, 4, 1, 1] 4 :=
    valid_tree vols_2_21_list vols_2_21 [([1, 1, 1, 1, 1, 1], 1), ([21, 21, 21, 21, 21, 5, 6], 21)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_21_5_1 (by decide +kernel)
  have s1 : Valid C [84, 84, 84, 84, 33, 36, 6, 7] 84 :=
    valid_shellT 1 tab_2_21_1 tabOK_2_21_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [14, 14, 14, 14, 6, 6, 1, 1] 14 :=
    valid_tree vols_2_21_list vols_2_21 [([1, 1, 1, 1, 1, 1], 1), ([4, 4, 4, 4, 4, 1, 1], 4), ([84, 84, 84, 84, 33, 36, 6, 7], 84)]
      (fun u => ⟨h0 u, h1 u, s1 u, trivial⟩) _ _
      tree_2_21_5_2 (by decide +kernel)
  have s2 : Valid C [294, 294, 294, 150, 158, 46, 51, 7, 8] 294 :=
    valid_shellT 1 tab_2_21_1 tabOK_2_21_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [41, 41, 41, 23, 23, 7, 7, 1, 1] 41 :=
    valid_tree vols_2_21_list vols_2_21 [([4, 4, 4, 4, 4, 1, 1], 4), ([14, 14, 14, 14, 6, 6, 1, 1], 14), ([294, 294, 294, 150, 158, 46, 51, 7, 8], 294)]
      (fun u => ⟨h1 u, h2 u, s2 u, trivial⟩) _ _
      tree_2_21_5_3 (by decide +kernel)
  exact h3

def tree_2_21_7_1 : BTree :=
  (.leaf 8 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_21_7_2 : BTree :=
  (.leaf 9 [1,1] [] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

def tree_2_21_7_3 : BTree :=
  (.split 6 1
    (.split 8 0
      (.leaf 120 [0,18,11] [] [33,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
      (.leaf 2520 [1374,801,190] [687] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))
    (.leaf 1 [0,0,0] [10] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]))

/-- `K_2(21, 7) ≥ 13`. -/
theorem lower_2_21_7 : LowerBound 2 21 7 13 := by
  refine lowerBound_of_valid [17, 17, 17, 17, 17, 11, 10, 5, 4, 1, 1] 17 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1, 1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [21, 21, 21, 21, 21, 21, 21, 7, 8] 21 :=
    valid_shellT 1 tab_2_21_1 tabOK_2_21_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [3, 3, 3, 3, 3, 3, 3, 1, 1] 3 :=
    valid_tree vols_2_21_list vols_2_21 [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([21, 21, 21, 21, 21, 21, 21, 7, 8], 21)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_21_7_1 (by decide +kernel)
  have s1 : Valid C [63, 63, 63, 63, 63, 63, 33, 35, 8, 9] 63 :=
    valid_shellT 1 tab_2_21_1 tabOK_2_21_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [8, 8, 8, 8, 8, 8, 4, 4, 1, 1] 8 :=
    valid_tree vols_2_21_list vols_2_21 [([3, 3, 3, 3, 3, 3, 3, 1, 1], 3), ([63, 63, 63, 63, 63, 63, 33, 35, 8, 9], 63)]
      (fun u => ⟨h1 u, s1 u, trivial⟩) _ _
      tree_2_21_7_2 (by decide +kernel)
  have s2 : Valid C [168, 168, 168, 168, 168, 104, 108, 42, 45, 9, 10] 168 :=
    valid_shellT 1 tab_2_21_1 tabOK_2_21_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [17, 17, 17, 17, 17, 11, 10, 5, 4, 1, 1] 17 :=
    valid_tree vols_2_21_list vols_2_21 [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([8, 8, 8, 8, 8, 8, 4, 4, 1, 1], 8), ([168, 168, 168, 168, 168, 104, 108, 42, 45, 9, 10], 168)]
      (fun u => ⟨h0 u, h2 u, s2 u, trivial⟩) _ _
      tree_2_21_7_3 (by decide +kernel)
  exact h3

end LeapsInBounds.Proofs.QaryCoveringShellLPQ2N21
