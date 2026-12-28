module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_2(6, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ2N6

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_2_6_list : List (ℕ × ℕ) := [(0, 1), (1, 6), (2, 15), (3, 20), (4, 15), (5, 6), (6, 1)]

theorem vols_2_6 : ∀ p ∈ vols_2_6_list, sphereVol 2 6 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_2_6_1 : List (List ℕ) :=
   [[0, 6, 0, 0, 0, 0, 0],
    [1, 0, 5, 0, 0, 0, 0],
    [0, 2, 0, 4, 0, 0, 0],
    [0, 0, 3, 0, 3, 0, 0],
    [0, 0, 0, 4, 0, 2, 0],
    [0, 0, 0, 0, 5, 0, 1],
    [0, 0, 0, 0, 0, 6, 0]]

theorem tabOK_2_6_1 : ∀ i ∈ range (6 + 1), ∀ j ∈ range (6 + 1),
    tp 2 i (6 - i) 1 j ≤ (tab_2_6_1.getD i []).getD j 0 := by decide +kernel

def tree_2_6_1_1 : BTree :=
  (.leaf 2 [1,1] [] [0,0,0,0,0,0,0])

def tree_2_6_1_2 : BTree :=
  (.leaf 13 [2,4] [] [0,0,0,0,0,0,0])

def tree_2_6_1_3 : BTree :=
  (.leaf 8 [1,2,2] [] [0,0,0,0,0,0,0])

def tree_2_6_1_4 : BTree :=
  (.split 1 0
    (.split 2 1
      (.split 3 5
        (.leaf 2 [0,0,13,0,1,0,0] [] [30,22,97,66,0,0,0,0,0,0])
        (.leaf 1 [0,0,0,1,0,2,0] [3] [0,0,0,0,0,0,0,0,0]))
      (.leaf 10 [42,0,3,0,1,0,4] [14] [21,0,0,0,0,0,0,0]))
    (.split 0 0
      (.split 5 1
        (.split 3 3
          (.split 4 2
            (.leaf 120 [0,0,0,0,0,25,76] [0] [89,217,140,0,0,0,0,0,0,0,0])
            (.leaf 5 [0,10,1,3,0,0,2] [2,0] [0,0,16,0,0,0,0,0,0,0]))
          (.leaf 1 [7,1,0,0,0,2,0] [4,0] [0,8,0,0,0,0,0,0,0]))
        (.leaf 15 [0,0,5,13,0,14,4] [10,0] [0,0,0,0,0,0,0,0]))
      (.split 5 1
        (.split 3 3
          (.split 4 5
            (.leaf 3 [0,0,0,0,0,0,2] [9,0] [2,6,4,0,0,0,0,0,0,0])
            (.leaf 15 [0,0,0,28,0,0,6] [6,33,0] [10,0,0,0,0,0,0,0,0]))
          (.leaf 1 [0,0,0,0,0,2,0] [4,3,8] [0,0,0,0,0,0,0,0]))
        (.leaf 15 [0,0,5,13,0,14,4] [10,0,0] [0,0,0,0,0,0,0]))))

def tree_2_6_1_5 : BTree :=
  (.split 2 3
    (.split 4 2
      (.split 0 0
        (.split 6 0
          (.split 5 2
            (.split 3 3
              (.split 1 1
                (.leaf 1 [0,0,0,0,0,0,0,0,1] [] [37,21,8,10,67,24,43,0,0,0,0,0,0,0])
                (.leaf 9 [0,0,0,0,0,0,0,0,2] [17] [0,2,6,15,20,23,0,0,0,0,0,0,0]))
              (.leaf 7 [30,0,11,0,0,0,0,0,1] [15] [0,0,39,0,0,0,0,0,0,0,0,0]))
            (.split 1 1
              (.leaf 3 [0,0,0,2,0,12,0,0,0] [6] [15,0,33,0,13,0,0,0,0,0,0,0])
              (.leaf 5 [0,0,0,0,0,0,0,0,1] [15,0] [2,0,8,7,0,0,0,0,0,0,0])))
          (.leaf 21 [1,0,0,0,0,6,0,11,2] [18] [13,0,10,0,0,0,0,0,0,0]))
        (.split 2 2
          (.split 3 4
            (.split 1 0
              (.leaf 9 [0,0,0,21,0,0,0,4,1] [0] [178,60,41,0,0,117,0,0,0,0,0,0])
              (.leaf 360 [0,0,0,93,0,0,43,0,50] [410,547] [0,0,132,0,0,0,0,0,0,0,0]))
            (.split 2 1
              (.leaf 5 [0,0,0,0,0,3,0,0,1] [0,0] [16,0,11,0,17,0,0,0,0,0,2])
              (.leaf 7 [0,0,0,0,0,0,0,0,1] [11,15,35] [0,0,0,0,0,0,0,0,0,0])))
          (.leaf 2520 [0,0,0,705,0,0,403,0,302] [1512,5947] [0,0,0,0,0,0,0,0,0])))
      (.split 0 0
        (.split 1 1
          (.leaf 1 [0,0,2,0,0,0,0,1,0] [2] [3,6,0,0,0,0,0,0,0,0])
          (.split 2 2
            (.split 3 1
              (.split 1 2
                (.split 5 2
                  (.leaf 1 [0,0,0,0,0,0,0,2,0] [0,0] [2,15,6,5,13,0,0,0,0,0,0,0,0])
                  (.leaf 1 [0,0,0,0,2,4,0,0,0] [2,0,0] [5,0,5,13,0,0,0,0,0,0,0,0]))
                (.leaf 120 [0,69,0,0,0,0,19,0,14] [367,0,0] [0,0,0,0,0,0,0,0,0,0,0]))
              (.leaf 360 [0,0,417,0,0,0,57,0,43] [302,892,0] [0,186,0,0,0,0,0,0,0,0]))
            (.leaf 5 [0,0,0,0,6,0,2,0,0] [19,5,12] [0,0,0,0,0,0,0,0,0])))
        (.split 1 0
          (.split 2 0
            (.leaf 3 [0,0,0,2,0,12,0,0,0] [0,0] [13,15,0,33,0,0,0,0,0,0])
            (.split 3 5
              (.leaf 2 [0,0,0,9,0,0,0,0,0] [0,0,8] [15,55,0,20,0,0,0,0,0,0])
              (.leaf 1 [17,0,0,0,0,0,0,0,0] [6,9,0,4] [4,0,0,0,0,0,0,0,0])))
          (.split 2 0
            (.leaf 21 [0,0,0,0,0,6,0,11,2] [1,0,0] [10,0,12,0,0,0,0,0,0])
            (.leaf 10000 [0,0,0,2800,0,0,1600,0,1200] [6000,11200,23600,0] [0,0,0,0,0,0,0,0])))))
    (.split 3 2
      (.split 1 1
        (.split 2 4
          (.split 0 0
            (.leaf 9 [0,0,0,44,0,0,0,4,1] [0] [255,87,385,129,0,0,0,0,0,0,0])
            (.leaf 8 [0,0,0,4,0,0,3,0,0] [53,31] [0,0,0,0,0,0,0,0,0,0]))
          (.leaf 5 [5,0,0,2,0,0,2,0,0] [21,0] [0,0,0,0,0,0,0,0,0]))
        (.leaf 360 [0,0,0,0,0,0,57,0,43] [1310,417] [0,0,0,0,0,0,0,0]))
      (.leaf 10000 [36400,0,0,0,0,0,1600,0,1200] [8400,11600] [0,0,0,0,0,0,0])))

def tree_2_6_1_6 : BTree :=
  (.leaf 10000 [493,339,3333,61,895] [] [0,0,0,0,0,0,740])

def tree_2_6_1_7 : BTree :=
  (.split 0 0
    (.split 3 3
      (.leaf 14 [0,6,0,0,0,0,4,2,1] [] [3,0,0,0,0,0,0,0,0])
      (.split 4 1
        (.leaf 10000 [12592,1975,0,0,0,617,0,0,864] [0] [4556,0,0,0,0,0,0,0,0])
        (.leaf 8 [6,18,0,0,0,0,0,0,1] [4,5] [32,0,0,0,0,0,0,0])))
    (.split 2 0
      (.leaf 16 [0,0,0,10,1,0,0,12,0] [0] [13,19,0,0,0,0,0,0])
      (.split 3 5
        (.leaf 36 [0,0,1,0,0,0,12,0,3] [15,58] [12,0,0,0,0,0,0,0])
        (.split 4 2
          (.split 3 6
            (.split 2 1
              (.leaf 360 [0,0,0,0,0,41,0,16,16] [0,0,0] [548,163,436,316,0,0,0,0,0,0])
              (.leaf 2520 [0,0,0,0,0,81,0,0,264] [2967,751,0,9795] [0,0,0,0,0,0,0,0,0]))
            (.leaf 2520 [0,0,0,0,0,270,0,0,0] [2790,0,1080,5040] [0,0,0,0,0,0,0,0]))
          (.leaf 1 [8,0,0,0,0,0,0,0,0] [3,4,6,3] [0,0,0,0,0,0,0])))))

/-- `K_2(6, 1) ≥ 12`. -/
theorem lower_2_6_1 : LowerBound 2 6 1 12 := by
  refine lowerBound_of_valid [11, 8, 6, 4, 3, 2, 2] 50 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [6, 1, 2] 6 :=
    valid_shellT 1 tab_2_6_1 tabOK_2_6_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [4, 1, 1] 4 :=
    valid_tree vols_2_6_list vols_2_6 [([1, 1], 1), ([6, 1, 2], 6)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_2_6_1_1 (by decide +kernel)
  have s1 : Valid C [6, 9, 2, 3] 24 :=
    valid_shellT 1 tab_2_6_1 tabOK_2_6_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [3, 3, 1, 1] 9 :=
    valid_tree vols_2_6_list vols_2_6 [([6, 1, 2], 6), ([6, 9, 2, 3], 24)]
      (fun u => ⟨s0 u, s1 u, trivial⟩) _ _
      tree_2_6_1_2 (by decide +kernel)
  have s2 : Valid C [18, 8, 10, 3, 4] 54 :=
    valid_shellT 1 tab_2_6_1 tabOK_2_6_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [6, 3, 3, 1, 1] 17 :=
    valid_tree vols_2_6_list vols_2_6 [([4, 1, 1], 4), ([3, 3, 1, 1], 9), ([18, 8, 10, 3, 4], 54)]
      (fun u => ⟨h1 u, h2 u, s2 u, trivial⟩) _ _
      tree_2_6_1_3 (by decide +kernel)
  have s3 : Valid C [18, 21, 10, 12, 4, 5] 102 :=
    valid_shellT 1 tab_2_6_1 tabOK_2_6_1 h3 _ _ (by decide +kernel) (by decide +kernel)
  have h4 : Valid C [15, 14, 7, 6, 2, 2] 61 :=
    valid_tree vols_2_6_list vols_2_6 [([1, 1], 1), ([4, 1, 1], 4), ([6, 9, 2, 3], 24), ([3, 3, 1, 1], 9), ([18, 8, 10, 3, 4], 54), ([6, 3, 3, 1, 1], 17), ([18, 21, 10, 12, 4, 5], 102)]
      (fun u => ⟨h0 u, h1 u, s1 u, h2 u, s2 u, h3 u, s3 u, trivial⟩) _ _
      tree_2_6_1_4 (by decide +kernel)
  have s4 : Valid C [84, 50, 52, 27, 28, 10, 12] 366 :=
    valid_shellT 1 tab_2_6_1 tabOK_2_6_1 h4 _ _ (by decide +kernel) (by decide +kernel)
  have h5 : Valid C [17, 13, 9, 6, 4, 2, 2] 72 :=
    valid_tree vols_2_6_list vols_2_6 [([1, 1], 1), ([6, 1, 2], 6), ([4, 1, 1], 4), ([6, 9, 2, 3], 24), ([3, 3, 1, 1], 9), ([6, 3, 3, 1, 1], 17), ([18, 21, 10, 12, 4, 5], 102), ([15, 14, 7, 6, 2, 2], 61), ([84, 50, 52, 27, 28, 10, 12], 366)]
      (fun u => ⟨h0 u, s0 u, h1 u, s1 u, h2 u, h3 u, s3 u, h4 u, s4 u, trivial⟩) _ _
      tree_2_6_1_5 (by decide +kernel)
  have s5 : Valid C [78, 62, 50, 39, 28, 22, 12] 432 :=
    valid_shellT 1 tab_2_6_1 tabOK_2_6_1 h5 _ _ (by decide +kernel) (by decide +kernel)
  have h6 : Valid C [10, 7, 6, 4, 3, 2, 1] 48 :=
    valid_tree vols_2_6_list vols_2_6 [([6, 1, 2], 6), ([18, 8, 10, 3, 4], 54), ([6, 3, 3, 1, 1], 17), ([18, 21, 10, 12, 4, 5], 102), ([78, 62, 50, 39, 28, 22, 12], 432)]
      (fun u => ⟨s0 u, s2 u, h3 u, s3 u, s5 u, trivial⟩) _ _
      tree_2_6_1_6 (by decide +kernel)
  have s6 : Valid C [42, 40, 30, 27, 20, 16, 12] 288 :=
    valid_shellT 1 tab_2_6_1 tabOK_2_6_1 h6 _ _ (by decide +kernel) (by decide +kernel)
  have h7 : Valid C [11, 8, 6, 4, 3, 2, 2] 50 :=
    valid_tree vols_2_6_list vols_2_6 [([1, 1], 1), ([4, 1, 1], 4), ([6, 9, 2, 3], 24), ([6, 3, 3, 1, 1], 17), ([15, 14, 7, 6, 2, 2], 61), ([84, 50, 52, 27, 28, 10, 12], 366), ([17, 13, 9, 6, 4, 2, 2], 72), ([10, 7, 6, 4, 3, 2, 1], 48), ([42, 40, 30, 27, 20, 16, 12], 288)]
      (fun u => ⟨h0 u, h1 u, s1 u, h3 u, h4 u, s4 u, h5 u, h6 u, s6 u, trivial⟩) _ _
      tree_2_6_1_7 (by decide +kernel)
  exact h7

end LeapsInBounds.Proofs.QaryCoveringShellLPQ2N6
