module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_4(6, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ4N6

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_4_6_list : List (ℕ × ℕ) := [(0, 1), (1, 18), (2, 135), (3, 540), (4, 1215), (5, 1458), (6, 729)]

theorem vols_4_6 : ∀ p ∈ vols_4_6_list, sphereVol 4 6 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_6_1 : List (List ℕ) :=
   [[0, 18, 0, 0, 0, 0, 0],
    [1, 2, 15, 0, 0, 0, 0],
    [0, 2, 4, 12, 0, 0, 0],
    [0, 0, 3, 6, 9, 0, 0],
    [0, 0, 0, 4, 8, 6, 0],
    [0, 0, 0, 0, 5, 10, 3],
    [0, 0, 0, 0, 0, 6, 12]]

theorem tabOK_4_6_1 : ∀ i ∈ range (6 + 1), ∀ j ∈ range (6 + 1),
    tp 4 i (6 - i) 1 j ≤ (tab_4_6_1.getD i []).getD j 0 := by decide +kernel

def tree_4_6_3_1 : BTree :=
  (.leaf 4 [3,1] [] [0,0,0,0,0,0,0])

def tree_4_6_3_2 : BTree :=
  (.split 2 1
    (.leaf 5 [1] [] [2,0,0,0,0,0,0,0])
    (.leaf 1 [0] [12] [0,0,0,0,0,0,0]))

def tree_4_6_3_3 : BTree :=
  (.split 1 0
    (.split 2 0
      (.split 5 4
        (.split 5 1
          (.leaf 21 [54,20,0,2] [] [18,0,0,0,0,0,0,0,0,0,0])
          (.split 3 1
            (.leaf 24 [0,118,0,1] [18] [54,0,196,72,0,0,0,0,0,0,0])
            (.leaf 2520 [0,0,0,272] [9398,0] [3120,0,0,0,0,0,0,0,0,0])))
        (.leaf 1 [0,6,0,0] [2] [6,0,0,0,0,0,0,0,0]))
      (.leaf 1 [0,0,2,0] [2] [6,0,0,0,0,0,0,0]))
    (.leaf 15 [0,0,0,1] [294] [0,0,0,0,0,0,0]))

def tree_4_6_3_4 : BTree :=
  (.split 4 1
    (.split 1 1
      (.split 0 0
        (.split 5 1
          (.leaf 2520 [0,68,88] [] [24,1440,1064,416,0,0,0,0,0,0,0])
          (.leaf 10000 [2972,225,360] [540] [0,992,0,0,0,0,0,0,0,0]))
        (.leaf 24 [0,0,1] [132] [0,0,0,0,0,0,0,0,0]))
      (.leaf 1 [0,0,0] [21] [0,0,0,0,0,0,0,0]))
    (.split 1 0
      (.leaf 10000 [2972,225,360] [0] [992,0,0,0,0,0,0,0])
      (.leaf 1 [0,0,0] [27,7] [0,0,0,0,0,0,0])))

def tree_4_6_3_5 : BTree :=
  (.split 4 0
    (.split 5 5
      (.leaf 360 [0,8,0,12] [] [104,104,0,0,0,0,0,0,0])
      (.leaf 16 [0,5,3,0] [21] [0,0,0,0,0,0,0,0]))
    (.split 5 4
      (.split 4 1
        (.leaf 360 [0,8,0,12] [0] [104,104,0,0,0,0,0,0,0])
        (.leaf 10000 [5956,0,407,282] [1191,0] [0,0,0,0,0,0,0,0]))
      (.leaf 4 [10,0,1,0] [6,8] [0,0,0,0,0,0,0])))

/-- `K_4(6, 3) ≥ 8`. -/
theorem lower_4_6_3 : LowerBound 4 6 3 8 := by
  refine lowerBound_of_valid [17, 14, 10, 7, 4, 2, 1] 24 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [18, 18, 18, 9, 4] 18 :=
    valid_shellT 1 tab_4_6_1 tabOK_4_6_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [6, 6, 6, 3, 1] 6 :=
    valid_tree vols_4_6_list vols_4_6 [([1, 1, 1, 1], 1), ([18, 18, 18, 9, 4], 18)]
      (fun u => ⟨h0 u, s0 u, trivial⟩) _ _
      tree_4_6_3_1 (by decide +kernel)
  have s1 : Valid C [108, 108, 72, 45, 20, 5] 108 :=
    valid_shellT 1 tab_4_6_1 tabOK_4_6_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [22, 22, 14, 9, 4, 1] 22 :=
    valid_tree vols_4_6_list vols_4_6 [([108, 108, 72, 45, 20, 5], 108)]
      (fun u => ⟨s1 u, trivial⟩) _ _
      tree_4_6_3_2 (by decide +kernel)
  have s2 : Valid C [396, 276, 208, 132, 74, 30, 6] 396 :=
    valid_shellT 1 tab_4_6_1 tabOK_4_6_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [46, 38, 30, 18, 8, 2, 1] 46 :=
    valid_tree vols_4_6_list vols_4_6 [([1, 1, 1, 1], 1), ([6, 6, 6, 3, 1], 6), ([22, 22, 14, 9, 4, 1], 22), ([396, 276, 208, 132, 74, 30, 6], 396)]
      (fun u => ⟨h0 u, h1 u, h2 u, s2 u, trivial⟩) _ _
      tree_4_6_3_3 (by decide +kernel)
  have s3 : Valid C [684, 572, 412, 270, 148, 63, 24] 828 :=
    valid_shellT 1 tab_4_6_1 tabOK_4_6_1 h3 _ _ (by decide +kernel) (by decide +kernel)
  have h4 : Valid C [34, 27, 20, 13, 7, 3, 1] 40 :=
    valid_tree vols_4_6_list vols_4_6 [([1, 1, 1, 1], 1), ([396, 276, 208, 132, 74, 30, 6], 396), ([684, 572, 412, 270, 148, 63, 24], 828)]
      (fun u => ⟨h0 u, s2 u, s3 u, trivial⟩) _ _
      tree_4_6_3_4 (by decide +kernel)
  have s4 : Valid C [486, 388, 290, 201, 126, 68, 30] 720 :=
    valid_shellT 1 tab_4_6_1 tabOK_4_6_1 h4 _ _ (by decide +kernel) (by decide +kernel)
  have h5 : Valid C [17, 14, 10, 7, 4, 2, 1] 24 :=
    valid_tree vols_4_6_list vols_4_6 [([1, 1, 1, 1], 1), ([22, 22, 14, 9, 4, 1], 22), ([46, 38, 30, 18, 8, 2, 1], 46), ([486, 388, 290, 201, 126, 68, 30], 720)]
      (fun u => ⟨h0 u, h2 u, h3 u, s4 u, trivial⟩) _ _
      tree_4_6_3_5 (by decide +kernel)
  exact h5

end LeapsInBounds.Proofs.QaryCoveringShellLPQ4N6
