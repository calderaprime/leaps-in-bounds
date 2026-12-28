module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_4(10, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ4N10

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_4_10_list : List (ℕ × ℕ) := [(0, 1), (1, 30), (2, 405), (3, 3240), (4, 17010), (5, 61236), (6, 153090), (7, 262440), (8, 295245), (9, 196830), (10, 59049)]

theorem vols_4_10 : ∀ p ∈ vols_4_10_list, sphereVol 4 10 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_10_1 : List (List ℕ) :=
   [[0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 27, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 4, 24, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 6, 21, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 8, 18, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 10, 15, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 12, 12, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 14, 9, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 16, 6, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 18, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 20]]

theorem tabOK_4_10_1 : ∀ i ∈ range (10 + 1), ∀ j ∈ range (10 + 1),
    tp 4 i (10 - i) 1 j ≤ (tab_4_10_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_10_2 : List (List ℕ) :=
   [[0, 0, 405, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 27, 54, 324, 0, 0, 0, 0, 0, 0, 0],
    [1, 4, 52, 96, 252, 0, 0, 0, 0, 0, 0],
    [0, 3, 12, 75, 126, 189, 0, 0, 0, 0, 0],
    [0, 0, 6, 24, 96, 144, 135, 0, 0, 0, 0],
    [0, 0, 0, 10, 40, 115, 150, 90, 0, 0, 0],
    [0, 0, 0, 0, 15, 60, 132, 144, 54, 0, 0],
    [0, 0, 0, 0, 0, 21, 84, 147, 126, 27, 0],
    [0, 0, 0, 0, 0, 0, 28, 112, 160, 96, 9],
    [0, 0, 0, 0, 0, 0, 0, 36, 144, 171, 54],
    [0, 0, 0, 0, 0, 0, 0, 0, 45, 180, 180]]

theorem tabOK_4_10_2 : ∀ i ∈ range (10 + 1), ∀ j ∈ range (10 + 1),
    tp 4 i (10 - i) 2 j ≤ (tab_4_10_2.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 3 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_4_10_3 : List (List ℕ) :=
   [[0, 0, 0, 3240, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 324, 648, 2268, 0, 0, 0, 0, 0, 0],
    [0, 24, 96, 600, 1008, 1512, 0, 0, 0, 0, 0],
    [1, 6, 75, 260, 819, 1134, 945, 0, 0, 0, 0],
    [0, 4, 24, 156, 464, 972, 1080, 540, 0, 0, 0],
    [0, 0, 10, 60, 270, 680, 1050, 900, 270, 0, 0],
    [0, 0, 0, 20, 120, 420, 880, 1044, 648, 108, 0],
    [0, 0, 0, 0, 35, 210, 609, 1036, 945, 378, 27],
    [0, 0, 0, 0, 0, 56, 336, 840, 1120, 744, 144],
    [0, 0, 0, 0, 0, 0, 84, 504, 1116, 1104, 432],
    [0, 0, 0, 0, 0, 0, 0, 120, 720, 1440, 960]]

theorem tabOK_4_10_3 : ∀ i ∈ range (10 + 1), ∀ j ∈ range (10 + 1),
    tp 4 i (10 - i) 3 j ≤ (tab_4_10_3.getD i []).getD j 0 := by decide +kernel

def tree_4_10_2_1 : BTree :=
  (.split 5 140
    (.split 4 54
      (.split 1 0
        (.leaf 14 [34,2,0,3] [] [16,0,2,0,0,0,0,0,0,0,0,0,0,0])
        (.split 3 0
          (.split 1 1
            (.split 2 0
              (.leaf 1 [0,0,0,1] [0] [91,249,64,22,8,0,0,0,0,0,0,0,0,0,0,0])
              (.leaf 14 [0,0,0,3] [46,78] [0,0,0,2,0,0,0,0,0,0,0,0,0,0,0]))
            (.leaf 14 [0,0,0,3] [68,0] [0,0,2,0,0,0,0,0,0,0,0,0,0,0]))
          (.leaf 15 [0,0,1,3] [9,72] [0,0,0,0,0,0,0,0,0,0,0,0,0])))
      (.leaf 360 [0,122,0,72] [144] [0,0,0,0,0,0,0,0,0,0,0,0]))
    (.split 0 0
      (.split 1 0
        (.leaf 15 [0,3,1,3] [0] [18,0,0,0,0,0,0,0,0,0,0,0,0])
        (.split 2 0
          (.leaf 2520 [0,0,1213,280] [0,2240] [29661,408105,0,0,0,0,0,0,0,0,0,0,0])
          (.leaf 15 [0,0,1,3] [18,72,0] [0,0,0,0,0,0,0,0,0,0,0,0])))
      (.leaf 5 [0,0,0,1] [165,0] [0,0,0,0,0,0,0,0,0,0,0])))

/-- `K_4(10, 2) ≥ 2406`. -/
theorem lower_4_10_2 : LowerBound 4 10 2 2406 := by
  refine lowerBound_of_valid [33, 75, 29, 18, 6, 2] 681 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [30, 30, 6, 3] 30 :=
    valid_shellT 1 tab_4_10_1 tabOK_4_10_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k2 : Valid C [405, 81, 57, 15, 6] 405 :=
    valid_shellT 2 tab_4_10_2 tabOK_4_10_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k3 : Valid C [0, 324, 120, 82, 28, 10] 3240 :=
    valid_shellT 3 tab_4_10_3 tabOK_4_10_3 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [33, 75, 29, 18, 6, 2] 681 :=
    valid_tree vols_4_10_list vols_4_10 [([1, 1, 1], 1), ([30, 30, 6, 3], 30), ([405, 81, 57, 15, 6], 405), ([0, 324, 120, 82, 28, 10], 3240)]
      (fun u => ⟨h0 u, s0 u, s0k2 u, s0k3 u, trivial⟩) _ _
      tree_4_10_2_1 (by decide +kernel)
  exact h1

end LeapsInBounds.Proofs.QaryCoveringShellLPQ4N10
