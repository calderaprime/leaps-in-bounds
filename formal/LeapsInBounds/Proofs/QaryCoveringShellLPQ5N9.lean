module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_5(9, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ5N9

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_5_9_list : List (ℕ × ℕ) := [(0, 1), (1, 36), (2, 576), (3, 5376), (4, 32256), (5, 129024), (6, 344064), (7, 589824), (8, 589824), (9, 262144)]

theorem vols_5_9 : ∀ p ∈ vols_5_9_list, sphereVol 5 9 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_9_1 : List (List ℕ) :=
   [[0, 36, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 3, 32, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 6, 28, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 9, 24, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 12, 20, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 15, 16, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 18, 12, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 21, 8, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 24, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 27]]

theorem tabOK_5_9_1 : ∀ i ∈ range (9 + 1), ∀ j ∈ range (9 + 1),
    tp 5 i (9 - i) 1 j ≤ (tab_5_9_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_9_2 : List (List ℕ) :=
   [[0, 0, 576, 0, 0, 0, 0, 0, 0, 0],
    [0, 32, 96, 448, 0, 0, 0, 0, 0, 0],
    [1, 6, 65, 168, 336, 0, 0, 0, 0, 0],
    [0, 3, 18, 99, 216, 240, 0, 0, 0, 0],
    [0, 0, 6, 36, 134, 240, 160, 0, 0, 0],
    [0, 0, 0, 10, 60, 170, 240, 96, 0, 0],
    [0, 0, 0, 0, 15, 90, 207, 216, 48, 0],
    [0, 0, 0, 0, 0, 21, 126, 245, 168, 16],
    [0, 0, 0, 0, 0, 0, 28, 168, 284, 96],
    [0, 0, 0, 0, 0, 0, 0, 36, 216, 324]]

theorem tabOK_5_9_2 : ∀ i ∈ range (9 + 1), ∀ j ∈ range (9 + 1),
    tp 5 i (9 - i) 2 j ≤ (tab_5_9_2.getD i []).getD j 0 := by decide +kernel

def tree_5_9_3_1 : BTree :=
  (.split 5 20
    (.split 1 0
      (.split 0 0
        (.split 4 6
          (.split 3 1
            (.split 2 0
              (.leaf 1 [0,0,1] [] [185,93,33,453,453,8,0,0,0,0,0,0,0,0,0,0])
              (.leaf 14 [0,0,3] [50] [0,0,6,6,2,0,0,0,0,0,0,0,0,0,0]))
            (.leaf 14 [0,0,3] [18] [0,6,6,2,0,0,0,0,0,0,0,0,0,0]))
          (.leaf 5 [15,0,1] [3] [0,0,0,0,0,0,0,0,0,0,0,0,0]))
        (.leaf 1 [0,0,0] [123] [0,0,0,0,0,0,0,0,0,0,0,0]))
      (.leaf 1 [0,0,0] [123] [0,0,0,0,0,0,0,0,0,0,0]))
    (.split 2 0
      (.leaf 4 [0,9,0] [8] [104,0,0,0,0,0,0,0,0,0,0])
      (.leaf 5 [0,0,1] [35,0] [0,0,0,0,0,0,0,0,0,0])))

/-- `K_5(9, 3) ≥ 330`. -/
theorem lower_5_9_3 : LowerBound 5 9 3 330 := by
  refine lowerBound_of_valid [123, 123, 55, 27, 9, 2] 123 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [36, 36, 36, 12, 4] 36 :=
    valid_shellT 1 tab_5_9_1 tabOK_5_9_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k2 : Valid C [576, 576, 240, 120, 42, 10] 576 :=
    valid_shellT 2 tab_5_9_2 tabOK_5_9_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [123, 123, 55, 27, 9, 2] 123 :=
    valid_tree vols_5_9_list vols_5_9 [([1, 1, 1, 1], 1), ([36, 36, 36, 12, 4], 36), ([576, 576, 240, 120, 42, 10], 576)]
      (fun u => ⟨h0 u, s0 u, s0k2 u, trivial⟩) _ _
      tree_5_9_3_1 (by decide +kernel)
  exact h1

end LeapsInBounds.Proofs.QaryCoveringShellLPQ5N9
