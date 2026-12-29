module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# The lower bound `K_3(9, 2) ≥ 130` from shell sums and integer programming over local counts

The theorem derives a chain of local inequalities `r ≤ ∑ i, l[i] * A_u(i)` (`A_u(i)` = number of
codewords at distance `i` from the word `u`) with the rules of
`LeapsInBounds.Proofs.QaryCoveringShellLP`: the covering inequality (`valid_cover`), the sum of an
inequality over the spheres around each word (`valid_shellT`, radii 1 to 3), and integer steps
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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ3N9R2

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_3_9_list : List (ℕ × ℕ) := [(0, 1), (1, 18), (2, 144), (3, 672), (4, 2016), (5, 4032), (6, 5376), (7, 4608), (8, 2304), (9, 512)]

theorem vols_3_9 : ∀ p ∈ vols_3_9_list, sphereVol 3 9 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_3_9_1 : List (List ℕ) :=
   [[0, 18, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 16, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 2, 14, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 3, 12, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 4, 10, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 5, 8, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 6, 6, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 7, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 8, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 9]]

theorem tabOK_3_9_1 : ∀ i ∈ range (9 + 1), ∀ j ∈ range (9 + 1),
    tp 3 i (9 - i) 1 j ≤ (tab_3_9_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_3_9_2 : List (List ℕ) :=
   [[0, 0, 144, 0, 0, 0, 0, 0, 0, 0],
    [0, 16, 16, 112, 0, 0, 0, 0, 0, 0],
    [1, 2, 29, 28, 84, 0, 0, 0, 0, 0],
    [0, 3, 6, 39, 36, 60, 0, 0, 0, 0],
    [0, 0, 6, 12, 46, 40, 40, 0, 0, 0],
    [0, 0, 0, 10, 20, 50, 40, 24, 0, 0],
    [0, 0, 0, 0, 15, 30, 51, 36, 12, 0],
    [0, 0, 0, 0, 0, 21, 42, 49, 28, 4],
    [0, 0, 0, 0, 0, 0, 28, 56, 44, 16],
    [0, 0, 0, 0, 0, 0, 0, 36, 72, 36]]

theorem tabOK_3_9_2 : ∀ i ∈ range (9 + 1), ∀ j ∈ range (9 + 1),
    tp 3 i (9 - i) 2 j ≤ (tab_3_9_2.getD i []).getD j 0 := by decide +kernel

def tree_3_9_2_1 : BTree :=
  (.leaf 3 [1,2] [] [])

def tree_3_9_2_2 : BTree :=
  (.split 2 1
   (.leaf 24 [1,0,0,3] [] [16])
   (.leaf 12 [0,2,3] [11] []))

def tree_3_9_2_3 : BTree :=
  (.leaf 5 [2,3,1] [] [])

/-- `K_3(9, 2) ≥ 130`. -/
theorem lower_3_9_2 : LowerBound 3 9 2 130 := by
  refine lowerBound_of_valid [55, 37, 17, 9, 3, 1] 127 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0k1 : Valid C [18, 18, 4, 3] 18 :=
    valid_shellT 1 tab_3_9_1 tabOK_3_9_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [13, 13, 3, 2] 13 :=
    valid_tree vols_3_9_list vols_3_9 [([1, 1, 1], 1), ([18, 18, 4, 3], 18)]
      (fun u => ⟨h0 u, s0k1 u, trivial⟩) _ _
      tree_3_9_2_1 (by decide +kernel)
  have s0k2 : Valid C [144, 32, 32, 9, 6] 144 :=
    valid_shellT 2 tab_3_9_2 tabOK_3_9_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s1k1 : Valid C [234, 74, 60, 15, 8] 234 :=
    valid_shellT 1 tab_3_9_1 tabOK_3_9_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [30, 10, 7, 2, 1] 30 :=
    valid_tree vols_3_9_list vols_3_9 [([18, 18, 4, 3], 18), ([144, 32, 32, 9, 6], 144), ([13, 13, 3, 2], 13), ([234, 74, 60, 15, 8], 234)]
      (fun u => ⟨s0k1 u, s0k2 u, h1 u, s1k1 u, trivial⟩) _ _
      tree_3_9_2_2 (by decide +kernel)
  have s2k1 : Valid C [180, 152, 62, 39, 12, 5] 540 :=
    valid_shellT 1 tab_3_9_1 tabOK_3_9_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [55, 37, 17, 9, 3, 1] 127 :=
    valid_tree vols_3_9_list vols_3_9 [([1, 1, 1], 1), ([30, 10, 7, 2, 1], 30), ([180, 152, 62, 39, 12, 5], 540)]
      (fun u => ⟨h0 u, h2 u, s2k1 u, trivial⟩) _ _
      tree_3_9_2_3 (by decide +kernel)
  exact h3

end LeapsInBounds.Proofs.QaryCoveringShellLPQ3N9R2
