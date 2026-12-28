module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_5(4, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ5N4

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_5_4_list : List (ℕ × ℕ) := [(0, 1), (1, 16), (2, 96), (3, 256), (4, 256)]

theorem vols_5_4 : ∀ p ∈ vols_5_4_list, sphereVol 5 4 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_4_1 : List (List ℕ) :=
   [[0, 16, 0, 0, 0],
    [1, 3, 12, 0, 0],
    [0, 2, 6, 8, 0],
    [0, 0, 3, 9, 4],
    [0, 0, 0, 4, 12]]

theorem tabOK_5_4_1 : ∀ i ∈ range (4 + 1), ∀ j ∈ range (4 + 1),
    tp 5 i (4 - i) 1 j ≤ (tab_5_4_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_4_2 : List (List ℕ) :=
   [[0, 0, 96, 0, 0],
    [0, 12, 36, 48, 0],
    [1, 6, 25, 48, 16],
    [0, 3, 18, 39, 36],
    [0, 0, 6, 36, 54]]

theorem tabOK_5_4_2 : ∀ i ∈ range (4 + 1), ∀ j ∈ range (4 + 1),
    tp 5 i (4 - i) 2 j ≤ (tab_5_4_2.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 3 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_4_3 : List (List ℕ) :=
   [[0, 0, 0, 256, 0],
    [0, 0, 48, 144, 64],
    [0, 8, 48, 104, 96],
    [1, 9, 39, 99, 108],
    [0, 4, 36, 108, 108]]

theorem tabOK_5_4_3 : ∀ i ∈ range (4 + 1), ∀ j ∈ range (4 + 1),
    tp 5 i (4 - i) 3 j ≤ (tab_5_4_3.getD i []).getD j 0 := by decide +kernel

def tree_5_4_1_1 : BTree :=
  (.split 0 0
    (.leaf 2 [28,23,0,3] [] [192,0,0,0,0,0])
    (.leaf 1 [0,0,5,0] [102] [0,0,0,0,0]))

/-- `K_5(4, 1) ≥ 38`. -/
theorem lower_5_4_1 : LowerBound 5 4 1 38 := by
  refine lowerBound_of_valid [102, 60, 35, 15, 6] 582 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [16, 4, 2] 16 :=
    valid_shellT 1 tab_5_4_1 tabOK_5_4_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k2 : Valid C [0, 12, 7, 3] 96 :=
    valid_shellT 2 tab_5_4_2 tabOK_5_4_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k3 : Valid C [0, 0, 8, 10, 4] 256 :=
    valid_shellT 3 tab_5_4_3 tabOK_5_4_3 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [102, 60, 35, 15, 6] 582 :=
    valid_tree vols_5_4_list vols_5_4 [([1, 1], 1), ([16, 4, 2], 16), ([0, 12, 7, 3], 96), ([0, 0, 8, 10, 4], 256)]
      (fun u => ⟨h0 u, s0 u, s0k2 u, s0k3 u, trivial⟩) _ _
      tree_5_4_1_1 (by decide +kernel)
  exact h1

end LeapsInBounds.Proofs.QaryCoveringShellLPQ5N4
