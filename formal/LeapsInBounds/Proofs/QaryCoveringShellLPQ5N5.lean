module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_5(5, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ5N5

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_5_5_list : List (ℕ × ℕ) := [(0, 1), (1, 20), (2, 160), (3, 640), (4, 1280), (5, 1024)]

theorem vols_5_5 : ∀ p ∈ vols_5_5_list, sphereVol 5 5 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_5_1 : List (List ℕ) :=
   [[0, 20, 0, 0, 0, 0],
    [1, 3, 16, 0, 0, 0],
    [0, 2, 6, 12, 0, 0],
    [0, 0, 3, 9, 8, 0],
    [0, 0, 0, 4, 12, 4],
    [0, 0, 0, 0, 5, 15]]

theorem tabOK_5_5_1 : ∀ i ∈ range (5 + 1), ∀ j ∈ range (5 + 1),
    tp 5 i (5 - i) 1 j ≤ (tab_5_5_1.getD i []).getD j 0 := by decide +kernel

def tree_5_5_1_1 : BTree :=
  (.leaf 2 [1] [] [0,0,0,0,0,0])

def tree_5_5_1_2 : BTree :=
  (.leaf 3 [1,1] [] [0,0,0,0,0,0])

/-- `K_5(5, 1) ≥ 151`. -/
theorem lower_5_5_1 : LowerBound 5 5 1 151 := by
  refine lowerBound_of_valid [20, 12, 4, 1] 74 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [20, 4, 2] 20 :=
    valid_shellT 1 tab_5_5_1 tabOK_5_5_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [10, 2, 1] 10 :=
    valid_tree vols_5_5_list vols_5_5 [([20, 4, 2], 20)]
      (fun u => ⟨s0 u, trivial⟩) _ _
      tree_5_5_1_1 (by decide +kernel)
  have s1 : Valid C [40, 32, 10, 3] 200 :=
    valid_shellT 1 tab_5_5_1 tabOK_5_5_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [20, 12, 4, 1] 74 :=
    valid_tree vols_5_5_list vols_5_5 [([20, 4, 2], 20), ([40, 32, 10, 3], 200)]
      (fun u => ⟨s0 u, s1 u, trivial⟩) _ _
      tree_5_5_1_2 (by decide +kernel)
  exact h2

end LeapsInBounds.Proofs.QaryCoveringShellLPQ5N5
