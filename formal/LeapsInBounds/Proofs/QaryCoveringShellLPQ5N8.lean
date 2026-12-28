module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# Lower bounds for `K_5(8, R)` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ5N8

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_5_8_list : List (ℕ × ℕ) := [(0, 1), (1, 32), (2, 448), (3, 3584), (4, 17920), (5, 57344), (6, 114688), (7, 131072), (8, 65536)]

theorem vols_5_8 : ∀ p ∈ vols_5_8_list, sphereVol 5 8 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_8_1 : List (List ℕ) :=
   [[0, 32, 0, 0, 0, 0, 0, 0, 0],
    [1, 3, 28, 0, 0, 0, 0, 0, 0],
    [0, 2, 6, 24, 0, 0, 0, 0, 0],
    [0, 0, 3, 9, 20, 0, 0, 0, 0],
    [0, 0, 0, 4, 12, 16, 0, 0, 0],
    [0, 0, 0, 0, 5, 15, 12, 0, 0],
    [0, 0, 0, 0, 0, 6, 18, 8, 0],
    [0, 0, 0, 0, 0, 0, 7, 21, 4],
    [0, 0, 0, 0, 0, 0, 0, 8, 24]]

theorem tabOK_5_8_1 : ∀ i ∈ range (8 + 1), ∀ j ∈ range (8 + 1),
    tp 5 i (8 - i) 1 j ≤ (tab_5_8_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_8_2 : List (List ℕ) :=
   [[0, 0, 448, 0, 0, 0, 0, 0, 0],
    [0, 28, 84, 336, 0, 0, 0, 0, 0],
    [1, 6, 57, 144, 240, 0, 0, 0, 0],
    [0, 3, 18, 87, 180, 160, 0, 0, 0],
    [0, 0, 6, 36, 118, 192, 96, 0, 0],
    [0, 0, 0, 10, 60, 150, 180, 48, 0],
    [0, 0, 0, 0, 15, 90, 183, 144, 16],
    [0, 0, 0, 0, 0, 21, 126, 217, 84],
    [0, 0, 0, 0, 0, 0, 28, 168, 252]]

theorem tabOK_5_8_2 : ∀ i ∈ range (8 + 1), ∀ j ∈ range (8 + 1),
    tp 5 i (8 - i) 2 j ≤ (tab_5_8_2.getD i []).getD j 0 := by decide +kernel

def tree_5_8_1_1 : BTree :=
  (.leaf 3 [1,1,1] [] [0,0,0,0,0,0,0,0,0])

/-- `K_5(8, 1) ≥ 11887`. -/
theorem lower_5_8_1 : LowerBound 5 8 1 11887 := by
  refine lowerBound_of_valid [11, 11, 3, 1] 161 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1] 1 := valid_cover hC _ (by decide)
  have s0 : Valid C [32, 4, 2] 32 :=
    valid_shellT 1 tab_5_8_1 tabOK_5_8_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k2 : Valid C [0, 28, 7, 3] 448 :=
    valid_shellT 2 tab_5_8_2 tabOK_5_8_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [11, 11, 3, 1] 161 :=
    valid_tree vols_5_8_list vols_5_8 [([1, 1], 1), ([32, 4, 2], 32), ([0, 28, 7, 3], 448)]
      (fun u => ⟨h0 u, s0 u, s0k2 u, trivial⟩) _ _
      tree_5_8_1_1 (by decide +kernel)
  exact h1

end LeapsInBounds.Proofs.QaryCoveringShellLPQ5N8
