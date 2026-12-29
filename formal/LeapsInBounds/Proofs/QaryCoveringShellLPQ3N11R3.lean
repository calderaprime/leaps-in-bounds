module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# The lower bound `K_3(11, 3) ≥ 116` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ3N11R3

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_3_11_list : List (ℕ × ℕ) := [(0, 1), (1, 22), (2, 220), (3, 1320), (4, 5280), (5, 14784), (6, 29568), (7, 42240), (8, 42240), (9, 28160), (10, 11264), (11, 2048)]

theorem vols_3_11 : ∀ p ∈ vols_3_11_list, sphereVol 3 11 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_3_11_1 : List (List ℕ) :=
   [[0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 2, 18, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 3, 16, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 4, 14, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 5, 12, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 6, 10, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 7, 8, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 8, 6, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11]]

theorem tabOK_3_11_1 : ∀ i ∈ range (11 + 1), ∀ j ∈ range (11 + 1),
    tp 3 i (11 - i) 1 j ≤ (tab_3_11_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_3_11_2 : List (List ℕ) :=
   [[0, 0, 220, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 20, 20, 180, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 37, 36, 144, 0, 0, 0, 0, 0, 0, 0],
    [0, 3, 6, 51, 48, 112, 0, 0, 0, 0, 0, 0],
    [0, 0, 6, 12, 62, 56, 84, 0, 0, 0, 0, 0],
    [0, 0, 0, 10, 20, 70, 60, 60, 0, 0, 0, 0],
    [0, 0, 0, 0, 15, 30, 75, 60, 40, 0, 0, 0],
    [0, 0, 0, 0, 0, 21, 42, 77, 56, 24, 0, 0],
    [0, 0, 0, 0, 0, 0, 28, 56, 76, 48, 12, 0],
    [0, 0, 0, 0, 0, 0, 0, 36, 72, 72, 36, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 45, 90, 65, 20],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 110, 55]]

theorem tabOK_3_11_2 : ∀ i ∈ range (11 + 1), ∀ j ∈ range (11 + 1),
    tp 3 i (11 - i) 2 j ≤ (tab_3_11_2.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 3 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_3_11_3 : List (List ℕ) :=
   [[0, 0, 0, 1320, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 180, 180, 960, 0, 0, 0, 0, 0, 0, 0],
    [0, 18, 36, 306, 288, 672, 0, 0, 0, 0, 0, 0],
    [1, 3, 51, 97, 384, 336, 448, 0, 0, 0, 0, 0],
    [0, 4, 12, 96, 172, 420, 336, 280, 0, 0, 0, 0],
    [0, 0, 10, 30, 150, 250, 420, 300, 160, 0, 0, 0],
    [0, 0, 0, 20, 60, 210, 320, 390, 240, 80, 0, 0],
    [0, 0, 0, 0, 35, 105, 273, 371, 336, 168, 32, 0],
    [0, 0, 0, 0, 0, 56, 168, 336, 392, 264, 96, 8],
    [0, 0, 0, 0, 0, 0, 84, 252, 396, 372, 180, 36],
    [0, 0, 0, 0, 0, 0, 0, 120, 360, 450, 300, 90],
    [0, 0, 0, 0, 0, 0, 0, 0, 165, 495, 495, 165]]

theorem tabOK_3_11_3 : ∀ i ∈ range (11 + 1), ∀ j ∈ range (11 + 1),
    tp 3 i (11 - i) 3 j ≤ (tab_3_11_3.getD i []).getD j 0 := by decide +kernel

def tree_3_11_3_1 : BTree :=
  (.split 3 3
   (.leaf 60 [1,6] [] [6])
   (.leaf 1 [] [6] []))

def tree_3_11_3_2 : BTree :=
  (.split 1 0
   (.split 4 0
    (.split 2 1
     (.split 0 0
      (.split 3 0
       (.split 6 18
        (.leaf 5 [0,0,0,0,2] [] [2,3,87,55,12])
        (.leaf 1 [9,0,0,6] [2] [16,0,0,0,62]))
       (.split 2 0
        (.leaf 3 [0,0,0,2,1] [1] [15,0,0,2])
        (.leaf 10 [0,0,1,20] [50,18] [])))
      (.leaf 1 [] [185] []))
     (.leaf 10 [0,0,1,20] [50] []))
    (.split 2 0
     (.split 4 4
      (.split 0 0
       (.split 3 1
        (.leaf 3 [0,0,0,3,1] [] [5,20,4,23,20])
        (.leaf 16 [0,0,1,26,2] [8] [0,0,0,10]))
       (.leaf 1 [] [185,16] []))
      (.split 6 16
       (.split 0 0
        (.leaf 10000 [44400,800,1300] [] [86400,6000,3200])
        (.leaf 1 [] [185,16] []))
       (.leaf 10000 [0,2818,795] [4100,20236] [0,56160])))
     (.split 6 16
      (.split 0 0
       (.split 4 1
        (.leaf 20 [0,0,3] [60] [16,260,20])
        (.leaf 10 [0,0,1,20] [8,50] []))
       (.leaf 1 [] [185,57,16] []))
      (.leaf 10000 [0,0,795,28182] [4100,58344,14596] [84386]))))
   (.leaf 3 [0,0,0,0,1] [49] []))

def tree_3_11_3_3 : BTree :=
  (.leaf 2520 [1488,17,125,173,180] [] [])

/-- `K_3(11, 3) ≥ 116`. -/
theorem lower_3_11_3 : LowerBound 3 11 3 116 := by
  refine lowerBound_of_valid [181, 120, 73, 44, 23, 11, 4, 1] 339 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0k1 : Valid C [22, 22, 22, 6, 4] 22 :=
    valid_shellT 1 tab_3_11_1 tabOK_3_11_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k2 : Valid C [220, 220, 76, 60, 18, 10] 220 :=
    valid_shellT 2 tab_3_11_2 tabOK_3_11_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [23, 23, 8, 6, 2, 1] 23 :=
    valid_tree vols_3_11_list vols_3_11 [([22, 22, 22, 6, 4], 22), ([220, 220, 76, 60, 18, 10], 220)]
      (fun u => ⟨s0k1 u, s0k2 u, trivial⟩) _ _
      tree_3_11_3_1 (by decide +kernel)
  have s0k3 : Valid C [1320, 360, 360, 152, 112, 40, 20] 1320 :=
    valid_shellT 3 tab_3_11_3 tabOK_3_11_3 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s1k1 : Valid C [506, 206, 170, 74, 46, 15, 6] 506 :=
    valid_shellT 1 tab_3_11_1 tabOK_3_11_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [185, 85, 57, 29, 16, 6, 2] 185 :=
    valid_tree vols_3_11_list vols_3_11 [([1, 1, 1, 1], 1), ([220, 220, 76, 60, 18, 10], 220), ([1320, 360, 360, 152, 112, 40, 20], 1320), ([23, 23, 8, 6, 2, 1], 23), ([506, 206, 170, 74, 46, 15, 6], 506)]
      (fun u => ⟨h0 u, s0k2 u, s0k3 u, h1 u, s1k1 u, trivial⟩) _ _
      tree_3_11_3_2 (by decide +kernel)
  have s2k1 : Valid C [1870, 1410, 806, 514, 264, 134, 48, 14] 4070 :=
    valid_shellT 1 tab_3_11_1 tabOK_3_11_1 h2 _ _ (by decide +kernel) (by decide +kernel)
  have h3 : Valid C [181, 120, 73, 44, 23, 11, 4, 1] 339 :=
    valid_tree vols_3_11_list vols_3_11 [([1, 1, 1, 1], 1), ([1320, 360, 360, 152, 112, 40, 20], 1320), ([506, 206, 170, 74, 46, 15, 6], 506), ([185, 85, 57, 29, 16, 6, 2], 185), ([1870, 1410, 806, 514, 264, 134, 48, 14], 4070)]
      (fun u => ⟨h0 u, s0k3 u, s1k1 u, h2 u, s2k1 u, trivial⟩) _ _
      tree_3_11_3_3 (by decide +kernel)
  exact h3

end LeapsInBounds.Proofs.QaryCoveringShellLPQ3N11R3
