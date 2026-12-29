module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# The lower bound `K_3(14, 5) ≥ 60` from shell sums and integer programming over local counts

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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ3N14R5

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_3_14_list : List (ℕ × ℕ) := [(0, 1), (1, 28), (2, 364), (3, 2912), (4, 16016), (5, 64064), (6, 192192), (7, 439296), (8, 768768), (9, 1025024), (10, 1025024), (11, 745472), (12, 372736), (13, 114688), (14, 16384)]

theorem vols_3_14 : ∀ p ∈ vols_3_14_list, sphereVol 3 14 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_3_14_1 : List (List ℕ) :=
   [[0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 2, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 3, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 5, 18, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 6, 16, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 7, 7, 14, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 8, 8, 12, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 10, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 8, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 6, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 14]]

theorem tabOK_3_14_1 : ∀ i ∈ range (14 + 1), ∀ j ∈ range (14 + 1),
    tp 3 i (14 - i) 1 j ≤ (tab_3_14_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_3_14_2 : List (List ℕ) :=
   [[0, 0, 364, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 26, 26, 312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 49, 48, 264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 3, 6, 69, 66, 220, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 6, 12, 86, 80, 180, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 10, 20, 100, 90, 144, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 15, 30, 111, 96, 112, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 21, 42, 119, 98, 84, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 28, 56, 124, 96, 60, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 36, 72, 126, 90, 40, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 45, 90, 125, 80, 24, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 110, 121, 66, 12, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 132, 114, 48, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 156, 104, 26],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 91, 182, 91]]

theorem tabOK_3_14_2 : ∀ i ∈ range (14 + 1), ∀ j ∈ range (14 + 1),
    tp 3 i (14 - i) 2 j ≤ (tab_3_14_2.getD i []).getD j 0 := by decide +kernel

def tree_3_14_5_1_1 : BTree :=
  (.split 4 0
   (.split 6 1
    (.split 1 0
     (.split 2 0
      (.split 3 0
       (.split 0 0
        (.leaf 1 [0,296] [] [8216,8216,8216,8216,1767,8252,2935])
        (.leaf 1 [] [72] []))
       (.leaf 1 [] [72] []))
      (.leaf 1 [] [72] []))
     (.leaf 1 [] [72] []))
    (.split 5 1
     (.split 7 4
      (.split 1 0
       (.split 2 0
        (.split 3 0
         (.split 0 0
          (.split 6 3
           (.leaf 1 [296,296,296] [] [15087,116256,116256,116256,116256,6212,41711,63012])
           (.leaf 36 [9,0,7] [9] [0,0,0,0,3,19,1]))
          (.leaf 1 [] [72,9] []))
         (.leaf 1 [] [72,9] []))
        (.leaf 1 [] [72,9] []))
       (.leaf 1 [] [72,9] []))
      (.leaf 2 [20,3] [8] [0,32]))
     (.split 7 0
      (.split 1 0
       (.split 2 0
        (.split 3 0
         (.split 0 0
          (.split 6 2
           (.leaf 1 [0,0,296] [] [13311,107672,107672,107672,107672,6212,54428,38455])
           (.leaf 1 [] [9,25] []))
          (.leaf 1 [] [72,25,9] []))
         (.leaf 1 [] [72,25,9] []))
        (.leaf 1 [] [72,25,9] []))
       (.leaf 1 [] [72,25,9] []))
      (.leaf 1 [] [4,25,9] []))))
   (.split 7 8
    (.split 5 0
     (.split 4 1
      (.split 1 0
       (.split 2 0
        (.split 3 0
         (.split 0 0
          (.split 6 0
           (.leaf 1 [296,296,296] [] [15087,116256,116256,116256,116256,63012,41711,6212])
           (.split 7 6
            (.split 6 1
             (.leaf 1 [296,0,296] [] [13311,6212,107968,107968,107968,107968,54724,38751])
             (.leaf 120 [0,0,23] [45,0,88] [3]))
            (.leaf 1 [] [4,9,36] [])))
          (.leaf 1 [] [72,36] []))
         (.leaf 1 [] [72,36] []))
        (.leaf 1 [] [72,36] []))
       (.leaf 1 [] [72,36] []))
      (.leaf 1 [] [36] []))
     (.split 7 2
      (.split 5 1
       (.split 4 1
        (.split 1 0
         (.split 2 0
          (.split 3 0
           (.split 0 0
            (.split 6 0
             (.leaf 1 [0,0,296] [] [13311,107672,107672,107672,107672,54428,38455,6212])
             (.split 7 0
              (.split 6 1
               (.leaf 1 [0,0,296] [] [13311,6212,107672,107672,107672,107672,54428,38455])
               (.leaf 1 [] [9,0,25,36] []))
              (.leaf 1 [] [4,9,25,36] [])))
            (.leaf 1 [] [72,25,36] []))
           (.leaf 1 [] [72,25,36] []))
          (.leaf 1 [] [72,25,36] []))
         (.leaf 1 [] [72,25,36] []))
        (.leaf 1 [] [36,25] []))
       (.leaf 1 [] [25,0,36] []))
      (.leaf 1 [] [4,25,36] [])))
    (.leaf 1 [] [4,36] [])))

def tree_3_14_5_1_2 : BTree :=
  (.leaf 1 [] [25] [])

def tree_3_14_5_1 : BTree :=
  (.split 5 2 tree_3_14_5_1_1 tree_3_14_5_1_2)

def tree_3_14_5_2 : BTree :=
  (.leaf 100000 [4297,3906,3125] [] [])

/-- `K_3(14, 5) ≥ 60`. -/
theorem lower_3_14_5 : LowerBound 3 14 5 60 := by
  refine lowerBound_of_valid [68, 68, 68, 43, 32, 16, 9, 3, 1] 68 ?_ (by decide +kernel)
  intro C hC
  have h0 : Valid C [1, 1, 1, 1, 1, 1] 1 := valid_cover hC _ (by decide)
  have s0k1 : Valid C [28, 28, 28, 28, 28, 10, 6] 28 :=
    valid_shellT 1 tab_3_14_1 tabOK_3_14_1 h0 _ _ (by decide +kernel) (by decide +kernel)
  have s0k2 : Valid C [364, 364, 364, 364, 184, 130, 45, 21] 364 :=
    valid_shellT 2 tab_3_14_2 tabOK_3_14_2 h0 _ _ (by decide +kernel) (by decide +kernel)
  have h1 : Valid C [72, 72, 72, 72, 36, 25, 9, 4] 72 :=
    valid_tree vols_3_14_list vols_3_14 [([1, 1, 1, 1, 1, 1], 1), ([28, 28, 28, 28, 28, 10, 6], 28), ([364, 364, 364, 364, 184, 130, 45, 21], 364)]
      (fun u => ⟨h0 u, s0k1 u, s0k2 u, trivial⟩) _ _
      tree_3_14_5_1 (by decide +kernel)
  have s1k1 : Valid C [2016, 2016, 2016, 1224, 932, 467, 268, 91, 32] 2016 :=
    valid_shellT 1 tab_3_14_1 tabOK_3_14_1 h1 _ _ (by decide +kernel) (by decide +kernel)
  have h2 : Valid C [68, 68, 68, 43, 32, 16, 9, 3, 1] 68 :=
    valid_tree vols_3_14_list vols_3_14 [([28, 28, 28, 28, 28, 10, 6], 28), ([72, 72, 72, 72, 36, 25, 9, 4], 72), ([2016, 2016, 2016, 1224, 932, 467, 268, 91, 32], 2016)]
      (fun u => ⟨s0k1 u, h1 u, s1k1 u, trivial⟩) _ _
      tree_3_14_5_2 (by decide +kernel)
  exact h2

end LeapsInBounds.Proofs.QaryCoveringShellLPQ3N14R5
