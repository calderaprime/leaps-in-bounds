module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringShellLP

/-!
# The lower bound `K_5(7, 1) ≥ 2696` from shell sums and integer programming over local counts

The theorem derives a chain of local inequalities `r ≤ ∑ i, l[i] * A_u(i)` (`A_u(i)` = number of
codewords at distance `i` from the word `u`) with the rules of
`LeapsInBounds.Proofs.QaryCoveringShellLP`: the covering inequality (`valid_cover`), the sum of an
inequality over the spheres of a fixed radius around each word (`valid_shellT`), and integer steps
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

namespace LeapsInBounds.Proofs.QaryCoveringShellLPQ5N7R1

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringShellLP Finset

/-- Upper bounds on the counts: the sphere sizes. -/
def vols_5_7_list : List (ℕ × ℕ) := [(0, 1), (1, 28), (2, 336), (3, 2240), (4, 8960), (5, 21504), (6, 28672), (7, 16384)]

theorem vols_5_7 : ∀ p ∈ vols_5_7_list, sphereVol 5 7 p.1 ≤ p.2 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 1 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_7_1 : List (List ℕ) :=
   [[0, 28, 0, 0, 0, 0, 0, 0],
    [1, 3, 24, 0, 0, 0, 0, 0],
    [0, 2, 6, 20, 0, 0, 0, 0],
    [0, 0, 3, 9, 16, 0, 0, 0],
    [0, 0, 0, 4, 12, 12, 0, 0],
    [0, 0, 0, 0, 5, 15, 8, 0],
    [0, 0, 0, 0, 0, 6, 18, 4],
    [0, 0, 0, 0, 0, 0, 7, 21]]

theorem tabOK_5_7_1 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 5 i (7 - i) 1 j ≤ (tab_5_7_1.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 2 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_7_2 : List (List ℕ) :=
   [[0, 0, 336, 0, 0, 0, 0, 0],
    [0, 24, 72, 240, 0, 0, 0, 0],
    [1, 6, 49, 120, 160, 0, 0, 0],
    [0, 3, 18, 75, 144, 96, 0, 0],
    [0, 0, 6, 36, 102, 144, 48, 0],
    [0, 0, 0, 10, 60, 130, 120, 16],
    [0, 0, 0, 0, 15, 90, 159, 72],
    [0, 0, 0, 0, 0, 21, 126, 189]]

theorem tabOK_5_7_2 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 5 i (7 - i) 2 j ≤ (tab_5_7_2.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 3 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_7_3 : List (List ℕ) :=
   [[0, 0, 0, 2240, 0, 0, 0, 0],
    [0, 0, 240, 720, 1280, 0, 0, 0],
    [0, 20, 120, 500, 960, 640, 0, 0],
    [1, 9, 75, 315, 720, 864, 256, 0],
    [0, 4, 36, 180, 540, 840, 576, 64],
    [0, 0, 10, 90, 350, 750, 800, 240],
    [0, 0, 0, 20, 180, 600, 900, 540],
    [0, 0, 0, 0, 35, 315, 945, 945]]

theorem tabOK_5_7_3 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 5 i (7 - i) 3 j ≤ (tab_5_7_3.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 4 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_7_4 : List (List ℕ) :=
   [[0, 0, 0, 0, 8960, 0, 0, 0],
    [0, 0, 0, 1280, 3840, 3840, 0, 0],
    [0, 0, 160, 960, 2720, 3840, 1280, 0],
    [0, 16, 144, 720, 2160, 3360, 2304, 256],
    [1, 12, 102, 540, 1665, 3024, 2848, 768],
    [0, 5, 60, 350, 1260, 2725, 3120, 1440],
    [0, 0, 15, 180, 890, 2340, 3375, 2160],
    [0, 0, 0, 35, 420, 1890, 3780, 2835]]

theorem tabOK_5_7_4 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 5 i (7 - i) 4 j ≤ (tab_5_7_4.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 5 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_7_5 : List (List ℕ) :=
   [[0, 0, 0, 0, 0, 21504, 0, 0],
    [0, 0, 0, 0, 3840, 11520, 6144, 0],
    [0, 0, 0, 640, 3840, 8320, 7680, 1024],
    [0, 0, 96, 864, 3360, 7200, 7680, 2304],
    [0, 12, 144, 840, 3024, 6540, 7488, 3456],
    [1, 15, 130, 750, 2725, 6003, 7560, 4320],
    [0, 6, 90, 600, 2340, 5670, 7938, 4860],
    [0, 0, 21, 315, 1890, 5670, 8505, 5103]]

theorem tabOK_5_7_5 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 5 i (7 - i) 5 j ≤ (tab_5_7_5.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 6 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_7_6 : List (List ℕ) :=
   [[0, 0, 0, 0, 0, 0, 28672, 0],
    [0, 0, 0, 0, 0, 6144, 18432, 4096],
    [0, 0, 0, 0, 1280, 7680, 13568, 6144],
    [0, 0, 0, 256, 2304, 7680, 11520, 6912],
    [0, 0, 48, 576, 2848, 7488, 10800, 6912],
    [0, 8, 120, 800, 3120, 7560, 10584, 6480],
    [1, 18, 159, 900, 3375, 7938, 10449, 5832],
    [0, 7, 126, 945, 3780, 8505, 10206, 5103]]

theorem tabOK_5_7_6 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 5 i (7 - i) 6 j ≤ (tab_5_7_6.getD i []).getD j 0 := by decide +kernel

/-- Intersection numbers: row `i`, column `j` = number of words at distance 7 from `u` and `j` from `c`
when `u` and `c` are at distance `i`. -/
def tab_5_7_7 : List (List ℕ) :=
   [[0, 0, 0, 0, 0, 0, 0, 16384],
    [0, 0, 0, 0, 0, 0, 4096, 12288],
    [0, 0, 0, 0, 0, 1024, 6144, 9216],
    [0, 0, 0, 0, 256, 2304, 6912, 6912],
    [0, 0, 0, 64, 768, 3456, 6912, 5184],
    [0, 0, 16, 240, 1440, 4320, 6480, 3888],
    [0, 4, 72, 540, 2160, 4860, 5832, 2916],
    [1, 21, 189, 945, 2835, 5103, 5103, 2187]]

theorem tabOK_5_7_7 : ∀ i ∈ range (7 + 1), ∀ j ∈ range (7 + 1),
    tp 5 i (7 - i) 7 j ≤ (tab_5_7_7.getD i []).getD j 0 := by decide +kernel

def tree_5_7_1_1 : BTree :=
  (.leaf 1 [1] [] [])

def tree_5_7_1_2 : BTree :=
  (.split 5 742
   (.split 0 0
    (.split 1 1
     (.leaf 2520 [0,56894,26945,0,5815,840] [] [433256,889952,12275,0,0,3])
     (.leaf 6 [0,58,32,19,8,2] [50] []))
    (.split 5 705
     (.leaf 100000 [0,0,729167,200947,168939,33333] [27900000] [178023,0,0,8])
     (.leaf 100000 [0,0,132075,553774,60377,33333] [364787,27900000] [0,0,0,5])))
   (.split 2 12
    (.split 3 76
     (.leaf 24 [0,0,175,180,0,8] [160] [669,1945])
     (.leaf 360 [56760,1560,0,2004,214,120] [1376,1330] []))
    (.leaf 6 [282,0,32,19,8,2] [116] [])))

def tree_5_7_1_3 : BTree :=
  (.split 1 1
   (.split 0 0
    (.split 5 742
     (.leaf 10000 [0,3029743,1088644,0,290879,25714,17142] [] [392955,56022804,20846428])
     (.split 3 76
      (.split 2 12
       (.split 7 578
        (.leaf 10000 [0,0,0,0,0,0,25263,0,0,340833] [1407896] [56841,37444950,8439984,200229776,64399920])
        (.split 5 743
         (.split 4 310
          (.leaf 1 [0,0,0,0,0,0,0,0,0,0,0,24] [12] [407,127,1512,864,3815,2460])
          (.leaf 3 [0,0,0,0,0,8,5,0,792] [1131,1,315] [0,1440,0,0,13788]))
         (.leaf 14 [0,0,0,0,0,36,24,0,0,441] [1486] [46998,10080,256018,81480])))
       (.leaf 2520 [415008,0,148128,48816,42480,0,2700,0,0,0,108] [1002144] []))
      (.leaf 360 [9257,154286,0,9195,7642,926,617] [70898] [3292105,1,0,0,0,0,0,2])))
    (.leaf 10 [0,0,428,534,81,75,0,5] [28810] []))
   (.leaf 1000000 [0,0,42790812,53415582,8072502,7488498,0,472129,0,0,0,0,6] [712971360] []))

def tree_5_7_1_4 : BTree :=
  (.split 0 0
   (.split 1 1
    (.leaf 10000000000 [2632733620001,666526273458,0,251810860910,0,33282899980,267681,1844] [] [13041689540404,55683880053404])
    (.leaf 100000000 [0,3698539655,3734439310,751539103,611489754,44786366,0,1638] [48641373784] []))
   (.leaf 10000000 [0,387692598,395283272,90604235,74294796,11454232,0,0,106] [18999159552] []))

/-- The covering inequality. -/
theorem v0 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [1, 1] 1 := valid_cover hC _ (by decide)

theorem s0k2 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 24, 7, 3] 336 :=
  valid_shellT 2 tab_5_7_2 tabOK_5_7_2 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

/-- Step 1 of the chain. -/
theorem v1 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 24, 7, 3] 336 :=
  valid_tree vols_5_7_list vols_5_7 [([0, 24, 7, 3], 336)]
    (fun u => ⟨s0k2 hC u, trivial⟩) _ _
    tree_5_7_1_1 (by decide +kernel)

theorem s0k1 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [28, 4, 2] 28 :=
  valid_shellT 1 tab_5_7_1 tabOK_5_7_1 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s0k3 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 20, 10, 4] 2240 :=
  valid_shellT 3 tab_5_7_3 tabOK_5_7_3 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s0k4 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 16, 13, 5] 8960 :=
  valid_shellT 4 tab_5_7_4 tabOK_5_7_4 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s0k5 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 0, 12, 16, 6] 21504 :=
  valid_shellT 5 tab_5_7_5 tabOK_5_7_5 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

/-- Step 2 of the chain. -/
theorem v2 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [279, 175, 120, 69, 34, 12, 2] 28281 :=
  valid_tree vols_5_7_list vols_5_7 [([1, 1], 1), ([28, 4, 2], 28), ([0, 24, 7, 3], 336), ([0, 0, 20, 10, 4], 2240), ([0, 0, 0, 16, 13, 5], 8960), ([0, 0, 0, 0, 12, 16, 6], 21504)]
    (fun u => ⟨v0 hC u, s0k1 hC u, s0k2 hC u, s0k3 hC u, s0k4 hC u, s0k5 hC u, trivial⟩) _ _
    tree_5_7_1_2 (by decide +kernel)

theorem s0k6 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 0, 0, 8, 19, 7] 28672 :=
  valid_shellT 6 tab_5_7_6 tabOK_5_7_6 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s0k7 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 0, 0, 0, 0, 0, 4, 22] 16384 :=
  valid_shellT 7 tab_5_7_7 tabOK_5_7_7 (v0 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s1k1 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [672, 240, 150, 48, 12] 9408 :=
  valid_shellT 1 tab_5_7_1 tabOK_5_7_1 (v1 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s1k4 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 3840, 4000, 3552, 2622, 1590, 645, 105] 3010560 :=
  valid_shellT 4 tab_5_7_4 tabOK_5_7_4 (v1 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s2k7 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [0, 8192, 24576, 50176, 85824, 132240, 190024, 259671] 463355904 :=
  valid_shellT 7 tab_5_7_7 tabOK_5_7_7 (v2 hC) _ _ (by decide +kernel) (by decide +kernel)

/-- Step 3 of the chain. -/
theorem v3 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [2881, 1740, 1368, 792, 409, 161, 48, 12] 378893 :=
  valid_tree vols_5_7_list vols_5_7 [([1, 1], 1), ([28, 4, 2], 28), ([0, 24, 7, 3], 336), ([0, 0, 20, 10, 4], 2240), ([0, 0, 0, 16, 13, 5], 8960), ([0, 0, 0, 0, 12, 16, 6], 21504), ([0, 0, 0, 0, 0, 8, 19, 7], 28672), ([0, 0, 0, 0, 0, 0, 4, 22], 16384), ([0, 24, 7, 3], 336), ([672, 240, 150, 48, 12], 9408), ([0, 3840, 4000, 3552, 2622, 1590, 645, 105], 3010560), ([279, 175, 120, 69, 34, 12, 2], 28281), ([0, 8192, 24576, 50176, 85824, 132240, 190024, 259671], 463355904)]
    (fun u => ⟨v0 hC u, s0k1 hC u, s0k2 hC u, s0k3 hC u, s0k4 hC u, s0k5 hC u, s0k6 hC u, s0k7 hC u, v1 hC u, s1k1 hC u, s1k4 hC u, v2 hC u, s2k7 hC u, trivial⟩) _ _
    tree_5_7_1_3 (by decide +kernel)

theorem s3k4 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [3664640, 3202560, 2771360, 2333136, 1904746, 1489085, 1091750, 719250] 3394881280 :=
  valid_shellT 4 tab_5_7_4 tabOK_5_7_4 (v3 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s3k5 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [3462144, 3720192, 3797888, 3745344, 3573804, 3296549, 2918034, 2433564] 8147715072 :=
  valid_shellT 5 tab_5_7_5 tabOK_5_7_5 (v3 hC) _ _ (by decide +kernel) (by decide +kernel)

theorem s3k7 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [196608, 344064, 570368, 890368, 1315200, 1854144, 2513964, 3298699] 6207782912 :=
  valid_shellT 7 tab_5_7_7 tabOK_5_7_7 (v3 hC) _ _ (by decide +kernel) (by decide +kernel)

/-- Step 4 of the chain. -/
theorem v4 {C : Finset (Word 5 7)} (hC : IsCovering 1 C) :
    Valid C [1902, 1435, 1068, 666, 379, 193, 93, 43] 441890 :=
  valid_tree vols_5_7_list vols_5_7 [([28, 4, 2], 28), ([0, 24, 7, 3], 336), ([0, 0, 20, 10, 4], 2240), ([0, 0, 0, 16, 13, 5], 8960), ([0, 0, 0, 0, 12, 16, 6], 21504), ([0, 0, 0, 0, 0, 8, 19, 7], 28672), ([3664640, 3202560, 2771360, 2333136, 1904746, 1489085, 1091750, 719250], 3394881280), ([3462144, 3720192, 3797888, 3745344, 3573804, 3296549, 2918034, 2433564], 8147715072), ([196608, 344064, 570368, 890368, 1315200, 1854144, 2513964, 3298699], 6207782912)]
    (fun u => ⟨s0k1 hC u, s0k2 hC u, s0k3 hC u, s0k4 hC u, s0k5 hC u, s0k6 hC u, s3k4 hC u, s3k5 hC u, s3k7 hC u, trivial⟩) _ _
    tree_5_7_1_4 (by decide +kernel)

/-- `K_5(7, 1) ≥ 2696`. -/
theorem lower_5_7_1 : LowerBound 5 7 1 2696 :=
  lowerBound_of_valid [1902, 1435, 1068, 666, 379, 193, 93, 43] 441890 (fun _ hC => v4 hC) (by decide +kernel)

end LeapsInBounds.Proofs.QaryCoveringShellLPQ5N7R1
