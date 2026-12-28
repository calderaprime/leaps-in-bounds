module

public import LeapsInBounds.Proofs.CageWindowThree
import Mathlib.Tactic

/-!
# Third-moment window certificates for cages, `(d, g) = (12, 7)`, part 2
-/

public section

set_option maxHeartbeats 2000000
-- one declaration at a time: the kernel checks are large, and run in parallel they need too much memory
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageThree

open LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w_12_3_7 : List (ℤ × ℤ) :=
  [(-51336627, -48012787), (-8125564, -1806033), (43142659, 46138352)]

private def c_12_3_7_1 : C3Cert :=
  ⟨⟨1000000000000, [1, 0, 0],
      [[229758328266, 0, 0, 0], [-95462460638, -932824293, -17498208, 0], [22233145777, 342229065, 7340310, -361145], [-1436215656, -27261366, -325684, -134971]], 370⟩,
    7340310, 0, [0, 0, 0], [],
    [[], [-4965799]]⟩

private theorem k_12_3_7_1 :
    ccert3OK 12 3 7 (((moore 12 3 : ℕ) : ℤ) + ((7 : ℕ) : ℤ)) 10000000 w_12_3_7 c_12_3_7_1 = true := by
  decide +kernel

private def c_12_3_7_2 : C3Cert :=
  ⟨⟨1000000000000, [-1, 0, 0],
      [[-229704405051, 0, 0, 0], [95394523869, 970455159, 1097090, 0], [-22151820608, -294510154, -2195704, 0], [1486380512, 72259284, 1097090, -34443]], -368⟩,
    1097090, 0, [0, 0, 0], [],
    []⟩

private theorem k_12_3_7_2 :
    ccert3OK 12 3 7 (((moore 12 3 : ℕ) : ℤ) + ((7 : ℕ) : ℤ)) 10000000 w_12_3_7 c_12_3_7_2 = true := by
  decide +kernel

private def c_12_3_7_3 : C3Cert :=
  ⟨⟨10000000000000, [0, 1, 0],
      [[4615191957631, 0, 0, 0], [-217586101793, 20224696348, 2625544, -7374511], [-440570867974, -497814709, -118498396, 0], [9634371059, 388474168, 7297003, -637062]], 746⟩,
    7297003, 0, [0, 0, 0], [],
    [[-49674707], [], [44640505]]⟩

private theorem k_12_3_7_3 :
    ccert3OK 12 3 7 (((moore 12 3 : ℕ) : ℤ) + ((7 : ℕ) : ℤ)) 10000000 w_12_3_7 c_12_3_7_3 = true := by
  decide +kernel

private def c_12_3_7_4 : C3Cert :=
  ⟨⟨10000000000000, [0, -1, 0],
      [[-4615056082074, 0, 0, 0], [217602211413, -20171631401, 2452798, 0], [440583787128, 546953238, 122769745, -3852608], [-9632429892, -345262015, -2955168, -2488370]], -744⟩,
    122769745, 0, [0, 0, 0], [],
    [[-49674707], [-4965799]]⟩

private theorem k_12_3_7_4 :
    ccert3OK 12 3 7 (((moore 12 3 : ℕ) : ℤ) + ((7 : ℕ) : ℤ)) 10000000 w_12_3_7 c_12_3_7_4 = true := by
  decide +kernel

private def c_12_3_7_5 : C3Cert :=
  ⟨⟨100000000000, [0, 0, 1],
      [[30876061900, 0, 0, 0], [11717130292, -105963252, 634655, 0], [2186101324, -26393193, 634655, 0], [49195436, 1633968, -100117, -8579]], 491⟩,
    634655, 0, [0, 0, 0], [],
    []⟩

private theorem k_12_3_7_5 :
    ccert3OK 12 3 7 (((moore 12 3 : ℕ) : ℤ) + ((7 : ℕ) : ℤ)) 10000000 w_12_3_7 c_12_3_7_5 = true := by
  decide +kernel

private def c_12_3_7_6 : C3Cert :=
  ⟨⟨100000000000000, [0, 0, -1],
      [[-30872800465302, 0, 0, 0], [-11722301149390, 108776366788, -1772401842, -38391066], [-2182447025377, 29029135241, -490557045, -10182947], [-47273926315, 970506331, 0, 0]], -489⟩,
    0, 0, [0, 0, 0], [],
    []⟩

private theorem k_12_3_7_6 :
    ccert3OK 12 3 7 (((moore 12 3 : ℕ) : ℤ) + ((7 : ℕ) : ℤ)) 10000000 w_12_3_7 c_12_3_7_6 = true := by
  decide +kernel

private theorem np_12_3_7 :
    noPoint (([c_12_3_7_1, c_12_3_7_2, c_12_3_7_3, c_12_3_7_4, c_12_3_7_5, c_12_3_7_6].map C3Cert.base).map fun c => (c.w, c.limit))
      [(369, 369), (745, 745), (490, 490)]
      (((moore 12 3 : ℕ) : ℤ) + ((7 : ℕ) : ℤ) - 1) [] = true := by
  decide +kernel

theorem no_excess_12_3_7 : ¬ Excess G 12 3 7 :=
  no_excess_of_cuts3 10000000 w_12_3_7 [c_12_3_7_1, c_12_3_7_2, c_12_3_7_3, c_12_3_7_4, c_12_3_7_5, c_12_3_7_6]
    [(369, 369), (745, 745), (490, 490)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨k_12_3_7_1, k_12_3_7_2, k_12_3_7_3, k_12_3_7_4, k_12_3_7_5, k_12_3_7_6, fun _ h => nomatch h⟩)
    np_12_3_7

end LeapsInBounds.Proofs.CageThree
