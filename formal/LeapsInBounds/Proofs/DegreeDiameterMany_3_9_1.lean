module

public import LeapsInBounds.Proofs.RegularWindowMany

/-!
# `(d, k) = (3, 9)`: a pair of window certificates made for the defect 6

The windows, the two certificates, and the part of the check that does not depend on the defect
(`checkPos`: the two polynomials are at least `D w_s` on the windows).
-/

@[expose] public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

/-- The windows, in units of `1 / 1000000000`. -/
def win_3_9 : List (ℤ × ℤ) :=
  [(-2743333541, -2718959642), (-2442432323, -2368116295), (-1893626433, -1777736100), (-1135488929, -999999999), (-246027911, -114935880), (677750024, 784738094), (1533186756, 1604922223), (2224275934, 2260203075), (2672976254, 2682604694)]

def c1_3_9 : Cert :=
  ⟨1000000000, [0, 0, 0, 0, 0, 0, 0, 0, 1],
      [[73391152, 183650, -219], [65786356, -85858, 1189], [51787605, -183629, 1238], [36849802, -185472, 1238], [23848376, -144915, 1238], [13907472, -94845, 990], [7097253, -52092, 567], [2949694, -22669, 218], [801935, -6328, 48]], 109⟩

def c2_3_9 : Cert :=
  ⟨1000000000, [0, 0, 0, 0, 0, 0, 0, 0, -1],
      [[-73329606, -184640, 0], [-65755950, 85651, -1484], [-51787058, 183782, -1614], [-36859467, 185626, -1395], [-23853100, 145020, -1180], [-13904797, 94952, -953], [-7091803, 52214, -661], [-2945725, 22761, -350], [-800507, 6364, -112]], -108⟩

theorem pos_3_9 : checkPos 3 9 6 1000000000 win_3_9 c1_3_9 c2_3_9 = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
