module

public import LeapsInBounds.Proofs.RegularWindowMany

/-!
# `(d, k) = (3, 9)`: a pair of window certificates made for the defect 8

The windows, the two certificates, and the part of the check that does not depend on the defect
(`checkPos`: the two polynomials are at least `D w_s` on the windows).
-/

@[expose] public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.RegularWindow

open LeapsInBounds.Proofs.RegularWalks

/-- The windows, in units of `1 / 100000000`. -/
def win_3_9b : List (ℤ × ℤ) :=
  [(-274678865, -271405001), (-245428088, -235431000), (-191317254, -175719689), (-115892392, -97674841), (-26897364, -9300743), (65892175, 80226109), (152053627, 161647528), (221793725, 226591823), (267127765, 268412484)]

def c1_3_9b : Cert :=
  ⟨10000000000, [0, 0, 0, 0, 0, 0, 0, 0, 1],
      [[310810608, -209700031, -747, 0], [234783392, 210694214, 12211, 0], [94795423, -1832498, 12211, -118], [-54578530, -1854322, 12211, -200], [-184588942, -1449450, 12211, -160], [-283997645, -947848, 10013, -85], [-352104271, -519602, 6063, -33], [-393586834, -225392, 2452, 0], [-415069236, -62671, 517, 7], [0, 0, 0, 0], [-211545066, 0, -28, 0]], 109⟩

def c2_3_9b : Cert :=
  ⟨10000000000, [0, 0, 0, 0, 0, 0, 0, 0, -1],
      [[-2711129809, -990650386, 0, 0], [-2635046275, 989597818, 0, 0], [-2495151971, 1791385, -4302, -503], [-2346068754, 1801491, -32845, -10], [-2215910535, 1393991, -7767, -90], [-2116634121, 887509, -17020, -3], [-2048478771, 460567, -3517, 0], [-2007059746, 163659, -5711, -3], [-1985566804, 0, -1357, 4], [0, 0, -1649, 0], [-988778070, -32047, 0, 0]], -108⟩

theorem pos_3_9b : checkPos 3 9 8 100000000 win_3_9b c1_3_9b c2_3_9b = true := by
  decide +kernel

end LeapsInBounds.Proofs.RegularWindow
