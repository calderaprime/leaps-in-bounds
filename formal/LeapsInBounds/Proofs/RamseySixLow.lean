import LeapsInBounds.Proofs.RamseySixLowChecks1
import LeapsInBounds.Proofs.RamseySixLowChecks2
import LeapsInBounds.Proofs.RamseySixLowChecks3

/-!
# Upper bounds on two-color Ramsey numbers from six points, smaller cells (generated)
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 100000

theorem sixTo0 : SixTo 0 := by simp [SixTo]
theorem sixTo1 : SixTo 1 := sixTo0.rec (by decide +kernel)
theorem sixTo2 : SixTo 2 := sixTo1.rec (by decide +kernel)
theorem sixTo3 : SixTo 3 := sixTo2.rec (by decide +kernel)
theorem sixTo4 : SixTo 4 := sixTo3.rec (by decide +kernel)
theorem sixTo5 : SixTo 5 := sixTo4.cert six4
theorem sixTo6 : SixTo 6 := sixTo5.cert six5
theorem sixTo7 : SixTo 7 := sixTo6.rec (by decide +kernel)
theorem sixTo8 : SixTo 8 := sixTo7.cert six7
theorem sixTo9 : SixTo 9 := sixTo8.cert six8
theorem sixTo10 : SixTo 10 := sixTo9.cert six9
theorem sixTo11 : SixTo 11 := sixTo10.cert six10
theorem sixTo12 : SixTo 12 := sixTo11.cert six11
theorem sixTo13 : SixTo 13 := sixTo12.cert six12
theorem sixTo14 : SixTo 14 := sixTo13.cert six13
theorem sixTo15 : SixTo 15 := sixTo14.cert six14
theorem sixTo16 : SixTo 16 := sixTo15.cert six15
theorem sixTo17 : SixTo 17 := sixTo16.cert six16
theorem sixTo18 : SixTo 18 := sixTo17.cert six17
theorem sixTo19 : SixTo 19 := sixTo18.cert six18
theorem sixTo20 : SixTo 20 := sixTo19.cert six19

theorem upper_3_3 : Ramsey.UpperBound 3 3 6 :=
  sixTo20.upper (by decide +kernel)

theorem upper_3_4 : Ramsey.UpperBound 3 4 9 :=
  sixTo20.upper (by decide +kernel)

theorem upper_3_5 : Ramsey.UpperBound 3 5 14 :=
  sixTo20.upper (by decide +kernel)

theorem upper_4_4 : Ramsey.UpperBound 4 4 18 :=
  sixTo20.upper (by decide +kernel)

theorem upper_3_6 : Ramsey.UpperBound 3 6 18 :=
  sixTo20.upper (by decide +kernel)

theorem upper_4_5 : Ramsey.UpperBound 4 5 28 :=
  sixTo20.upper (by decide +kernel)

theorem upper_3_7 : Ramsey.UpperBound 3 7 25 :=
  sixTo20.upper (by decide +kernel)

theorem upper_4_6 : Ramsey.UpperBound 4 6 43 :=
  sixTo20.upper (by decide +kernel)

theorem upper_5_5 : Ramsey.UpperBound 5 5 51 :=
  sixTo20.upper (by decide +kernel)

theorem upper_3_8 : Ramsey.UpperBound 3 8 31 :=
  sixTo20.upper (by decide +kernel)

theorem upper_4_7 : Ramsey.UpperBound 4 7 61 :=
  sixTo20.upper (by decide +kernel)

theorem upper_5_6 : Ramsey.UpperBound 5 6 85 :=
  sixTo20.upper (by decide +kernel)

theorem upper_3_9 : Ramsey.UpperBound 3 9 39 :=
  sixTo20.upper (by decide +kernel)

theorem upper_4_8 : Ramsey.UpperBound 4 8 91 :=
  sixTo20.upper (by decide +kernel)

theorem upper_5_7 : Ramsey.UpperBound 5 7 140 :=
  sixTo20.upper (by decide +kernel)

theorem upper_6_6 : Ramsey.UpperBound 6 6 158 :=
  sixTo20.upper (by decide +kernel)

theorem upper_3_10 : Ramsey.UpperBound 3 10 47 :=
  sixTo20.upper (by decide +kernel)

theorem upper_4_9 : Ramsey.UpperBound 4 9 122 :=
  sixTo20.upper (by decide +kernel)

theorem upper_5_8 : Ramsey.UpperBound 5 8 213 :=
  sixTo20.upper (by decide +kernel)

theorem upper_6_7 : Ramsey.UpperBound 6 7 275 :=
  sixTo20.upper (by decide +kernel)

end LeapsInBounds.Proofs.RamseyPoints
