import LeapsInBounds.Proofs.RamseySixHighChecks1
import LeapsInBounds.Proofs.RamseySixHighChecks2
import LeapsInBounds.Proofs.RamseySixHighChecks3
import LeapsInBounds.Proofs.RamseySixHighChecks4
import LeapsInBounds.Proofs.RamseySixHighChecks5
import LeapsInBounds.Proofs.RamseySixLow

/-!
# Upper bounds on two-color Ramsey numbers from six points, larger cells (generated)
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 100000

theorem sixTo21 : SixTo 21 := sixTo20.rec (by decide +kernel)
theorem sixTo22 : SixTo 22 := sixTo21.cert six21
theorem sixTo23 : SixTo 23 := sixTo22.cert six22
theorem sixTo24 : SixTo 24 := sixTo23.cert six23
theorem sixTo25 : SixTo 25 := sixTo24.cert six24
theorem sixTo26 : SixTo 26 := sixTo25.cert six25
theorem sixTo27 : SixTo 27 := sixTo26.cert six26
theorem sixTo28 : SixTo 28 := sixTo27.cert six27
theorem sixTo29 : SixTo 29 := sixTo28.cert six28
theorem sixTo30 : SixTo 30 := sixTo29.cert six29
theorem sixTo31 : SixTo 31 := sixTo30.cert six30
theorem sixTo32 : SixTo 32 := sixTo31.cert six31
theorem sixTo33 : SixTo 33 := sixTo32.cert six32
theorem sixTo34 : SixTo 34 := sixTo33.cert six33
theorem sixTo35 : SixTo 35 := sixTo34.cert six34
theorem sixTo36 : SixTo 36 := sixTo35.cert six35
theorem sixTo37 : SixTo 37 := sixTo36.cert six36
theorem sixTo38 : SixTo 38 := sixTo37.cert six37
theorem sixTo39 : SixTo 39 := sixTo38.cert six38
theorem sixTo40 : SixTo 40 := sixTo39.cert six39
theorem sixTo41 : SixTo 41 := sixTo40.cert six40
theorem sixTo42 : SixTo 42 := sixTo41.cert six41
theorem sixTo43 : SixTo 43 := sixTo42.rec (by decide +kernel)
theorem sixTo44 : SixTo 44 := sixTo43.cert six43
theorem sixTo45 : SixTo 45 := sixTo44.cert six44
theorem sixTo46 : SixTo 46 := sixTo45.cert six45
theorem sixTo47 : SixTo 47 := sixTo46.cert six46
theorem sixTo48 : SixTo 48 := sixTo47.cert six47
theorem sixTo49 : SixTo 49 := sixTo48.cert six48
theorem sixTo50 : SixTo 50 := sixTo49.cert six49
theorem sixTo51 : SixTo 51 := sixTo50.cert six50
theorem sixTo52 : SixTo 52 := sixTo51.cert six51
theorem sixTo53 : SixTo 53 := sixTo52.cert six52
theorem sixTo54 : SixTo 54 := sixTo53.cert six53
theorem sixTo55 : SixTo 55 := sixTo54.cert six54
theorem sixTo56 : SixTo 56 := sixTo55.cert six55
theorem sixTo57 : SixTo 57 := sixTo56.cert six56
theorem sixTo58 : SixTo 58 := sixTo57.cert six57
theorem sixTo59 : SixTo 59 := sixTo58.cert six58
theorem sixTo60 : SixTo 60 := sixTo59.cert six59
theorem sixTo61 : SixTo 61 := sixTo60.cert six60
theorem sixTo62 : SixTo 62 := sixTo61.cert six61
theorem sixTo63 : SixTo 63 := sixTo62.cert six62
theorem sixTo64 : SixTo 64 := sixTo63.cert six63
theorem sixTo65 : SixTo 65 := sixTo64.cert six64
theorem sixTo66 : SixTo 66 := sixTo65.cert six65
theorem sixTo67 : SixTo 67 := sixTo66.cert six66
theorem sixTo68 : SixTo 68 := sixTo67.cert six67
theorem sixTo69 : SixTo 69 := sixTo68.cert six68
theorem sixTo70 : SixTo 70 := sixTo69.cert six69
theorem sixTo71 : SixTo 71 := sixTo70.cert six70
theorem sixTo72 : SixTo 72 := sixTo71.cert six71
theorem sixTo73 : SixTo 73 := sixTo72.cert six72
theorem sixTo74 : SixTo 74 := sixTo73.cert six73
theorem sixTo75 : SixTo 75 := sixTo74.cert six74
theorem sixTo76 : SixTo 76 := sixTo75.cert six75

theorem upper_3_11 : Ramsey.UpperBound 3 11 58 :=
  sixTo76.upper (by decide +kernel)

theorem upper_4_10 : Ramsey.UpperBound 4 10 161 :=
  sixTo76.upper (by decide +kernel)

theorem upper_5_9 : Ramsey.UpperBound 5 9 314 :=
  sixTo76.upper (by decide +kernel)

theorem upper_6_8 : Ramsey.UpperBound 6 8 452 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_7 : Ramsey.UpperBound 7 7 508 :=
  sixTo76.upper (by decide +kernel)

theorem upper_3_12 : Ramsey.UpperBound 3 12 68 :=
  sixTo76.upper (by decide +kernel)

theorem upper_4_11 : Ramsey.UpperBound 4 11 209 :=
  sixTo76.upper (by decide +kernel)

theorem upper_5_10 : Ramsey.UpperBound 5 10 442 :=
  sixTo76.upper (by decide +kernel)

theorem upper_6_9 : Ramsey.UpperBound 6 9 708 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_8 : Ramsey.UpperBound 7 8 883 :=
  sixTo76.upper (by decide +kernel)

theorem upper_3_13 : Ramsey.UpperBound 3 13 80 :=
  sixTo76.upper (by decide +kernel)

theorem upper_4_12 : Ramsey.UpperBound 4 12 274 :=
  sixTo76.upper (by decide +kernel)

theorem upper_5_11 : Ramsey.UpperBound 5 11 635 :=
  sixTo76.upper (by decide +kernel)

theorem upper_6_10 : Ramsey.UpperBound 6 10 1095 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_9 : Ramsey.UpperBound 7 9 1521 :=
  sixTo76.upper (by decide +kernel)

theorem upper_8_8 : Ramsey.UpperBound 8 8 1702 :=
  sixTo76.upper (by decide +kernel)

theorem upper_3_14 : Ramsey.UpperBound 3 14 91 :=
  sixTo76.upper (by decide +kernel)

theorem upper_4_13 : Ramsey.UpperBound 4 13 342 :=
  sixTo76.upper (by decide +kernel)

theorem upper_5_12 : Ramsey.UpperBound 5 12 872 :=
  sixTo76.upper (by decide +kernel)

theorem upper_6_11 : Ramsey.UpperBound 6 11 1639 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_10 : Ramsey.UpperBound 7 10 2463 :=
  sixTo76.upper (by decide +kernel)

theorem upper_8_9 : Ramsey.UpperBound 8 9 3039 :=
  sixTo76.upper (by decide +kernel)

theorem upper_3_15 : Ramsey.UpperBound 3 15 106 :=
  sixTo76.upper (by decide +kernel)

theorem upper_4_14 : Ramsey.UpperBound 4 14 418 :=
  sixTo76.upper (by decide +kernel)

theorem upper_5_13 : Ramsey.UpperBound 5 13 1169 :=
  sixTo76.upper (by decide +kernel)

theorem upper_6_12 : Ramsey.UpperBound 6 12 2408 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_11 : Ramsey.UpperBound 7 11 3901 :=
  sixTo76.upper (by decide +kernel)

theorem upper_8_10 : Ramsey.UpperBound 8 10 5133 :=
  sixTo76.upper (by decide +kernel)

theorem upper_9_9 : Ramsey.UpperBound 9 9 5704 :=
  sixTo76.upper (by decide +kernel)

theorem upper_4_15 : Ramsey.UpperBound 4 15 514 :=
  sixTo76.upper (by decide +kernel)

theorem upper_5_14 : Ramsey.UpperBound 5 14 1515 :=
  sixTo76.upper (by decide +kernel)

theorem upper_6_13 : Ramsey.UpperBound 6 13 3406 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_12 : Ramsey.UpperBound 7 12 5994 :=
  sixTo76.upper (by decide +kernel)

theorem upper_8_11 : Ramsey.UpperBound 8 11 8585 :=
  sixTo76.upper (by decide +kernel)

theorem upper_9_10 : Ramsey.UpperBound 9 10 10245 :=
  sixTo76.upper (by decide +kernel)

theorem upper_5_15 : Ramsey.UpperBound 5 15 1999 :=
  sixTo76.upper (by decide +kernel)

theorem upper_6_14 : Ramsey.UpperBound 6 14 4738 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_13 : Ramsey.UpperBound 7 13 9061 :=
  sixTo76.upper (by decide +kernel)

theorem upper_8_12 : Ramsey.UpperBound 8 12 14112 :=
  sixTo76.upper (by decide +kernel)

theorem upper_9_11 : Ramsey.UpperBound 9 11 18067 :=
  sixTo76.upper (by decide +kernel)

theorem upper_10_10 : Ramsey.UpperBound 10 10 19587 :=
  sixTo76.upper (by decide +kernel)

theorem upper_6_15 : Ramsey.UpperBound 6 15 6546 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_14 : Ramsey.UpperBound 7 14 13161 :=
  sixTo76.upper (by decide +kernel)

theorem upper_8_13 : Ramsey.UpperBound 8 13 22174 :=
  sixTo76.upper (by decide +kernel)

theorem upper_9_12 : Ramsey.UpperBound 9 12 30776 :=
  sixTo76.upper (by decide +kernel)

theorem upper_10_11 : Ramsey.UpperBound 10 11 35918 :=
  sixTo76.upper (by decide +kernel)

theorem upper_7_15 : Ramsey.UpperBound 7 15 19142 :=
  sixTo76.upper (by decide +kernel)

theorem upper_8_14 : Ramsey.UpperBound 8 14 33664 :=
  sixTo76.upper (by decide +kernel)

theorem upper_9_13 : Ramsey.UpperBound 9 13 50677 :=
  sixTo76.upper (by decide +kernel)

theorem upper_10_12 : Ramsey.UpperBound 10 12 63449 :=
  sixTo76.upper (by decide +kernel)

theorem upper_8_15 : Ramsey.UpperBound 8 15 50965 :=
  sixTo76.upper (by decide +kernel)

theorem upper_9_14 : Ramsey.UpperBound 9 14 80705 :=
  sixTo76.upper (by decide +kernel)

theorem upper_10_13 : Ramsey.UpperBound 10 13 109401 :=
  sixTo76.upper (by decide +kernel)

theorem upper_9_15 : Ramsey.UpperBound 9 15 128072 :=
  sixTo76.upper (by decide +kernel)

theorem upper_10_14 : Ramsey.UpperBound 10 14 183038 :=
  sixTo76.upper (by decide +kernel)

theorem upper_10_15 : Ramsey.UpperBound 10 15 300621 :=
  sixTo76.upper (by decide +kernel)

end LeapsInBounds.Proofs.RamseyPoints
