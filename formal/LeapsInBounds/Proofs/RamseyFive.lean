import LeapsInBounds.Proofs.RamseyFiveChecks1
import LeapsInBounds.Proofs.RamseyFiveChecks2
import LeapsInBounds.Proofs.RamseyFiveChecks3
import LeapsInBounds.Proofs.RamseyFiveChecks4
import LeapsInBounds.Proofs.RamseyFiveChecks5
import LeapsInBounds.Proofs.RamseyFiveChecks6

/-!
# Upper bounds on three-color Ramsey numbers from five points (generated)
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 100000

theorem fiveTo0 : FiveTo 0 := by simp [FiveTo]
theorem fiveTo1 : FiveTo 1 := fiveTo0.rec (by decide +kernel)
theorem fiveTo2 : FiveTo 2 := fiveTo1.cert five1
theorem fiveTo3 : FiveTo 3 := fiveTo2.cert five2
theorem fiveTo4 : FiveTo 4 := fiveTo3.cert five3
theorem fiveTo5 : FiveTo 5 := fiveTo4.cert five4
theorem fiveTo6 : FiveTo 6 := fiveTo5.cert five5
theorem fiveTo7 : FiveTo 7 := fiveTo6.cert five6
theorem fiveTo8 : FiveTo 8 := fiveTo7.cert five7
theorem fiveTo9 : FiveTo 9 := fiveTo8.cert five8
theorem fiveTo10 : FiveTo 10 := fiveTo9.cert five9
theorem fiveTo11 : FiveTo 11 := fiveTo10.cert five10
theorem fiveTo12 : FiveTo 12 := fiveTo11.cert five11
theorem fiveTo13 : FiveTo 13 := fiveTo12.cert five12
theorem fiveTo14 : FiveTo 14 := fiveTo13.cert five13
theorem fiveTo15 : FiveTo 15 := fiveTo14.cert five14
theorem fiveTo16 : FiveTo 16 := fiveTo15.cert five15
theorem fiveTo17 : FiveTo 17 := fiveTo16.cert five16
theorem fiveTo18 : FiveTo 18 := fiveTo17.cert five17
theorem fiveTo19 : FiveTo 19 := fiveTo18.cert five18
theorem fiveTo20 : FiveTo 20 := fiveTo19.cert five19
theorem fiveTo21 : FiveTo 21 := fiveTo20.cert five20
theorem fiveTo22 : FiveTo 22 := fiveTo21.cert five21
theorem fiveTo23 : FiveTo 23 := fiveTo22.cert five22
theorem fiveTo24 : FiveTo 24 := fiveTo23.cert five23
theorem fiveTo25 : FiveTo 25 := fiveTo24.cert five24
theorem fiveTo26 : FiveTo 26 := fiveTo25.cert five25
theorem fiveTo27 : FiveTo 27 := fiveTo26.cert five26
theorem fiveTo28 : FiveTo 28 := fiveTo27.cert five27
theorem fiveTo29 : FiveTo 29 := fiveTo28.cert five28
theorem fiveTo30 : FiveTo 30 := fiveTo29.cert five29
theorem fiveTo31 : FiveTo 31 := fiveTo30.cert five30
theorem fiveTo32 : FiveTo 32 := fiveTo31.rec (by decide +kernel)
theorem fiveTo33 : FiveTo 33 := fiveTo32.rec (by decide +kernel)
theorem fiveTo34 : FiveTo 34 := fiveTo33.rec (by decide +kernel)
theorem fiveTo35 : FiveTo 35 := fiveTo34.rec (by decide +kernel)
theorem fiveTo36 : FiveTo 36 := fiveTo35.rec (by decide +kernel)
theorem fiveTo37 : FiveTo 37 := fiveTo36.rec (by decide +kernel)
theorem fiveTo38 : FiveTo 38 := fiveTo37.rec (by decide +kernel)
theorem fiveTo39 : FiveTo 39 := fiveTo38.cert five38
theorem fiveTo40 : FiveTo 40 := fiveTo39.cert five39
theorem fiveTo41 : FiveTo 41 := fiveTo40.rec (by decide +kernel)
theorem fiveTo42 : FiveTo 42 := fiveTo41.rec (by decide +kernel)
theorem fiveTo43 : FiveTo 43 := fiveTo42.rec (by decide +kernel)
theorem fiveTo44 : FiveTo 44 := fiveTo43.rec (by decide +kernel)
theorem fiveTo45 : FiveTo 45 := fiveTo44.rec (by decide +kernel)
theorem fiveTo46 : FiveTo 46 := fiveTo45.rec (by decide +kernel)
theorem fiveTo47 : FiveTo 47 := fiveTo46.rec (by decide +kernel)
theorem fiveTo48 : FiveTo 48 := fiveTo47.rec (by decide +kernel)
theorem fiveTo49 : FiveTo 49 := fiveTo48.rec (by decide +kernel)
theorem fiveTo50 : FiveTo 50 := fiveTo49.rec (by decide +kernel)
theorem fiveTo51 : FiveTo 51 := fiveTo50.rec (by decide +kernel)
theorem fiveTo52 : FiveTo 52 := fiveTo51.rec (by decide +kernel)
theorem fiveTo53 : FiveTo 53 := fiveTo52.rec (by decide +kernel)
theorem fiveTo54 : FiveTo 54 := fiveTo53.rec (by decide +kernel)
theorem fiveTo55 : FiveTo 55 := fiveTo54.rec (by decide +kernel)
theorem fiveTo56 : FiveTo 56 := fiveTo55.rec (by decide +kernel)
theorem fiveTo57 : FiveTo 57 := fiveTo56.rec (by decide +kernel)
theorem fiveTo58 : FiveTo 58 := fiveTo57.rec (by decide +kernel)
theorem fiveTo59 : FiveTo 59 := fiveTo58.rec (by decide +kernel)
theorem fiveTo60 : FiveTo 60 := fiveTo59.rec (by decide +kernel)
theorem fiveTo61 : FiveTo 61 := fiveTo60.rec (by decide +kernel)
theorem fiveTo62 : FiveTo 62 := fiveTo61.rec (by decide +kernel)
theorem fiveTo63 : FiveTo 63 := fiveTo62.rec (by decide +kernel)
theorem fiveTo64 : FiveTo 64 := fiveTo63.rec (by decide +kernel)
theorem fiveTo65 : FiveTo 65 := fiveTo64.rec (by decide +kernel)
theorem fiveTo66 : FiveTo 66 := fiveTo65.rec (by decide +kernel)
theorem fiveTo67 : FiveTo 67 := fiveTo66.rec (by decide +kernel)
theorem fiveTo68 : FiveTo 68 := fiveTo67.rec (by decide +kernel)
theorem fiveTo69 : FiveTo 69 := fiveTo68.rec (by decide +kernel)
theorem fiveTo70 : FiveTo 70 := fiveTo69.rec (by decide +kernel)
theorem fiveTo71 : FiveTo 71 := fiveTo70.rec (by decide +kernel)
theorem fiveTo72 : FiveTo 72 := fiveTo71.rec (by decide +kernel)
theorem fiveTo73 : FiveTo 73 := fiveTo72.rec (by decide +kernel)
theorem fiveTo74 : FiveTo 74 := fiveTo73.rec (by decide +kernel)
theorem fiveTo75 : FiveTo 75 := fiveTo74.rec (by decide +kernel)
theorem fiveTo76 : FiveTo 76 := fiveTo75.rec (by decide +kernel)
theorem fiveTo77 : FiveTo 77 := fiveTo76.rec (by decide +kernel)
theorem fiveTo78 : FiveTo 78 := fiveTo77.rec (by decide +kernel)
theorem fiveTo79 : FiveTo 79 := fiveTo78.rec (by decide +kernel)
theorem fiveTo80 : FiveTo 80 := fiveTo79.rec (by decide +kernel)
theorem fiveTo81 : FiveTo 81 := fiveTo80.rec (by decide +kernel)
theorem fiveTo82 : FiveTo 82 := fiveTo81.rec (by decide +kernel)
theorem fiveTo83 : FiveTo 83 := fiveTo82.rec (by decide +kernel)
theorem fiveTo84 : FiveTo 84 := fiveTo83.rec (by decide +kernel)
theorem fiveTo85 : FiveTo 85 := fiveTo84.rec (by decide +kernel)
theorem fiveTo86 : FiveTo 86 := fiveTo85.rec (by decide +kernel)
theorem fiveTo87 : FiveTo 87 := fiveTo86.rec (by decide +kernel)
theorem fiveTo88 : FiveTo 88 := fiveTo87.rec (by decide +kernel)
theorem fiveTo89 : FiveTo 89 := fiveTo88.rec (by decide +kernel)
theorem fiveTo90 : FiveTo 90 := fiveTo89.rec (by decide +kernel)
theorem fiveTo91 : FiveTo 91 := fiveTo90.rec (by decide +kernel)
theorem fiveTo92 : FiveTo 92 := fiveTo91.rec (by decide +kernel)
theorem fiveTo93 : FiveTo 93 := fiveTo92.rec (by decide +kernel)
theorem fiveTo94 : FiveTo 94 := fiveTo93.rec (by decide +kernel)
theorem fiveTo95 : FiveTo 95 := fiveTo94.rec (by decide +kernel)
theorem fiveTo96 : FiveTo 96 := fiveTo95.rec (by decide +kernel)
theorem fiveTo97 : FiveTo 97 := fiveTo96.rec (by decide +kernel)
theorem fiveTo98 : FiveTo 98 := fiveTo97.rec (by decide +kernel)
theorem fiveTo99 : FiveTo 99 := fiveTo98.rec (by decide +kernel)
theorem fiveTo100 : FiveTo 100 := fiveTo99.rec (by decide +kernel)
theorem fiveTo101 : FiveTo 101 := fiveTo100.rec (by decide +kernel)
theorem fiveTo102 : FiveTo 102 := fiveTo101.rec (by decide +kernel)
theorem fiveTo103 : FiveTo 103 := fiveTo102.rec (by decide +kernel)
theorem fiveTo104 : FiveTo 104 := fiveTo103.rec (by decide +kernel)
theorem fiveTo105 : FiveTo 105 := fiveTo104.rec (by decide +kernel)
theorem fiveTo106 : FiveTo 106 := fiveTo105.rec (by decide +kernel)
theorem fiveTo107 : FiveTo 107 := fiveTo106.rec (by decide +kernel)
theorem fiveTo108 : FiveTo 108 := fiveTo107.rec (by decide +kernel)
theorem fiveTo109 : FiveTo 109 := fiveTo108.rec (by decide +kernel)
theorem fiveTo110 : FiveTo 110 := fiveTo109.rec (by decide +kernel)
theorem fiveTo111 : FiveTo 111 := fiveTo110.rec (by decide +kernel)
theorem fiveTo112 : FiveTo 112 := fiveTo111.rec (by decide +kernel)
theorem fiveTo113 : FiveTo 113 := fiveTo112.rec (by decide +kernel)
theorem fiveTo114 : FiveTo 114 := fiveTo113.rec (by decide +kernel)
theorem fiveTo115 : FiveTo 115 := fiveTo114.rec (by decide +kernel)
theorem fiveTo116 : FiveTo 116 := fiveTo115.rec (by decide +kernel)
theorem fiveTo117 : FiveTo 117 := fiveTo116.rec (by decide +kernel)
theorem fiveTo118 : FiveTo 118 := fiveTo117.rec (by decide +kernel)
theorem fiveTo119 : FiveTo 119 := fiveTo118.rec (by decide +kernel)
theorem fiveTo120 : FiveTo 120 := fiveTo119.rec (by decide +kernel)

theorem upper_3_3_3 : ThreeColorRamsey.UpperBound 3 3 3 17 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_3_4 : ThreeColorRamsey.UpperBound 3 3 4 32 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_3_5 : ThreeColorRamsey.UpperBound 3 3 5 57 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_4_4 : ThreeColorRamsey.UpperBound 3 4 4 72 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_3_6 : ThreeColorRamsey.UpperBound 3 3 6 89 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_4_5 : ThreeColorRamsey.UpperBound 3 4 5 142 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_4_4 : ThreeColorRamsey.UpperBound 4 4 4 199 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_3_7 : ThreeColorRamsey.UpperBound 3 3 7 135 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_4_6 : ThreeColorRamsey.UpperBound 3 4 6 255 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_5_5 : ThreeColorRamsey.UpperBound 3 5 5 326 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_4_5 : ThreeColorRamsey.UpperBound 4 4 5 440 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_3_8 : ThreeColorRamsey.UpperBound 3 3 8 191 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_4_7 : ThreeColorRamsey.UpperBound 3 4 7 427 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_5_6 : ThreeColorRamsey.UpperBound 3 5 6 627 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_4_6 : ThreeColorRamsey.UpperBound 4 4 6 895 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_5_5 : ThreeColorRamsey.UpperBound 4 5 5 1132 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_3_9 : ThreeColorRamsey.UpperBound 3 3 9 262 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_4_8 : ThreeColorRamsey.UpperBound 3 4 8 678 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_5_7 : ThreeColorRamsey.UpperBound 3 5 7 1137 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_6_6 : ThreeColorRamsey.UpperBound 3 6 6 1334 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_4_7 : ThreeColorRamsey.UpperBound 4 4 7 1670 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_5_6 : ThreeColorRamsey.UpperBound 4 5 6 2494 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_5_5 : ThreeColorRamsey.UpperBound 5 5 5 3267 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_3_10 : ThreeColorRamsey.UpperBound 3 3 10 349 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_4_9 : ThreeColorRamsey.UpperBound 3 4 9 1022 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_5_8 : ThreeColorRamsey.UpperBound 3 5 8 1968 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_6_7 : ThreeColorRamsey.UpperBound 3 6 7 2601 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_4_8 : ThreeColorRamsey.UpperBound 4 4 8 2911 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_5_7 : ThreeColorRamsey.UpperBound 4 5 7 5069 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_6_6 : ThreeColorRamsey.UpperBound 4 6 6 6024 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_5_6 : ThreeColorRamsey.UpperBound 5 5 6 7865 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_4_10 : ThreeColorRamsey.UpperBound 3 4 10 1539 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_5_9 : ThreeColorRamsey.UpperBound 3 5 9 3323 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_6_8 : ThreeColorRamsey.UpperBound 3 6 8 5055 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_7_7 : ThreeColorRamsey.UpperBound 3 7 7 5751 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_4_9 : ThreeColorRamsey.UpperBound 4 4 9 4953 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_5_8 : ThreeColorRamsey.UpperBound 4 5 8 9947 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_6_7 : ThreeColorRamsey.UpperBound 4 6 7 13693 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_5_7 : ThreeColorRamsey.UpperBound 5 5 7 17381 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_6_6 : ThreeColorRamsey.UpperBound 5 6 6 20735 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_5_10 : ThreeColorRamsey.UpperBound 3 5 10 5365 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_6_9 : ThreeColorRamsey.UpperBound 3 6 9 9200 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_7_8 : ThreeColorRamsey.UpperBound 3 7 8 11842 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_4_10 : ThreeColorRamsey.UpperBound 4 4 10 8030 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_5_9 : ThreeColorRamsey.UpperBound 4 5 9 18222 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_6_8 : ThreeColorRamsey.UpperBound 4 6 8 28694 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_7_7 : ThreeColorRamsey.UpperBound 4 7 7 33136 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_5_8 : ThreeColorRamsey.UpperBound 5 5 8 37274 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_6_7 : ThreeColorRamsey.UpperBound 5 6 7 51808 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_6_6 : ThreeColorRamsey.UpperBound 6 6 6 62204 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_6_10 : ThreeColorRamsey.UpperBound 3 6 10 15891 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_7_9 : ThreeColorRamsey.UpperBound 3 7 9 22901 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_8_8 : ThreeColorRamsey.UpperBound 3 8 8 25757 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_5_10 : ThreeColorRamsey.UpperBound 4 5 10 31615 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_6_9 : ThreeColorRamsey.UpperBound 4 6 9 56115 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_7_8 : ThreeColorRamsey.UpperBound 4 7 8 73671 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_5_9 : ThreeColorRamsey.UpperBound 5 5 9 73717 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_6_8 : ThreeColorRamsey.UpperBound 5 6 8 117775 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_7_7 : ThreeColorRamsey.UpperBound 5 7 7 136751 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_6_7 : ThreeColorRamsey.UpperBound 6 6 7 165819 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_7_10 : ThreeColorRamsey.UpperBound 3 7 10 41978 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_8_9 : ThreeColorRamsey.UpperBound 3 8 9 52590 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_6_10 : ThreeColorRamsey.UpperBound 4 6 10 103620 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_7_9 : ThreeColorRamsey.UpperBound 4 7 9 152686 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_8_8 : ThreeColorRamsey.UpperBound 4 8 8 173098 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_5_10 : ThreeColorRamsey.UpperBound 5 5 10 136946 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_6_9 : ThreeColorRamsey.UpperBound 5 6 9 247606 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_7_8 : ThreeColorRamsey.UpperBound 5 7 8 328196 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_6_8 : ThreeColorRamsey.UpperBound 6 6 8 401368 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_7_7 : ThreeColorRamsey.UpperBound 6 7 7 468388 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_8_10 : ThreeColorRamsey.UpperBound 3 8 10 101687 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_9_9 : ThreeColorRamsey.UpperBound 3 9 9 113045 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_7_10 : ThreeColorRamsey.UpperBound 4 7 10 298283 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_8_9 : ThreeColorRamsey.UpperBound 4 8 9 378373 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_6_10 : ThreeColorRamsey.UpperBound 5 6 10 488171 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_7_9 : ThreeColorRamsey.UpperBound 5 7 9 728487 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_8_8 : ThreeColorRamsey.UpperBound 5 8 8 829489 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_6_9 : ThreeColorRamsey.UpperBound 6 6 9 896579 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_7_8 : ThreeColorRamsey.UpperBound 6 7 8 1197951 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_7_7 : ThreeColorRamsey.UpperBound 7 7 7 1405163 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_9_10 : ThreeColorRamsey.UpperBound 3 9 10 229716 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_8_10 : ThreeColorRamsey.UpperBound 4 8 10 778342 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_9_9 : ThreeColorRamsey.UpperBound 4 9 9 869790 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_7_10 : ThreeColorRamsey.UpperBound 5 7 10 1514940 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_8_9 : ThreeColorRamsey.UpperBound 5 8 9 1936348 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_6_10 : ThreeColorRamsey.UpperBound 6 6 10 1872920 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_7_9 : ThreeColorRamsey.UpperBound 6 7 9 2823016 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_8_8 : ThreeColorRamsey.UpperBound 6 8 8 3225390 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_7_8 : ThreeColorRamsey.UpperBound 7 7 8 3801064 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_3_10_10 : ThreeColorRamsey.UpperBound 3 10 10 489401 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_9_10 : ThreeColorRamsey.UpperBound 4 9 10 1877847 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_8_10 : ThreeColorRamsey.UpperBound 5 8 10 4229629 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_9_9 : ThreeColorRamsey.UpperBound 5 9 9 4742485 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_7_10 : ThreeColorRamsey.UpperBound 6 7 10 6210875 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_8_9 : ThreeColorRamsey.UpperBound 6 8 9 7984753 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_7_9 : ThreeColorRamsey.UpperBound 7 7 9 9447095 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_8_8 : ThreeColorRamsey.UpperBound 7 8 8 10827517 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_4_10_10 : ThreeColorRamsey.UpperBound 4 10 10 4245094 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_9_10 : ThreeColorRamsey.UpperBound 5 9 10 10849960 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_8_10 : ThreeColorRamsey.UpperBound 6 8 10 18425256 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_9_9 : ThreeColorRamsey.UpperBound 6 9 9 20711990 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_7_10 : ThreeColorRamsey.UpperBound 7 7 10 21868844 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_8_9 : ThreeColorRamsey.UpperBound 7 8 9 28259364 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_8_8_8 : ThreeColorRamsey.UpperBound 8 8 8 32482550 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_5_10_10 : ThreeColorRamsey.UpperBound 5 10 10 25945013 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_9_10 : ThreeColorRamsey.UpperBound 6 9 10 49987205 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_8_10 : ThreeColorRamsey.UpperBound 7 8 10 68553463 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_9_9 : ThreeColorRamsey.UpperBound 7 9 9 77230717 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_8_8_9 : ThreeColorRamsey.UpperBound 8 8 9 89001277 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_6_10_10 : ThreeColorRamsey.UpperBound 6 10 10 125919422 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_9_10 : ThreeColorRamsey.UpperBound 7 9 10 195771384 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_8_8_10 : ThreeColorRamsey.UpperBound 8 8 10 226108202 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_8_9_9 : ThreeColorRamsey.UpperBound 8 9 9 255233270 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_7_10_10 : ThreeColorRamsey.UpperBound 7 10 10 517462189 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_8_9_10 : ThreeColorRamsey.UpperBound 8 9 10 677112855 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_9_9_9 : ThreeColorRamsey.UpperBound 9 9 9 765699809 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_8_10_10 : ThreeColorRamsey.UpperBound 8 10 10 1871687898 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_9_9_10 : ThreeColorRamsey.UpperBound 9 9 10 2119925518 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_9_10_10 : ThreeColorRamsey.UpperBound 9 10 10 6111538933 :=
  fiveTo120.upper (by decide +kernel)

theorem upper_10_10_10 : ThreeColorRamsey.UpperBound 10 10 10 18334616798 :=
  fiveTo120.upper (by decide +kernel)

end LeapsInBounds.Proofs.RamseyPoints
