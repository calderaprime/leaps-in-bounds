module
public import LeapsInBounds.Proofs.BookRamsey713.S0M2
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem S0ord0_0 : ordersOk S0L 0 0 1 = true := by decide +kernel
theorem S0orders0 : ∀ c < 2 ^ tri 0, S0L.order 0 c = expected S0L 0 c :=
  orders_of S0L 0 48 1 1 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S0ord0_0
    | k + 1, h => exact absurd h (by omega))
theorem S0mats0 : ∀ j < (S0L.sig 0).length, matOk S0L S0C S0Bm 0 j = true := by
  intro j hj
  have e : (S0L.sig 0).length = 0 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | k + 0, h => exact absurd h (by omega)
theorem S0act0 : actOk S0L 0 = true := by decide +kernel
theorem S0rest0 : restOk S0L S0C 0 = true := by decide +kernel
theorem S0nosize0 : noSize S0I 0 = true := by decide +kernel
theorem S0ord1_0 : ordersOk S0L 1 0 2 = true := by decide +kernel
theorem S0orders1 : ∀ c < 2 ^ tri 1, S0L.order 1 c = expected S0L 1 c :=
  orders_of S0L 1 48 1 2 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S0ord1_0
    | k + 1, h => exact absurd h (by omega))
theorem S0mats1 : ∀ j < (S0L.sig 1).length, matOk S0L S0C S0Bm 1 j = true := by
  intro j hj
  have e : (S0L.sig 1).length = 1 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact S0mat1_0
  | k + 1, h => exact absurd h (by omega)
theorem S0act1 : actOk S0L 1 = true := by decide +kernel
theorem S0rest1 : restOk S0L S0C 1 = true := by decide +kernel
theorem S0nosize1 : noSize S0I 1 = true := by decide +kernel
theorem S0ord2_0 : ordersOk S0L 2 0 8 = true := by decide +kernel
theorem S0orders2 : ∀ c < 2 ^ tri 2, S0L.order 2 c = expected S0L 2 c :=
  orders_of S0L 2 48 1 8 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S0ord2_0
    | k + 1, h => exact absurd h (by omega))
theorem S0mats2 : ∀ j < (S0L.sig 2).length, matOk S0L S0C S0Bm 2 j = true := by
  intro j hj
  have e : (S0L.sig 2).length = 6 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact S0mat2_0
  | 1, _ => exact S0mat2_1
  | 2, _ => exact S0mat2_2
  | 3, _ => exact S0mat2_3
  | 4, _ => exact S0mat2_4
  | 5, _ => exact S0mat2_5
  | k + 6, h => exact absurd h (by omega)
theorem S0act2 : actOk S0L 2 = true := by decide +kernel
theorem S0rest2 : restOk S0L S0C 2 = true := by decide +kernel
theorem S0nosize2 : noSize S0I 2 = true := by decide +kernel
theorem S0ord3_0 : ordersOk S0L 3 0 48 = true := by decide +kernel
theorem S0ord3_1 : ordersOk S0L 3 48 16 = true := by decide +kernel
theorem S0orders3 : ∀ c < 2 ^ tri 3, S0L.order 3 c = expected S0L 3 c :=
  orders_of S0L 3 48 2 64 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S0ord3_0
    | 1, _ => exact S0ord3_1
    | k + 2, h => exact absurd h (by omega))
theorem S0mats3 : ∀ j < (S0L.sig 3).length, matOk S0L S0C S0Bm 3 j = true := by
  intro j hj
  have e : (S0L.sig 3).length = 7 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact S0mat3_0
  | 1, _ => exact S0mat3_1
  | 2, _ => exact S0mat3_2
  | 3, _ => exact S0mat3_3
  | 4, _ => exact S0mat3_4
  | 5, _ => exact S0mat3_5
  | 6, _ => exact S0mat3_6
  | k + 7, h => exact absurd h (by omega)
theorem S0act3 : actOk S0L 3 = true := by decide +kernel
theorem S0rest3 : restOk S0L S0C 3 = true := by decide +kernel
theorem S0nosize3 : noSize S0I 3 = true := by decide +kernel
theorem S0ord4_0 : ordersOk S0L 4 0 48 = true := by decide +kernel
theorem S0ord4_1 : ordersOk S0L 4 48 48 = true := by decide +kernel
theorem S0ord4_2 : ordersOk S0L 4 96 48 = true := by decide +kernel
theorem S0ord4_3 : ordersOk S0L 4 144 48 = true := by decide +kernel
theorem S0ord4_4 : ordersOk S0L 4 192 48 = true := by decide +kernel
theorem S0ord4_5 : ordersOk S0L 4 240 48 = true := by decide +kernel
theorem S0ord4_6 : ordersOk S0L 4 288 48 = true := by decide +kernel
theorem S0ord4_7 : ordersOk S0L 4 336 48 = true := by decide +kernel
theorem S0ord4_8 : ordersOk S0L 4 384 48 = true := by decide +kernel
theorem S0ord4_9 : ordersOk S0L 4 432 48 = true := by decide +kernel
theorem S0ord4_10 : ordersOk S0L 4 480 48 = true := by decide +kernel
theorem S0ord4_11 : ordersOk S0L 4 528 48 = true := by decide +kernel
theorem S0ord4_12 : ordersOk S0L 4 576 48 = true := by decide +kernel
theorem S0ord4_13 : ordersOk S0L 4 624 48 = true := by decide +kernel
theorem S0ord4_14 : ordersOk S0L 4 672 48 = true := by decide +kernel
theorem S0ord4_15 : ordersOk S0L 4 720 48 = true := by decide +kernel
theorem S0ord4_16 : ordersOk S0L 4 768 48 = true := by decide +kernel
theorem S0ord4_17 : ordersOk S0L 4 816 48 = true := by decide +kernel
theorem S0ord4_18 : ordersOk S0L 4 864 48 = true := by decide +kernel
theorem S0ord4_19 : ordersOk S0L 4 912 48 = true := by decide +kernel
theorem S0ord4_20 : ordersOk S0L 4 960 48 = true := by decide +kernel
theorem S0ord4_21 : ordersOk S0L 4 1008 16 = true := by decide +kernel
theorem S0orders4 : ∀ c < 2 ^ tri 4, S0L.order 4 c = expected S0L 4 c :=
  orders_of S0L 4 48 22 1024 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S0ord4_0
    | 1, _ => exact S0ord4_1
    | 2, _ => exact S0ord4_2
    | 3, _ => exact S0ord4_3
    | 4, _ => exact S0ord4_4
    | 5, _ => exact S0ord4_5
    | 6, _ => exact S0ord4_6
    | 7, _ => exact S0ord4_7
    | 8, _ => exact S0ord4_8
    | 9, _ => exact S0ord4_9
    | 10, _ => exact S0ord4_10
    | 11, _ => exact S0ord4_11
    | 12, _ => exact S0ord4_12
    | 13, _ => exact S0ord4_13
    | 14, _ => exact S0ord4_14
    | 15, _ => exact S0ord4_15
    | 16, _ => exact S0ord4_16
    | 17, _ => exact S0ord4_17
    | 18, _ => exact S0ord4_18
    | 19, _ => exact S0ord4_19
    | 20, _ => exact S0ord4_20
    | 21, _ => exact S0ord4_21
    | k + 22, h => exact absurd h (by omega))
theorem S0mats4 : ∀ j < (S0L.sig 4).length, matOk S0L S0C S0Bm 4 j = true := by
  intro j hj
  have e : (S0L.sig 4).length = 90 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact S0mat4_0
  | 1, _ => exact S0mat4_1
  | 2, _ => exact S0mat4_2
  | 3, _ => exact S0mat4_3
  | 4, _ => exact S0mat4_4
  | 5, _ => exact S0mat4_5
  | 6, _ => exact S0mat4_6
  | 7, _ => exact S0mat4_7
  | 8, _ => exact S0mat4_8
  | 9, _ => exact S0mat4_9
  | 10, _ => exact S0mat4_10
  | 11, _ => exact S0mat4_11
  | 12, _ => exact S0mat4_12
  | 13, _ => exact S0mat4_13
  | 14, _ => exact S0mat4_14
  | 15, _ => exact S0mat4_15
  | 16, _ => exact S0mat4_16
  | 17, _ => exact S0mat4_17
  | 18, _ => exact S0mat4_18
  | 19, _ => exact S0mat4_19
  | 20, _ => exact S0mat4_20
  | 21, _ => exact S0mat4_21
  | 22, _ => exact S0mat4_22
  | 23, _ => exact S0mat4_23
  | 24, _ => exact S0mat4_24
  | 25, _ => exact S0mat4_25
  | 26, _ => exact S0mat4_26
  | 27, _ => exact S0mat4_27
  | 28, _ => exact S0mat4_28
  | 29, _ => exact S0mat4_29
  | 30, _ => exact S0mat4_30
  | 31, _ => exact S0mat4_31
  | 32, _ => exact S0mat4_32
  | 33, _ => exact S0mat4_33
  | 34, _ => exact S0mat4_34
  | 35, _ => exact S0mat4_35
  | 36, _ => exact S0mat4_36
  | 37, _ => exact S0mat4_37
  | 38, _ => exact S0mat4_38
  | 39, _ => exact S0mat4_39
  | 40, _ => exact S0mat4_40
  | 41, _ => exact S0mat4_41
  | 42, _ => exact S0mat4_42
  | 43, _ => exact S0mat4_43
  | 44, _ => exact S0mat4_44
  | 45, _ => exact S0mat4_45
  | 46, _ => exact S0mat4_46
  | 47, _ => exact S0mat4_47
  | 48, _ => exact S0mat4_48
  | 49, _ => exact S0mat4_49
  | 50, _ => exact S0mat4_50
  | 51, _ => exact S0mat4_51
  | 52, _ => exact S0mat4_52
  | 53, _ => exact S0mat4_53
  | 54, _ => exact S0mat4_54
  | 55, _ => exact S0mat4_55
  | 56, _ => exact S0mat4_56
  | 57, _ => exact S0mat4_57
  | 58, _ => exact S0mat4_58
  | 59, _ => exact S0mat4_59
  | 60, _ => exact S0mat4_60
  | 61, _ => exact S0mat4_61
  | 62, _ => exact S0mat4_62
  | 63, _ => exact S0mat4_63
  | 64, _ => exact S0mat4_64
  | 65, _ => exact S0mat4_65
  | 66, _ => exact S0mat4_66
  | 67, _ => exact S0mat4_67
  | 68, _ => exact S0mat4_68
  | 69, _ => exact S0mat4_69
  | 70, _ => exact S0mat4_70
  | 71, _ => exact S0mat4_71
  | 72, _ => exact S0mat4_72
  | 73, _ => exact S0mat4_73
  | 74, _ => exact S0mat4_74
  | 75, _ => exact S0mat4_75
  | 76, _ => exact S0mat4_76
  | 77, _ => exact S0mat4_77
  | 78, _ => exact S0mat4_78
  | 79, _ => exact S0mat4_79
  | 80, _ => exact S0mat4_80
  | 81, _ => exact S0mat4_81
  | 82, _ => exact S0mat4_82
  | 83, _ => exact S0mat4_83
  | 84, _ => exact S0mat4_84
  | 85, _ => exact S0mat4_85
  | 86, _ => exact S0mat4_86
  | 87, _ => exact S0mat4_87
  | 88, _ => exact S0mat4_88
  | 89, _ => exact S0mat4_89
  | k + 90, h => exact absurd h (by omega)
theorem S0act4 : actOk S0L 4 = true := by decide +kernel
theorem S0rest4 : restOk S0L S0C 4 = true := by decide +kernel
theorem S0nosize4 : noSize S0I 4 = true := by decide +kernel
theorem S0small : ∀ t < 5, coefT 6 S0C.M t * (S0Bm : ℤ) ≤ S0Off := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey713
