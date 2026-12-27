module
public import LeapsInBounds.Proofs.BookRamsey713.S1M2
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem S1ord0_0 : ordersOk S1L 0 0 1 = true := by decide +kernel
theorem S1orders0 : ∀ c < 2 ^ tri 0, S1L.order 0 c = expected S1L 0 c :=
  orders_of S1L 0 48 1 1 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S1ord0_0
    | k + 1, h => exact absurd h (by omega))
theorem S1mats0 : ∀ j < (S1L.sig 0).length, matOk S1L S1C S1Bm 0 j = true := by
  intro j hj
  have e : (S1L.sig 0).length = 0 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | k + 0, h => exact absurd h (by omega)
theorem S1act0 : actOk S1L 0 = true := by decide +kernel
theorem S1rest0 : restOk S1L S1C 0 = true := by decide +kernel
theorem S1nosize0 : noSize S1I 0 = true := by decide +kernel
theorem S1ord1_0 : ordersOk S1L 1 0 2 = true := by decide +kernel
theorem S1orders1 : ∀ c < 2 ^ tri 1, S1L.order 1 c = expected S1L 1 c :=
  orders_of S1L 1 48 1 2 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S1ord1_0
    | k + 1, h => exact absurd h (by omega))
theorem S1mats1 : ∀ j < (S1L.sig 1).length, matOk S1L S1C S1Bm 1 j = true := by
  intro j hj
  have e : (S1L.sig 1).length = 0 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | k + 0, h => exact absurd h (by omega)
theorem S1act1 : actOk S1L 1 = true := by decide +kernel
theorem S1rest1 : restOk S1L S1C 1 = true := by decide +kernel
theorem S1nosize1 : noSize S1I 1 = true := by decide +kernel
theorem S1ord2_0 : ordersOk S1L 2 0 8 = true := by decide +kernel
theorem S1orders2 : ∀ c < 2 ^ tri 2, S1L.order 2 c = expected S1L 2 c :=
  orders_of S1L 2 48 1 8 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S1ord2_0
    | k + 1, h => exact absurd h (by omega))
theorem S1mats2 : ∀ j < (S1L.sig 2).length, matOk S1L S1C S1Bm 2 j = true := by
  intro j hj
  have e : (S1L.sig 2).length = 6 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact S1mat2_0
  | 1, _ => exact S1mat2_1
  | 2, _ => exact S1mat2_2
  | 3, _ => exact S1mat2_3
  | 4, _ => exact S1mat2_4
  | 5, _ => exact S1mat2_5
  | k + 6, h => exact absurd h (by omega)
theorem S1act2 : actOk S1L 2 = true := by decide +kernel
theorem S1rest2 : restOk S1L S1C 2 = true := by decide +kernel
theorem S1nosize2 : noSize S1I 2 = true := by decide +kernel
theorem S1ord3_0 : ordersOk S1L 3 0 48 = true := by decide +kernel
theorem S1ord3_1 : ordersOk S1L 3 48 16 = true := by decide +kernel
theorem S1orders3 : ∀ c < 2 ^ tri 3, S1L.order 3 c = expected S1L 3 c :=
  orders_of S1L 3 48 2 64 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S1ord3_0
    | 1, _ => exact S1ord3_1
    | k + 2, h => exact absurd h (by omega))
theorem S1mats3 : ∀ j < (S1L.sig 3).length, matOk S1L S1C S1Bm 3 j = true := by
  intro j hj
  have e : (S1L.sig 3).length = 20 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact S1mat3_0
  | 1, _ => exact S1mat3_1
  | 2, _ => exact S1mat3_2
  | 3, _ => exact S1mat3_3
  | 4, _ => exact S1mat3_4
  | 5, _ => exact S1mat3_5
  | 6, _ => exact S1mat3_6
  | 7, _ => exact S1mat3_7
  | 8, _ => exact S1mat3_8
  | 9, _ => exact S1mat3_9
  | 10, _ => exact S1mat3_10
  | 11, _ => exact S1mat3_11
  | 12, _ => exact S1mat3_12
  | 13, _ => exact S1mat3_13
  | 14, _ => exact S1mat3_14
  | 15, _ => exact S1mat3_15
  | 16, _ => exact S1mat3_16
  | 17, _ => exact S1mat3_17
  | 18, _ => exact S1mat3_18
  | 19, _ => exact S1mat3_19
  | k + 20, h => exact absurd h (by omega)
theorem S1act3 : actOk S1L 3 = true := by decide +kernel
theorem S1rest3 : restOk S1L S1C 3 = true := by decide +kernel
theorem S1nosize3 : noSize S1I 3 = true := by decide +kernel
theorem S1ord4_0 : ordersOk S1L 4 0 48 = true := by decide +kernel
theorem S1ord4_1 : ordersOk S1L 4 48 48 = true := by decide +kernel
theorem S1ord4_2 : ordersOk S1L 4 96 48 = true := by decide +kernel
theorem S1ord4_3 : ordersOk S1L 4 144 48 = true := by decide +kernel
theorem S1ord4_4 : ordersOk S1L 4 192 48 = true := by decide +kernel
theorem S1ord4_5 : ordersOk S1L 4 240 48 = true := by decide +kernel
theorem S1ord4_6 : ordersOk S1L 4 288 48 = true := by decide +kernel
theorem S1ord4_7 : ordersOk S1L 4 336 48 = true := by decide +kernel
theorem S1ord4_8 : ordersOk S1L 4 384 48 = true := by decide +kernel
theorem S1ord4_9 : ordersOk S1L 4 432 48 = true := by decide +kernel
theorem S1ord4_10 : ordersOk S1L 4 480 48 = true := by decide +kernel
theorem S1ord4_11 : ordersOk S1L 4 528 48 = true := by decide +kernel
theorem S1ord4_12 : ordersOk S1L 4 576 48 = true := by decide +kernel
theorem S1ord4_13 : ordersOk S1L 4 624 48 = true := by decide +kernel
theorem S1ord4_14 : ordersOk S1L 4 672 48 = true := by decide +kernel
theorem S1ord4_15 : ordersOk S1L 4 720 48 = true := by decide +kernel
theorem S1ord4_16 : ordersOk S1L 4 768 48 = true := by decide +kernel
theorem S1ord4_17 : ordersOk S1L 4 816 48 = true := by decide +kernel
theorem S1ord4_18 : ordersOk S1L 4 864 48 = true := by decide +kernel
theorem S1ord4_19 : ordersOk S1L 4 912 48 = true := by decide +kernel
theorem S1ord4_20 : ordersOk S1L 4 960 48 = true := by decide +kernel
theorem S1ord4_21 : ordersOk S1L 4 1008 16 = true := by decide +kernel
theorem S1orders4 : ∀ c < 2 ^ tri 4, S1L.order 4 c = expected S1L 4 c :=
  orders_of S1L 4 48 22 1024 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact S1ord4_0
    | 1, _ => exact S1ord4_1
    | 2, _ => exact S1ord4_2
    | 3, _ => exact S1ord4_3
    | 4, _ => exact S1ord4_4
    | 5, _ => exact S1ord4_5
    | 6, _ => exact S1ord4_6
    | 7, _ => exact S1ord4_7
    | 8, _ => exact S1ord4_8
    | 9, _ => exact S1ord4_9
    | 10, _ => exact S1ord4_10
    | 11, _ => exact S1ord4_11
    | 12, _ => exact S1ord4_12
    | 13, _ => exact S1ord4_13
    | 14, _ => exact S1ord4_14
    | 15, _ => exact S1ord4_15
    | 16, _ => exact S1ord4_16
    | 17, _ => exact S1ord4_17
    | 18, _ => exact S1ord4_18
    | 19, _ => exact S1ord4_19
    | 20, _ => exact S1ord4_20
    | 21, _ => exact S1ord4_21
    | k + 22, h => exact absurd h (by omega))
theorem S1mats4 : ∀ j < (S1L.sig 4).length, matOk S1L S1C S1Bm 4 j = true := by
  intro j hj
  have e : (S1L.sig 4).length = 90 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact S1mat4_0
  | 1, _ => exact S1mat4_1
  | 2, _ => exact S1mat4_2
  | 3, _ => exact S1mat4_3
  | 4, _ => exact S1mat4_4
  | 5, _ => exact S1mat4_5
  | 6, _ => exact S1mat4_6
  | 7, _ => exact S1mat4_7
  | 8, _ => exact S1mat4_8
  | 9, _ => exact S1mat4_9
  | 10, _ => exact S1mat4_10
  | 11, _ => exact S1mat4_11
  | 12, _ => exact S1mat4_12
  | 13, _ => exact S1mat4_13
  | 14, _ => exact S1mat4_14
  | 15, _ => exact S1mat4_15
  | 16, _ => exact S1mat4_16
  | 17, _ => exact S1mat4_17
  | 18, _ => exact S1mat4_18
  | 19, _ => exact S1mat4_19
  | 20, _ => exact S1mat4_20
  | 21, _ => exact S1mat4_21
  | 22, _ => exact S1mat4_22
  | 23, _ => exact S1mat4_23
  | 24, _ => exact S1mat4_24
  | 25, _ => exact S1mat4_25
  | 26, _ => exact S1mat4_26
  | 27, _ => exact S1mat4_27
  | 28, _ => exact S1mat4_28
  | 29, _ => exact S1mat4_29
  | 30, _ => exact S1mat4_30
  | 31, _ => exact S1mat4_31
  | 32, _ => exact S1mat4_32
  | 33, _ => exact S1mat4_33
  | 34, _ => exact S1mat4_34
  | 35, _ => exact S1mat4_35
  | 36, _ => exact S1mat4_36
  | 37, _ => exact S1mat4_37
  | 38, _ => exact S1mat4_38
  | 39, _ => exact S1mat4_39
  | 40, _ => exact S1mat4_40
  | 41, _ => exact S1mat4_41
  | 42, _ => exact S1mat4_42
  | 43, _ => exact S1mat4_43
  | 44, _ => exact S1mat4_44
  | 45, _ => exact S1mat4_45
  | 46, _ => exact S1mat4_46
  | 47, _ => exact S1mat4_47
  | 48, _ => exact S1mat4_48
  | 49, _ => exact S1mat4_49
  | 50, _ => exact S1mat4_50
  | 51, _ => exact S1mat4_51
  | 52, _ => exact S1mat4_52
  | 53, _ => exact S1mat4_53
  | 54, _ => exact S1mat4_54
  | 55, _ => exact S1mat4_55
  | 56, _ => exact S1mat4_56
  | 57, _ => exact S1mat4_57
  | 58, _ => exact S1mat4_58
  | 59, _ => exact S1mat4_59
  | 60, _ => exact S1mat4_60
  | 61, _ => exact S1mat4_61
  | 62, _ => exact S1mat4_62
  | 63, _ => exact S1mat4_63
  | 64, _ => exact S1mat4_64
  | 65, _ => exact S1mat4_65
  | 66, _ => exact S1mat4_66
  | 67, _ => exact S1mat4_67
  | 68, _ => exact S1mat4_68
  | 69, _ => exact S1mat4_69
  | 70, _ => exact S1mat4_70
  | 71, _ => exact S1mat4_71
  | 72, _ => exact S1mat4_72
  | 73, _ => exact S1mat4_73
  | 74, _ => exact S1mat4_74
  | 75, _ => exact S1mat4_75
  | 76, _ => exact S1mat4_76
  | 77, _ => exact S1mat4_77
  | 78, _ => exact S1mat4_78
  | 79, _ => exact S1mat4_79
  | 80, _ => exact S1mat4_80
  | 81, _ => exact S1mat4_81
  | 82, _ => exact S1mat4_82
  | 83, _ => exact S1mat4_83
  | 84, _ => exact S1mat4_84
  | 85, _ => exact S1mat4_85
  | 86, _ => exact S1mat4_86
  | 87, _ => exact S1mat4_87
  | 88, _ => exact S1mat4_88
  | 89, _ => exact S1mat4_89
  | k + 90, h => exact absurd h (by omega)
theorem S1act4 : actOk S1L 4 = true := by decide +kernel
theorem S1rest4 : restOk S1L S1C 4 = true := by decide +kernel
theorem S1nosize4 : noSize S1I 4 = true := by decide +kernel
theorem S1small : ∀ t < 5, coefT 6 S1C.M t * (S1Bm : ℤ) ≤ S1Off := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey713
