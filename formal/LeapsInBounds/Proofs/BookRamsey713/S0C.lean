module
public import LeapsInBounds.Proofs.BookRamsey713.S0W4
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem S0checked : Checked S0L S0C S0Off S0Bm where
  orders t ht := by
    match t, ht with
    | 0, _ => exact S0orders0
    | 1, _ => exact S0orders1
    | 2, _ => exact S0orders2
    | 3, _ => exact S0orders3
    | 4, _ => exact S0orders4
    | k + 5, h => exact absurd h (by omega)
  act t ht := by
    match t, ht with
    | 0, _ => exact S0act0
    | 1, _ => exact S0act1
    | 2, _ => exact S0act2
    | 3, _ => exact S0act3
    | 4, _ => exact S0act4
    | k + 5, h => exact absurd h (by omega)
  mats t ht := by
    match t, ht with
    | 0, _ => exact S0mats0
    | 1, _ => exact S0mats1
    | 2, _ => exact S0mats2
    | 3, _ => exact S0mats3
    | 4, _ => exact S0mats4
    | k + 5, h => exact absurd h (by omega)
  rest t ht := by
    match t, ht with
    | 0, _ => exact S0rest0
    | 1, _ => exact S0rest1
    | 2, _ => exact S0rest2
    | 3, _ => exact S0rest3
    | 4, _ => exact S0rest4
    | k + 5, h => exact absurd h (by omega)
  small := S0small
theorem S0walked (j : ℕ) (h : j < 80) : chkS S0L 40 S0Off S0S ((reps6.drop (64 * j)).take 64) = true := by
  match j, h with
  | 0, _ => exact S0w0
  | 1, _ => exact S0w1
  | 2, _ => exact S0w2
  | 3, _ => exact S0w3
  | 4, _ => exact S0w4
  | 5, _ => exact S0w5
  | 6, _ => exact S0w6
  | 7, _ => exact S0w7
  | 8, _ => exact S0w8
  | 9, _ => exact S0w9
  | 10, _ => exact S0w10
  | 11, _ => exact S0w11
  | 12, _ => exact S0w12
  | 13, _ => exact S0w13
  | 14, _ => exact S0w14
  | 15, _ => exact S0w15
  | 16, _ => exact S0w16
  | 17, _ => exact S0w17
  | 18, _ => exact S0w18
  | 19, _ => exact S0w19
  | 20, _ => exact S0w20
  | 21, _ => exact S0w21
  | 22, _ => exact S0w22
  | 23, _ => exact S0w23
  | 24, _ => exact S0w24
  | 25, _ => exact S0w25
  | 26, _ => exact S0w26
  | 27, _ => exact S0w27
  | 28, _ => exact S0w28
  | 29, _ => exact S0w29
  | 30, _ => exact S0w30
  | 31, _ => exact S0w31
  | 32, _ => exact S0w32
  | 33, _ => exact S0w33
  | 34, _ => exact S0w34
  | 35, _ => exact S0w35
  | 36, _ => exact S0w36
  | 37, _ => exact S0w37
  | 38, _ => exact S0w38
  | 39, _ => exact S0w39
  | 40, _ => exact S0w40
  | 41, _ => exact S0w41
  | 42, _ => exact S0w42
  | 43, _ => exact S0w43
  | 44, _ => exact S0w44
  | 45, _ => exact S0w45
  | 46, _ => exact S0w46
  | 47, _ => exact S0w47
  | 48, _ => exact S0w48
  | 49, _ => exact S0w49
  | 50, _ => exact S0w50
  | 51, _ => exact S0w51
  | 52, _ => exact S0w52
  | 53, _ => exact S0w53
  | 54, _ => exact S0w54
  | 55, _ => exact S0w55
  | 56, _ => exact S0w56
  | 57, _ => exact S0w57
  | 58, _ => exact S0w58
  | 59, _ => exact S0w59
  | 60, _ => exact S0w60
  | 61, _ => exact S0w61
  | 62, _ => exact S0w62
  | 63, _ => exact S0w63
  | 64, _ => exact S0w64
  | 65, _ => exact S0w65
  | 66, _ => exact S0w66
  | 67, _ => exact S0w67
  | 68, _ => exact S0w68
  | 69, _ => exact S0w69
  | 70, _ => exact S0w70
  | 71, _ => exact S0w71
  | 72, _ => exact S0w72
  | 73, _ => exact S0w73
  | 74, _ => exact S0w74
  | 75, _ => exact S0w75
  | 76, _ => exact S0w76
  | 77, _ => exact S0w77
  | 78, _ => exact S0w78
  | 79, _ => exact S0w79
  | k + 80, h => exact absurd h (by omega)
theorem S0values : ∀ H ∈ reps6, valueQ 6 S0C H ≤ S0C.bnd.getD (redsL 6 H) 0 :=
  all_chunks _ 64 80 (by rw [length_reps6]; decide) fun j hj =>
    ok_of_chk S0L S0C S0Off S0Bm S0checked S0S _ (S0walked j hj) (by decide +kernel)
theorem six0 : Excluded 6 S0C :=
  excluded (z := 6) (by decide) moves6 reps6 full6 S0C S0values (by decide +kernel)
end LeapsInBounds.Proofs.BookRamsey713
