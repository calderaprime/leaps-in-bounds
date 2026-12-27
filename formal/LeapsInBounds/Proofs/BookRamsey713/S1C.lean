module
public import LeapsInBounds.Proofs.BookRamsey713.S1W4
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem S1checked : Checked S1L S1C S1Off S1Bm where
  orders t ht := by
    match t, ht with
    | 0, _ => exact S1orders0
    | 1, _ => exact S1orders1
    | 2, _ => exact S1orders2
    | 3, _ => exact S1orders3
    | 4, _ => exact S1orders4
    | k + 5, h => exact absurd h (by omega)
  act t ht := by
    match t, ht with
    | 0, _ => exact S1act0
    | 1, _ => exact S1act1
    | 2, _ => exact S1act2
    | 3, _ => exact S1act3
    | 4, _ => exact S1act4
    | k + 5, h => exact absurd h (by omega)
  mats t ht := by
    match t, ht with
    | 0, _ => exact S1mats0
    | 1, _ => exact S1mats1
    | 2, _ => exact S1mats2
    | 3, _ => exact S1mats3
    | 4, _ => exact S1mats4
    | k + 5, h => exact absurd h (by omega)
  rest t ht := by
    match t, ht with
    | 0, _ => exact S1rest0
    | 1, _ => exact S1rest1
    | 2, _ => exact S1rest2
    | 3, _ => exact S1rest3
    | 4, _ => exact S1rest4
    | k + 5, h => exact absurd h (by omega)
  small := S1small
theorem S1walked (j : ℕ) (h : j < 80) : chkS S1L 41 S1Off S1S ((reps6.drop (64 * j)).take 64) = true := by
  match j, h with
  | 0, _ => exact S1w0
  | 1, _ => exact S1w1
  | 2, _ => exact S1w2
  | 3, _ => exact S1w3
  | 4, _ => exact S1w4
  | 5, _ => exact S1w5
  | 6, _ => exact S1w6
  | 7, _ => exact S1w7
  | 8, _ => exact S1w8
  | 9, _ => exact S1w9
  | 10, _ => exact S1w10
  | 11, _ => exact S1w11
  | 12, _ => exact S1w12
  | 13, _ => exact S1w13
  | 14, _ => exact S1w14
  | 15, _ => exact S1w15
  | 16, _ => exact S1w16
  | 17, _ => exact S1w17
  | 18, _ => exact S1w18
  | 19, _ => exact S1w19
  | 20, _ => exact S1w20
  | 21, _ => exact S1w21
  | 22, _ => exact S1w22
  | 23, _ => exact S1w23
  | 24, _ => exact S1w24
  | 25, _ => exact S1w25
  | 26, _ => exact S1w26
  | 27, _ => exact S1w27
  | 28, _ => exact S1w28
  | 29, _ => exact S1w29
  | 30, _ => exact S1w30
  | 31, _ => exact S1w31
  | 32, _ => exact S1w32
  | 33, _ => exact S1w33
  | 34, _ => exact S1w34
  | 35, _ => exact S1w35
  | 36, _ => exact S1w36
  | 37, _ => exact S1w37
  | 38, _ => exact S1w38
  | 39, _ => exact S1w39
  | 40, _ => exact S1w40
  | 41, _ => exact S1w41
  | 42, _ => exact S1w42
  | 43, _ => exact S1w43
  | 44, _ => exact S1w44
  | 45, _ => exact S1w45
  | 46, _ => exact S1w46
  | 47, _ => exact S1w47
  | 48, _ => exact S1w48
  | 49, _ => exact S1w49
  | 50, _ => exact S1w50
  | 51, _ => exact S1w51
  | 52, _ => exact S1w52
  | 53, _ => exact S1w53
  | 54, _ => exact S1w54
  | 55, _ => exact S1w55
  | 56, _ => exact S1w56
  | 57, _ => exact S1w57
  | 58, _ => exact S1w58
  | 59, _ => exact S1w59
  | 60, _ => exact S1w60
  | 61, _ => exact S1w61
  | 62, _ => exact S1w62
  | 63, _ => exact S1w63
  | 64, _ => exact S1w64
  | 65, _ => exact S1w65
  | 66, _ => exact S1w66
  | 67, _ => exact S1w67
  | 68, _ => exact S1w68
  | 69, _ => exact S1w69
  | 70, _ => exact S1w70
  | 71, _ => exact S1w71
  | 72, _ => exact S1w72
  | 73, _ => exact S1w73
  | 74, _ => exact S1w74
  | 75, _ => exact S1w75
  | 76, _ => exact S1w76
  | 77, _ => exact S1w77
  | 78, _ => exact S1w78
  | 79, _ => exact S1w79
  | k + 80, h => exact absurd h (by omega)
theorem S1values : ∀ H ∈ reps6, valueQ 6 S1C H ≤ S1C.bnd.getD (redsL 6 H) 0 :=
  all_chunks _ 64 80 (by rw [length_reps6]; decide) fun j hj =>
    ok_of_chk S1L S1C S1Off S1Bm S1checked S1S _ (S1walked j hj) (by decide +kernel)
theorem six1 (w : ℕ) (neg : cb w 41 6 (fun i => S1B.getD i 0) < 0) :
    Excluded 6 (mkCase ⟨7,13,41,w,17,18,19,19,false⟩ S1I S1B 1) :=
  excluded_any (z := 6) (by decide) moves6 reps6 full6 ⟨7,13,41,0,17,18,19,19,false⟩ S1I S1B 1 w (fun t ht => by
    match t, ht with
    | 0, _ => exact S1nosize0
    | 1, _ => exact S1nosize1
    | 2, _ => exact S1nosize2
    | 3, _ => exact S1nosize3
    | 4, _ => exact S1nosize4
    | k + 5, h => exact absurd h (by omega)) S1values neg
end LeapsInBounds.Proofs.BookRamsey713
