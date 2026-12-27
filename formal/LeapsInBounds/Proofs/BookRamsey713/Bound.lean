module
public import LeapsInBounds.Proofs.BookRamsey713.Split
public import LeapsInBounds.Proofs.BookRamsey713.Batch1
public import LeapsInBounds.Proofs.BookRamsey713.S0C
public import LeapsInBounds.Proofs.BookRamsey713.S1C
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem lows : ∀ w, 1 ≤ w → w ≤ 40 → NoLow w := by
  intro w h1 h2
  interval_cases w
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 1 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 2 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 3 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 4 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 5 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 6 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 7 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 8 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 9 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 10 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 11 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 12 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 13 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 14 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 15 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 16 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 17 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 6) (m := 7) (n := 13) (e := 17) (D := 19) G (six1 18 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 19 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 20 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 21 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 22 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 23 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 24 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 25 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 26 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 27 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 28 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 29 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 30 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 31 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 32 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 33 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 34 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 35 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 36 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 37 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 38 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 39 (by decide +kernel)) hr hb hlo hhi hw
  · exact fun G _ hr hb hlo hhi hw => no_low (z := 5) (m := 7) (n := 13) (e := 17) (D := 19) G (fu17_18_40 40 (by decide +kernel)) hr hb hlo hhi hw
theorem upper  : LeapsInBounds.BookRamsey.UpperBound 7 13 41 :=
  upper_of
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 14) (lo := 13) (hi := 14) G xmax_14 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 15) (lo := 12) (hi := 15) G xmax_15 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 16) (lo := 11) (hi := 16) G xmax_16 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 17) (lo := 10) (hi := 17) G xmax_17 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 20) (lo := 8) (hi := 20) G xmax_20 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 21) (lo := 8) (hi := 21) G xmax_21 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 22) (lo := 8) (hi := 22) G xmax_22 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 23) (lo := 8) (hi := 23) G xmax_23 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 24) (lo := 8) (hi := 24) G xmax_24 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 25) (lo := 8) (hi := 25) G xmax_25 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 26) (lo := 8) (hi := 26) G xmax_26 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 9) (lo := 9) (hi := 18) G xmin18_9 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 10) (lo := 10) (hi := 18) G xmin18_10 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 11) (lo := 11) (hi := 18) G xmin18_11 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 12) (lo := 12) (hi := 18) G xmin18_12 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 13) (lo := 13) (hi := 18) G xmin18_13 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 14) (lo := 14) (hi := 18) G xmin18_14 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 15) (lo := 15) (hi := 18) G xmin18_15 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 16) (lo := 16) (hi := 18) G xmin18_16 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 17) (lo := 17) (hi := 18) G xmin18_17 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 8) (lo := 8) (hi := 19) G xmin19_8 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 9) (lo := 9) (hi := 19) G xmin19_9 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 10) (lo := 10) (hi := 19) G xmin19_10 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 11) (lo := 11) (hi := 19) G xmin19_11 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 12) (lo := 12) (hi := 19) G xmin19_12 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 13) (lo := 13) (hi := 19) G xmin19_13 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 14) (lo := 14) (hi := 19) G xmin19_14 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 5) (m := 7) (n := 13) (d := 15) (lo := 15) (hi := 19) G xmin19_15 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun G _ hr hb v hd hlo hhi => no_root (z := 6) (m := 7) (n := 13) (d := 16) (lo := 16) (hi := 19) G six0 hr hb v hd (fun x _ => by have := hlo x; omega) (fun x _ => by have := hhi x; omega))
    (fun w h1 h2 => lows w h1 h2)
end LeapsInBounds.Proofs.BookRamsey713
