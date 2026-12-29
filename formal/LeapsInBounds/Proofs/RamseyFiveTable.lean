import LeapsInBounds.Proofs.RamseySixLow
import LeapsInBounds.Proofs.RamseyThreeTable
import LeapsInBounds.Proofs.RamseyThreeReps

/-!
# Three colors: the table of bounds, smaller cells first (generated)

`okFive i mask D` runs the checker on the certificate packed in `D` for entry `i`, with the entries
before `i` and `twoLow` as the known bounds: the first 20 entries of the two-color table, and what
the recursion gives from them for larger cells.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

def fiveTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (3, 3, 3, 17), (3, 3, 4, 32), (3, 3, 5, 57), (3, 4, 4, 72), (3, 3, 6, 89), (3, 4, 5, 142),
  (4, 4, 4, 199), (3, 3, 7, 135), (3, 4, 6, 255), (3, 5, 5, 326), (4, 4, 5, 440),
  (3, 3, 8, 191), (3, 4, 7, 427), (3, 5, 6, 627), (4, 4, 6, 895), (4, 5, 5, 1132),
  (3, 3, 9, 262), (3, 4, 8, 678), (3, 5, 7, 1137), (3, 6, 6, 1334), (4, 4, 7, 1670),
  (4, 5, 6, 2494), (5, 5, 5, 3267), (3, 3, 10, 349), (3, 4, 9, 1022), (3, 5, 8, 1968),
  (3, 6, 7, 2601), (4, 4, 8, 2911), (4, 5, 7, 5069), (4, 6, 6, 6024), (5, 5, 6, 7865),
  (3, 4, 10, 1539), (3, 5, 9, 3323), (3, 6, 8, 5055), (3, 7, 7, 5751), (4, 4, 9, 4953),
  (4, 5, 8, 9947), (4, 6, 7, 13693), (5, 5, 7, 17381), (5, 6, 6, 20735), (3, 5, 10, 5365),
  (3, 6, 9, 9200), (3, 7, 8, 11842), (4, 4, 10, 8030), (4, 5, 9, 18222), (4, 6, 8, 28694),
  (4, 7, 7, 33136), (5, 5, 8, 37274), (5, 6, 7, 51808), (6, 6, 6, 62204), (3, 6, 10, 15891),
  (3, 7, 9, 22901), (3, 8, 8, 25757), (4, 5, 10, 31615), (4, 6, 9, 56115), (4, 7, 8, 73671),
  (5, 5, 9, 73717), (5, 6, 8, 117775), (5, 7, 7, 136751), (6, 6, 7, 165819), (3, 7, 10, 41978),
  (3, 8, 9, 52590), (4, 6, 10, 103620), (4, 7, 9, 152686), (4, 8, 8, 173098),
  (5, 5, 10, 136946), (5, 6, 9, 247606), (5, 7, 8, 328196), (6, 6, 8, 401368),
  (6, 7, 7, 468388), (3, 8, 10, 101687), (3, 9, 9, 113045), (4, 7, 10, 298283),
  (4, 8, 9, 378373), (5, 6, 10, 488171), (5, 7, 9, 728487), (5, 8, 8, 829489),
  (6, 6, 9, 896579), (6, 7, 8, 1197951), (7, 7, 7, 1405163), (3, 9, 10, 229716),
  (4, 8, 10, 778342), (4, 9, 9, 869790), (5, 7, 10, 1514940), (5, 8, 9, 1936348),
  (6, 6, 10, 1872920), (6, 7, 9, 2823016), (6, 8, 8, 3225390), (7, 7, 8, 3801064),
  (3, 10, 10, 489401), (4, 9, 10, 1877847), (5, 8, 10, 4229629), (5, 9, 9, 4742485),
  (6, 7, 10, 6210875), (6, 8, 9, 7984753), (7, 7, 9, 9447095), (7, 8, 8, 10827517),
  (4, 10, 10, 4245094), (5, 9, 10, 10849960), (6, 8, 10, 18425256), (6, 9, 9, 20711990),
  (7, 7, 10, 21868844), (7, 8, 9, 28259364), (8, 8, 8, 32482550), (5, 10, 10, 25945013),
  (6, 9, 10, 49987205), (7, 8, 10, 68553463), (7, 9, 9, 77230717), (8, 8, 9, 89001277),
  (6, 10, 10, 125919422), (7, 9, 10, 195771384), (8, 8, 10, 226108202), (8, 9, 9, 255233270),
  (7, 10, 10, 517462189), (8, 9, 10, 677112855), (9, 9, 9, 765699809), (8, 10, 10, 1871687898),
  (9, 9, 10, 2119925518), (9, 10, 10, 6111538933), (10, 10, 10, 18334616798)]

def twoLow : List (ℕ × ℕ × ℕ) := sixTable.take 20 ++ [
  (4, 10, 169), (5, 9, 335), (6, 8, 488), (7, 7, 550), (5, 10, 504), (6, 9, 823), (7, 8, 1037),
  (6, 10, 1327), (7, 9, 1860), (8, 8, 2074), (7, 10, 3187), (8, 9, 3933), (8, 10, 7120),
  (9, 9, 7866), (9, 10, 14985), (10, 10, 29970)]

lemma twoTo_rec {i : ℕ} (h : ∀ e ∈ twoLow.take i, Good2 e)
    (c : recOk (twoLow.take i) (twoLow.getD i (0, 0, 0)) = true) : ∀ e ∈ twoLow.take (i + 1), Good2 e :=
  take_step h (recOk_good h c)

lemma twoLow_good : ∀ e ∈ twoLow, Good2 e := by
  have h : ∀ e ∈ twoLow.take 20, Good2 e := by
    rw [show twoLow.take 20 = sixTable.take 20 by decide +kernel]
    exact sixTo20
  replace h := twoTo_rec (i := 20) h (by decide +kernel)
  replace h := twoTo_rec (i := 21) h (by decide +kernel)
  replace h := twoTo_rec (i := 22) h (by decide +kernel)
  replace h := twoTo_rec (i := 23) h (by decide +kernel)
  replace h := twoTo_rec (i := 24) h (by decide +kernel)
  replace h := twoTo_rec (i := 25) h (by decide +kernel)
  replace h := twoTo_rec (i := 26) h (by decide +kernel)
  replace h := twoTo_rec (i := 27) h (by decide +kernel)
  replace h := twoTo_rec (i := 28) h (by decide +kernel)
  replace h := twoTo_rec (i := 29) h (by decide +kernel)
  replace h := twoTo_rec (i := 30) h (by decide +kernel)
  replace h := twoTo_rec (i := 31) h (by decide +kernel)
  replace h := twoTo_rec (i := 32) h (by decide +kernel)
  replace h := twoTo_rec (i := 33) h (by decide +kernel)
  replace h := twoTo_rec (i := 34) h (by decide +kernel)
  replace h := twoTo_rec (i := 35) h (by decide +kernel)
  rwa [show twoLow.take 36 = twoLow by decide +kernel] at h

/-- The entries before `i` hold. -/
def FiveTo (i : ℕ) : Prop := ∀ e ∈ fiveTable.take i, Good3 e

def okFive (i mask D : ℕ) : Bool :=
  check 3 3 120 threeUnits threeReps5 ![(fiveTable.getD i (0, 0, 0, 0)).1,
      (fiveTable.getD i (0, 0, 0, 0)).2.1, (fiveTable.getD i (0, 0, 0, 0)).2.2.1]
    (fiveTable.getD i (0, 0, 0, 0)).2.2.2 (U3 twoLow (fiveTable.take i)) mask (unpack 27 D)

lemma FiveTo.cert {i mask D : ℕ} (h : FiveTo i) (c : okFive i mask D = true) : FiveTo (i + 1) :=
  take_step h (three_good (U3_good twoLow_good h) c)

lemma FiveTo.rec {i : ℕ} (h : FiveTo i)
    (c : recOk3 twoLow (fiveTable.take i) (fiveTable.getD i (0, 0, 0, 0)) = true) : FiveTo (i + 1) :=
  take_step h (recOk3_good twoLow_good h c)

lemma FiveTo.upper {i a b c n : ℕ} (h : FiveTo i) (m : (a, b, c, n) ∈ fiveTable.take i) :
    ThreeColorRamsey.UpperBound a b c n := toUpper3 (h _ m)

end LeapsInBounds.Proofs.RamseyPoints
