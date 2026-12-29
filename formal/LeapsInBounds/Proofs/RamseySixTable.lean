import LeapsInBounds.Proofs.RamseyPointsPack
import LeapsInBounds.Proofs.RamseyTwoTable
import LeapsInBounds.Proofs.RamseyTwoReps

/-!
# Two colors: the table of bounds, smaller cells first (generated)

`okSix i mask D` runs the checker on the certificate packed in `D` for entry `i`, with the entries
before `i` as the known bounds.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

def sixTable : List (ℕ × ℕ × ℕ) := [
  (3, 3, 6), (3, 4, 9), (3, 5, 14), (4, 4, 18), (3, 6, 18), (4, 5, 28), (3, 7, 25), (4, 6, 43),
  (5, 5, 51), (3, 8, 31), (4, 7, 61), (5, 6, 85), (3, 9, 39), (4, 8, 91), (5, 7, 140),
  (6, 6, 158), (3, 10, 47), (4, 9, 122), (5, 8, 213), (6, 7, 275), (3, 11, 58), (4, 10, 161),
  (5, 9, 314), (6, 8, 452), (7, 7, 508), (3, 12, 68), (4, 11, 209), (5, 10, 442), (6, 9, 708),
  (7, 8, 883), (3, 13, 80), (4, 12, 274), (5, 11, 635), (6, 10, 1095), (7, 9, 1521),
  (8, 8, 1702), (3, 14, 91), (4, 13, 342), (5, 12, 872), (6, 11, 1639), (7, 10, 2463),
  (8, 9, 3039), (3, 15, 106), (4, 14, 418), (5, 13, 1169), (6, 12, 2408), (7, 11, 3901),
  (8, 10, 5133), (9, 9, 5704), (4, 15, 514), (5, 14, 1515), (6, 13, 3406), (7, 12, 5994),
  (8, 11, 8585), (9, 10, 10245), (5, 15, 1999), (6, 14, 4738), (7, 13, 9061), (8, 12, 14112),
  (9, 11, 18067), (10, 10, 19587), (6, 15, 6546), (7, 14, 13161), (8, 13, 22174),
  (9, 12, 30776), (10, 11, 35918), (7, 15, 19142), (8, 14, 33664), (9, 13, 50677),
  (10, 12, 63449), (8, 15, 50965), (9, 14, 80705), (10, 13, 109401), (9, 15, 128072),
  (10, 14, 183038), (10, 15, 300621)]

/-- The entries before `i` hold. -/
def SixTo (i : ℕ) : Prop := ∀ e ∈ sixTable.take i, Good2 e

def okSix (i mask D : ℕ) : Bool :=
  check 2 4 720 twoUnits twoReps6 ![(sixTable.getD i (0, 0, 0)).1, (sixTable.getD i (0, 0, 0)).2.1]
    (sixTable.getD i (0, 0, 0)).2.2 (U2 (sixTable.take i)) mask (unpack 16 D)

lemma take_step {β : Type} {P : β → Prop} {l : List β} {i : ℕ} {d : β} (h : ∀ e ∈ l.take i, P e)
    (g : P (l.getD i d)) : ∀ e ∈ l.take (i + 1), P e := by
  intro e he
  rw [List.take_add_one, List.mem_append] at he
  rcases he with he | he
  · exact h e he
  · rw [List.getD_eq_getElem?_getD] at g
    cases hl : l[i]? with
    | none => simp [hl] at he
    | some a =>
      simp only [hl, Option.toList_some, List.mem_singleton, Option.getD_some] at he g
      exact he ▸ g

lemma SixTo.cert {i mask D : ℕ} (h : SixTo i) (c : okSix i mask D = true) : SixTo (i + 1) :=
  take_step h (two_good (U2_good h) c)

lemma SixTo.rec {i : ℕ} (h : SixTo i)
    (c : recOk (sixTable.take i) (sixTable.getD i (0, 0, 0)) = true) : SixTo (i + 1) :=
  take_step h (recOk_good h c)

lemma SixTo.upper {i k l n : ℕ} (h : SixTo i) (c : (k, l, n) ∈ sixTable.take i) :
    Ramsey.UpperBound k l n := toUpper2 (h _ c)

end LeapsInBounds.Proofs.RamseyPoints
