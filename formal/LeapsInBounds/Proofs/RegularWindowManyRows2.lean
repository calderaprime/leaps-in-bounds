module

public import LeapsInBounds.Proofs.RegularWindowManyRows
import Mathlib.Tactic

/-!
# Regular graphs of girth at least `2k - 3`: a sharper cap for the row sum of `F (k-2) B`

Notation of `RegularWindowManyRows`. For a vertex `y` at distance `k - 2` from `x` the surplus
`sA y` is the number of neighbours of `y` at the same distance (`sA_eq`), and each of these has
surplus at least `1`. So `2 sA y ≤ alOf` (`two_sA_le`: a vertex of a graph is on at most half of
the ends of its edges), hence `∑ sA² ≤ alOf² / 2` and
`∑_y f (k-2) y * b y ≤ alOf² / 2 + beOf² + beOf` (`p2_le_half`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d e i : ℕ}

namespace Many

variable (h : Reg G d (i + 4) e) (P : LongPairs G (2 * i + 5))
include h P

/-- At distance `k - 2` the surplus is the number of neighbours at the same distance. -/
lemma sA_eq {x y : V} (hy : 1 ≤ walkNum G (i + 2) x y) :
    sA G i x y = ∑ w ∈ G.neighborFinset y, walkNum G (i + 2) x w := by
  have R2 := rec2 h x y
  have c1 : walkNum G (i + 1) x y = 0 := eq_zero h P hy (by omega) (by omega)
  have c2 : walkNum G (i + 2) x y = 1 := le_antisymm (le_one h P le_rfl x y) hy
  rw [c1, mul_zero, add_zero] at R2
  unfold sA
  rw [c2, one_mul, R2]

/-- **A vertex has at most half of the surplus at distance `k - 2`.** -/
lemma two_sA_le (x y : V) : 2 * sA G i x y ≤ alOf G i x := by
  rcases Nat.eq_zero_or_pos (walkNum G (i + 2) x y) with c | c
  · unfold sA
    rw [c, zero_mul, mul_zero]
    exact Nat.zero_le _
  · have e1 := sA_eq h P c
    have le : ∑ w ∈ G.neighborFinset y, walkNum G (i + 2) x w ≤
        ∑ w ∈ G.neighborFinset y, sA G i x w := by
      refine sum_le_sum fun w hw => ?_
      rcases Nat.eq_zero_or_pos (walkNum G (i + 2) x w) with cw | cw
      · rw [cw]; exact Nat.zero_le _
      · rw [sA_eq h P cw]
        have hy' : y ∈ G.neighborFinset w :=
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw).symm
        have s1 := single_le_sum (f := walkNum G (i + 2) x) (fun _ _ => Nat.zero_le _) hy'
        have s2 := le_one h P le_rfl x w
        omega
    have tot := sum_le_sum_of_subset (f := sA G i x)
      (subset_univ (insert y (G.neighborFinset y)))
    rw [sum_insert (by simp)] at tot
    unfold alOf
    omega

/-- **`∑_y f (k-2) y * b y ≤ alOf² / 2 + beOf² + beOf`.** -/
theorem p2_le_half (x : V) :
    p2Of G i x ≤ alOf G i x ^ 2 / 2 + beOf G i x ^ 2 + beOf G i x := by
  rw [p2_formula h P]
  have h1 : ∑ y, sA G i x y ^ 2 ≤ alOf G i x ^ 2 / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc (∑ y, sA G i x y ^ 2) * 2 = ∑ y, sA G i x y * (2 * sA G i x y) := by
          rw [sum_mul]; exact sum_congr rfl fun y _ => by ring
      _ ≤ ∑ y, sA G i x y * alOf G i x :=
          sum_le_sum fun y _ => Nat.mul_le_mul_left _ (two_sA_le h P x y)
      _ = alOf G i x ^ 2 := by rw [← sum_mul, pow_two]; rfl
  have h2 := sum_sq_le (sB G i x)
  have e1 : ∑ y, (sA G i x y ^ 2 + sB G i x y * (sB G i x y + 1)) =
      ∑ y, sA G i x y ^ 2 + ∑ y, sB G i x y ^ 2 + ∑ y, sB G i x y := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [e1]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) le_rfl

end Many

end LeapsInBounds.Proofs.RegularWindow
