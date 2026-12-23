module

public import LeapsInBounds.Proofs.BookRamseyRow4.PageRules
public import LeapsInBounds.Proofs.BookRamseyRow4.RegularSign

@[expose] public section

/-!
# Red deficits of a regular colouring

For a `k`-regular colouring, the red deficit `r_v = ∑_{x ∼ v} D_vx` of a vertex is `3k - 2 e(N(v))` (`red_def_eq`),
so `r_v ≡ 3k (mod 2)`, and `r_v ≤ s_v` (`red_def_le`). The ordered red triangles number `∑_v (3k - r_v)`, a multiple
of 6 (`six_dvd_tri`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ}

/-- The red deficit of `v`. -/
def redDef (n : ℤ) (A : Fin N → Fin N → ℤ) (v : Fin N) : ℤ := ∑ x, A v x * deficit 3 (n - 1) A v x

/-- The ordered red triangles through `v` (twice the edges of the local graph). -/
def triAt (A : Fin N → Fin N → ℤ) (v : Fin N) : ℤ := ∑ x, ∑ z, A v x * A v z * A x z

section

variable {n k : ℤ} (h : Avoiding 3 (n - 1) A) (hreg : ∀ v, deg A v = k)
include h hreg

theorem red_def_eq (v : Fin N) : redDef n A v = 3 * k - triAt A v := by
  have pt : ∀ x, A v x * deficit 3 (n - 1) A v x = 3 * A v x - A v x * common A v x := by
    intro x
    rcases h.binary v x with e | e
    · rw [e]; ring
    · rw [e, red_common h v x e]; ring
  unfold redDef triAt
  rw [sum_congr rfl (fun x _ => pt x), sum_sub_distrib, ← mul_sum]
  have : ∑ x, A v x = k := hreg v
  rw [this]
  congr 1
  apply sum_congr rfl; intro x _
  unfold common
  rw [mul_sum]
  apply sum_congr rfl; intro z _
  rw [h.symm z x]; ring

theorem red_def_le (v : Fin N) : redDef n A v ≤ beta N 3 (n - 1) k := by
  rw [← Sign.rowDeficit_regular h hreg v]
  unfold redDef rowDeficit
  apply sum_le_sum; intro x _
  have := deficit_nonnegative h (r := 3) (b := n - 1) v x
  rcases h.binary v x with e | e <;> rw [e] <;> linarith

end

/-- `triAt` is even: swapping `x` and `z`. -/
theorem triAt_even (h : Avoiding r b A) (v : Fin N) : Even (triAt A v) := by
  -- ∑_{x,z} T = 2 ∑_{x < z} T
  have e : triAt A v = 2 * ∑ x, ∑ z, if x < z then A v x * A v z * A x z else 0 := by
    unfold triAt
    have sw : ∑ x, ∑ z, (if z < x then A v x * A v z * A x z else 0) =
        ∑ x, ∑ z, (if x < z then A v x * A v z * A x z else 0) := by
      rw [sum_comm]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro z _
      rw [h.symm z x]; split_ifs <;> ring
    have split : ∀ x z, A v x * A v z * A x z =
        (if x < z then A v x * A v z * A x z else 0) + (if z < x then A v x * A v z * A x z else 0) := by
      intro x z
      rcases lt_trichotomy x z with c | c | c
      · rw [ite_eq_left c, ite_eq_right (not_lt.mpr c.le)]; ring
      · subst c; rw [h.loopless]; simp
      · rw [ite_eq_right (not_lt.mpr c.le), ite_eq_left c]; ring
    rw [sum_congr rfl (fun x _ => sum_congr rfl (fun z _ => split x z))]
    simp only [sum_add_distrib, sw]
    ring
  rw [e]; exact even_two_mul _

/-- The ordered red triangles number a multiple of 6. -/
theorem six_dvd_tri (h : Avoiding r b A) : (6 : ℤ) ∣ ∑ v, triAt A v := by
  set T : Fin N → Fin N → Fin N → ℤ := fun v x z => A v x * A v z * A x z
  have Ts1 : ∀ v x z, T v x z = T x v z := by intro v x z; simp only [T]; rw [h.symm v x]; ring
  have Ts2 : ∀ v x z, T v x z = T v z x := by intro v x z; simp only [T]; rw [h.symm x z]; ring
  set S : Fin N → Fin N → Fin N → ℤ := fun v x z => if v < x ∧ x < z then T v x z else 0
  have split : ∀ v x z, T v x z = S v x z + S v z x + S x v z + S x z v + S z v x + S z x v := by
    intro v x z
    have p1 : T v x z = T v z x := Ts2 v x z
    have p2 : T v x z = T x v z := Ts1 v x z
    have p3 : T v x z = T x z v := (Ts1 v x z).trans (Ts2 x v z)
    have p4 : T v x z = T z v x := (Ts2 v x z).trans (Ts1 v z x)
    have p5 : T v x z = T z x v := p3.trans (Ts1 x z v)
    by_cases e1 : v = x
    · subst e1; simp only [S, T, h.loopless]; simp
    by_cases e2 : v = z
    · subst e2; simp only [S, T, h.loopless]; simp
    by_cases e3 : x = z
    · subst e3; simp only [S, T, h.loopless]; simp
    have q1 : (v : ℕ) ≠ x := fun e => e1 (Fin.ext e)
    have q2 : (v : ℕ) ≠ z := fun e => e2 (Fin.ext e)
    have q3 : (x : ℕ) ≠ z := fun e => e3 (Fin.ext e)
    simp only [S]
    split_ifs <;> simp only [Fin.lt_def] at * <;> first | (exfalso; omega) | linarith [p1, p2, p3, p4, p5]
  have tot : ∑ v, triAt A v = ∑ v, ∑ x, ∑ z, T v x z := rfl
  have r1 : ∑ v, ∑ x, ∑ z, S v z x = ∑ v, ∑ x, ∑ z, S v x z := sum_congr rfl (fun _ _ => sum_comm)
  have r2 : ∑ v, ∑ x, ∑ z, S x v z = ∑ v, ∑ x, ∑ z, S v x z := sum_comm
  have r3 : ∑ v, ∑ x, ∑ z, S x z v = ∑ v, ∑ x, ∑ z, S v x z := by
    rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_comm]
  have r4 : ∑ v, ∑ x, ∑ z, S z v x = ∑ v, ∑ x, ∑ z, S v x z := by
    rw [sum_congr rfl (fun v _ => sum_comm), sum_comm]
  have r5 : ∑ v, ∑ x, ∑ z, S z x v = ∑ v, ∑ x, ∑ z, S v x z := by
    rw [sum_congr rfl (fun v _ => sum_comm), sum_comm, sum_congr rfl (fun v _ => sum_comm)]
  rw [tot]
  rw [sum_congr rfl (fun v _ => sum_congr rfl (fun x _ => sum_congr rfl (fun z _ => split v x z)))]
  simp only [sum_add_distrib]
  rw [r1, r2, r3, r4, r5]
  exact ⟨∑ v, ∑ x, ∑ z, S v x z, by ring⟩

end LeapsInBounds.Proofs.BookRamseyRow4
