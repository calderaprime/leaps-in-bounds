module

public import LeapsInBounds.Proofs.BookRamseyRow4.Tables
public import LeapsInBounds.Proofs.BookRamseyRow4.SignSumE
public import LeapsInBounds.Proofs.BookRamseyRow4.RegularSign
public import LeapsInBounds.Proofs.BookRamseyRow4.Poly19
public import LeapsInBounds.Proofs.BookRamseyRow4.RedDeficit
public import LeapsInBounds.Proofs.BookRamseyRow4.End19

@[expose] public section

/-!
# `R(B_4, B_19) ≤ 45`: regularity

By the screen the maximum degree is 16 (`retained19`). The loss rows give `21 A1 + 3 A2 ≤ 180`, so `A1 ≤ 6` (it is even),
and a loss `a ≥ 1` needs `4 - 10a - a^2 + A1 ≥ 0`, that is `A1 ≥ 7`. So the colouring is 16-regular (`reg19`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C19

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 45 → Fin 45 → ℤ}

section

variable (h : Avoiding 3 (19 - 1) A)
include h

/-- Step 1: the colouring is 16-regular. -/
theorem reg19 : ∀ v, deg A v = 16 := by
  obtain ⟨u, hu, hu16⟩ := retained19 h
  have hmax : ∀ v, deg A v ≤ 16 := fun v => hu16 ▸ hu v
  -- losses
  set a : Fin 45 → ℤ := fun v => 16 - deg A v with ha
  have a0 : ∀ v, 0 ≤ a v := fun v => by simp only [ha]; linarith [hmax v]
  set A1 := ∑ v, a v
  set L : Fin 45 → ℤ := fun v => ∑ x, A v x * a x
  -- the loss rows
  have F : ∀ v, rowDeficit 3 (19 - 1) A v = 4 - 8 * a v - a v ^ 2 - A1 + 2 * L v := by
    intro v
    have e := deficit_row_sum 3 (19 - 1) A v
    have hs : ∑ j, deg A j = 720 - A1 := by
      simp only [A1, ha, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hl : ∑ j, A v j * deg A j = 16 * deg A v - L v := by
      simp only [L, ha, mul_sub, sum_sub_distrib, ← sum_mul]; unfold deg; ring
    rw [hs, hl] at e
    rw [e]; simp only [ha]; push_cast; ring
  have s0 : ∀ v, 0 ≤ rowDeficit 3 (19 - 1) A v := fun v => row_deficit_nonnegative h v
  -- the total budget: 180 - 21 A1 - 3 A2 ≥ 0
  have tot : 0 ≤ ∑ v, (4 - 21 * a v - 3 * a v ^ 2) := by
    have g := global_deficit_sum (A := A) 3 (19 - 1) h.symm
    have : ∀ v, beta 45 3 (19 - 1) (deg A v) = 4 - 21 * a v - 3 * a v ^ 2 := by
      intro v; simp only [ha]; unfold beta; push_cast; ring
    rw [sum_congr rfl (fun v _ => this v)] at g
    rw [← g]; exact sum_nonneg (fun v _ => s0 v)
  have A1le : A1 ≤ 7 := by
    have : ∀ v, a v ≤ a v ^ 2 := fun v => by nlinarith [a0 v]
    have := sum_le_sum (fun v (_ : v ∈ univ) => this v)
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
    push_cast at tot
    linarith
  have A1nn : 0 ≤ A1 := sum_nonneg (fun v _ => a0 v)
  -- A1 is even
  have A1ev : Even A1 := by
    have ev : Even (∑ v, deg A v) := by
      have e2 : ∑ v, deg A v = 2 * ∑ v, ∑ x, if v < x then A v x else 0 := by
        unfold deg
        have sw : ∑ v, ∑ x, (if x < v then A v x else 0) = ∑ v, ∑ x, (if v < x then A v x else 0) := by
          rw [sum_comm]; apply sum_congr rfl; intro v _; apply sum_congr rfl; intro x _; rw [h.symm]
        have split : ∀ v x, A v x = (if v < x then A v x else 0) + (if x < v then A v x else 0) := by
          intro v x
          rcases lt_trichotomy v x with c | c | c
          · rw [ite_eq_left c, ite_eq_right (not_lt.mpr c.le)]; ring
          · subst c; rw [h.loopless]; simp
          · rw [ite_eq_right (not_lt.mpr c.le), ite_eq_left c]; ring
        rw [sum_congr rfl (fun v _ => sum_congr rfl (fun x _ => split v x))]
        simp only [sum_add_distrib, sw]; ring
      rw [e2]; exact even_two_mul _
    have : A1 = 720 - ∑ v, deg A v := by
      simp only [A1, ha, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [this]
    obtain ⟨c, hc⟩ := ev
    exact ⟨360 - c, by rw [hc]; ring⟩
  -- L_v ≤ A1 - a_v
  have Lle : ∀ v, L v ≤ A1 - a v := by
    intro v
    have : L v ≤ ∑ x, (if x = v then 0 else a x) := by
      apply sum_le_sum; intro x _
      split_ifs with e
      · subst e; rw [h.loopless]; simp
      · rcases h.binary v x with b | b <;> rw [b] <;> linarith [a0 x]
    have e : ∑ x, (if x = v then 0 else a x) = A1 - a v := by
      have : ∀ x, (if x = v then 0 else a x) = a x - if x = v then a x else 0 := by
        intro x; split_ifs <;> ring
      rw [sum_congr rfl (fun x _ => this x), sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ v)]
    linarith
  have A1le6 : A1 ≤ 6 := by obtain ⟨c, hc⟩ := A1ev; omega
  -- no losses
  intro v
  have := F v; have := s0 v; have := Lle v; have := a0 v
  have : a v = 0 := by nlinarith
  simp only [ha] at this; linarith

end

end LeapsInBounds.Proofs.BookRamseyRow4.C19
