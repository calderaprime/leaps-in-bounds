module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# The sphere-covering bound for covering codes over any alphabet

A `q`-ary code of length `n` and covering radius `R` has at least `qⁿ / V_q(n, R)`
words, where `V_q(n, R) = ∑_{i ≤ R} C(n, i) (q - 1)^i` is the number of words in a
Hamming ball of radius `R` in `{0, …, q - 1}ⁿ`: the balls around the codewords
cover all `qⁿ` words. No linearity or other structure of the code is assumed.

`card_ball` computes the ball size exactly, by splitting a ball along its first
coordinate (`V_q(n + 1, R + 1) = V_q(n, R + 1) + (q - 1) V_q(n, R)`);
`sphere_covering` is the counting bound `qⁿ ≤ |C| V_q(n, R)`, and
`lowerBound_of_volume` turns it into `LowerBound q n R k` whenever
`(k - 1) V_q(n, R) < qⁿ`. For instances, `lowerBound_of_volumeFast` takes the
same condition with `V_q(n, R)` written through descending factorials
(`C(n, i) = n (n - 1) ⋯ (n - i + 1) / i!`), which the kernel evaluates in a
number of steps linear in `n` and `R`, so each instance is a small arithmetic
check by `decide`.

This generalizes two modules of this repository to every alphabet size and radius:
- `TernaryCoveringSphere` (by daniel-munro; `q = 3`, any `R`), whose ball volume
  and proof follow A. Florath's CoveringCodes library
  (https://github.com/florath/covering-codes-lean, `CoveringCodes/Bounds/Balls.lean`
  and `CoveringCodes/Bounds/SphereCoveringBound.lean`; Copyright (c) 2026,
  Andreas Florath, BSD 3-Clause License). The proof here is that proof with the
  ternary alphabet replaced by `Fin q` and `2` by `q - 1`.
- `QaryCoveringRadiusOne` (by weiwenlan; `R = 1`, any `q`).

The sphere-covering bound is classical; written for the Leaps in Bounds registry
by AI agents (Claude).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.QaryCoveringSphere

open LeapsInBounds.CoveringCode Finset

/-- The number of `q`-ary words within distance `R` of a given word of length
`n`: `V_q(n, R) = ∑_{i ≤ R} C(n, i) (q - 1)^i`. -/
def volume (q n R : ℕ) : ℕ :=
  ∑ i ∈ range (R + 1), n.choose i * (q - 1) ^ i

/-- The Hamming ball of radius `R` around `c`. -/
def ball {q n : ℕ} (c : Fin n → Fin q) (R : ℕ) : Finset (Fin n → Fin q) :=
  univ.filter fun x => hammingDist x c ≤ R

lemma mem_ball {q n : ℕ} (x c : Fin n → Fin q) (R : ℕ) :
    x ∈ ball c R ↔ hammingDist x c ≤ R := by
  simp [ball]

lemma hammingDist_eq_tail {q n : ℕ} (x c : Fin (n + 1) → Fin q) :
    hammingDist x c =
      (if x 0 = c 0 then 0 else 1) + hammingDist (Fin.tail x) (Fin.tail c) := by
  conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail c]
  unfold hammingDist
  rw [Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ, ne_eq]
  split_ifs <;> simp

lemma volume_zero_left (q R : ℕ) : volume q 0 R = 1 := by
  simp [volume, Finset.sum_range_succ', Nat.choose_zero_succ]

lemma volume_zero_right (q n : ℕ) : volume q n 0 = 1 := by
  simp [volume]

private lemma sum_choose_succ (a n m : ℕ) :
    ∑ i ∈ range (m + 2), (n + 1).choose i * a ^ i =
      ∑ i ∈ range (m + 2), n.choose i * a ^ i +
        a * ∑ i ∈ range (m + 1), n.choose i * a ^ i := by
  induction m with
  | zero => simp [Finset.sum_range_succ, Nat.choose_succ_succ']; ring
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun i => n.choose i * a ^ i) (m + 2),
      Finset.sum_range_succ (fun i => n.choose i * a ^ i) (m + 1),
      Nat.choose_succ_succ' n (m + 1)]
    ring

lemma volume_succ_succ (q n R : ℕ) :
    volume q (n + 1) (R + 1) = volume q n (R + 1) + (q - 1) * volume q n R :=
  sum_choose_succ (q - 1) n R

lemma card_ball_zero_left {q : ℕ} (c : Fin 0 → Fin q) (R : ℕ) : (ball c R).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨c, ?_⟩
  ext x
  simp only [mem_ball, Finset.mem_singleton]
  constructor
  · intro _; exact Subsingleton.elim _ _
  · intro h; subst h; simp

lemma card_ball_zero_right {q n : ℕ} (c : Fin n → Fin q) : (ball c 0).card = 1 := by
  have : ball c 0 = {c} := by ext x; simp [mem_ball, hammingDist_eq_zero]
  rw [this, Finset.card_singleton]

private lemma card_ne {q : ℕ} (a : Fin q) :
    (univ.filter fun v : Fin q => v ≠ a).card = q - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- Splitting the ball by the first coordinate: the words agreeing with the
center there form a ball of the same radius in the tail, and for each of the
`q - 1` other values, a ball of radius one less. -/
lemma card_ball_succ_succ {q n : ℕ} (c : Fin (n + 1) → Fin q) (R : ℕ) :
    (ball c (R + 1)).card =
      (ball (Fin.tail c) (R + 1)).card + (q - 1) * (ball (Fin.tail c) R).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun x => x 0 = c 0)]
  congr 1
  · apply Finset.card_bij (fun x _ => Fin.tail x)
    · intro x hx
      simp only [Finset.mem_filter, mem_ball] at hx ⊢
      have h := hx.1
      rw [hammingDist_eq_tail, ite_eq_left hx.2, zero_add] at h
      exact h
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter] at hx₁ hx₂
      rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, hx₁.2, hx₂.2, h]
    · intro y hy
      refine ⟨Fin.cons (c 0) y, ?_, Fin.tail_cons _ _⟩
      simp only [Finset.mem_filter, mem_ball, Fin.cons_zero, and_true]
      rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]
      simpa [mem_ball] using hy
  · have : ((ball c (R + 1)).filter fun x => ¬x 0 = c 0).card =
        ((univ.filter fun v : Fin q => v ≠ c 0) ×ˢ ball (Fin.tail c) R).card := by
      apply Finset.card_bij (fun x _ => (x 0, Fin.tail x))
      · intro x hx
        simp only [Finset.mem_filter, mem_ball] at hx
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, mem_ball]
        refine ⟨hx.2, ?_⟩
        have h := hx.1
        rw [hammingDist_eq_tail, ite_eq_right hx.2] at h
        omega
      · intro x₁ _ x₂ _ h
        simp only [Prod.mk.injEq] at h
        rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h.1, h.2]
      · rintro ⟨v, y⟩ hvy
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_ball] at hvy
        refine ⟨Fin.cons v y, ?_, by simp⟩
        simp only [Finset.mem_filter, Fin.cons_zero, mem_ball]
        refine ⟨?_, hvy.1⟩
        rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right hvy.1, Fin.tail_cons]
        omega
    rw [this, Finset.card_product, card_ne]

/-- Every Hamming ball of radius `R` in `{0, …, q - 1}ⁿ` has `V_q(n, R)` words. -/
theorem card_ball {q n : ℕ} (c : Fin n → Fin q) (R : ℕ) : (ball c R).card = volume q n R := by
  induction n generalizing R with
  | zero => rw [card_ball_zero_left, volume_zero_left]
  | succ n ih =>
    cases R with
    | zero => rw [card_ball_zero_right, volume_zero_right]
    | succ R => rw [card_ball_succ_succ, volume_succ_succ, ih, ih]

/-- The sphere-covering bound: `qⁿ ≤ |C| · V_q(n, R)` for every `q`-ary code `C`
of length `n` and covering radius `R`. -/
theorem sphere_covering {q n R : ℕ} (C : Finset (Fin n → Fin q)) (hC : IsCovering R C) :
    q ^ n ≤ C.card * volume q n R := by
  have hcover : (univ : Finset (Fin n → Fin q)) ⊆ C.biUnion fun c => ball c R := by
    intro x _
    obtain ⟨c, hc, hd⟩ := hC x
    exact Finset.mem_biUnion.mpr ⟨c, hc, (mem_ball x c R).mpr hd⟩
  calc q ^ n = (univ : Finset (Fin n → Fin q)).card := by simp
    _ ≤ (C.biUnion fun c => ball c R).card := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ C, (ball c R).card := Finset.card_biUnion_le
    _ = C.card * volume q n R := by simp [card_ball]

/-- `K_q(n, R) ≥ k` whenever `(k - 1) · V_q(n, R) < qⁿ`. -/
theorem lowerBound_of_volume {q n R k : ℕ} (h : (k - 1) * volume q n R < q ^ n) :
    LowerBound q n R k := by
  intro C hC
  have := sphere_covering C hC
  by_contra hk
  have : C.card * volume q n R ≤ (k - 1) * volume q n R := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `V_q(n, R)` with each binomial coefficient written as a quotient of a
descending factorial by a factorial; the kernel evaluates it in a number of
steps linear in `n` and `R`. -/
def volumeFast (q n R : ℕ) : ℕ :=
  ∑ i ∈ range (R + 1), n.descFactorial i / i.factorial * (q - 1) ^ i

theorem volume_eq_volumeFast (q n R : ℕ) : volume q n R = volumeFast q n R := by
  unfold volume volumeFast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.choose_eq_descFactorial_div_factorial]

/-- `K_q(n, R) ≥ k` whenever `(k - 1) · V_q(n, R) < qⁿ`, with the volume in the
form that `decide` evaluates quickly. -/
theorem lowerBound_of_volumeFast {q n R k : ℕ} (h : (k - 1) * volumeFast q n R < q ^ n) :
    LowerBound q n R k :=
  lowerBound_of_volume (by rwa [volume_eq_volumeFast])

end LeapsInBounds.Proofs.QaryCoveringSphere
