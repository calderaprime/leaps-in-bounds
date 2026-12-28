module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Tactic

/-!
# Radius-one coverings of `{0, …, q - 1}³`

A word of length three is within distance one of a codeword when they agree in
at least two coordinates. J. G. Kalbfleisch and R. G. Stanton (*A combinatorial
theorem of matching*, J. London Math. Soc. (1) 44 (1969) 60–64) showed
`K_q(3, 1) = ⌈q² / 2⌉`; this module proves the lower bounds `K₄(3, 1) ≥ 8` and
`K₅(3, 1) ≥ 13` (and, as a control, `K₃(3, 1) ≥ 5`) by the following counting.

Let `r_a` be the number of codewords starting with `a`, `s_b` the number whose
second symbol is `b`, and `P` the set of their first two symbols. If `(a, b) ∉ P`,
each of the `q` words `(a, b, z)` is covered by a codeword ending in `z` that
starts with `a` or has second symbol `b`; these are `q` different codewords, so
`r_a + s_b ≥ q`. Fix thresholds `t₁ + t₂ < q` and let `A = {a : r_a ≤ t₁}` and
`B = {b : s_b ≤ t₂}` (sizes `α`, `β`). Then `A × B ⊆ P`, so `r_a ≥ β` on `A` and
`s_b ≥ α` on `B`, and summing, `|C| ≥ αβ + (q - α)(t₁ + 1)` and
`|C| ≥ αβ + (q - β)(t₂ + 1)`. A finite case check on `α, β ≤ q` finishes.

The argument is written for this run (it is not taken from the paper).
Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringLengthThree

open LeapsInBounds.CoveringCode Finset

/-- The Hamming distance between words of length three, coordinate by coordinate. -/
public theorem dist_three {q : ℕ} (x c : Fin 3 → Fin q) :
    hammingDist x c = (if x 0 = c 0 then 0 else 1) + (if x 1 = c 1 then 0 else 1) +
      (if x 2 = c 2 then 0 else 1) := by
  unfold hammingDist
  rw [card_filter, Fin.sum_univ_three]
  simp only [ne_eq]
  split_ifs <;> simp_all

/-- The three-symbol word `(a, b, z)`. -/
@[expose] public def w3 {q : ℕ} (a b z : Fin q) : Fin 3 → Fin q := ![a, b, z]

/-- If no codeword starts with `(a, b)`, at least `q` codewords start with `a`
or have second symbol `b`. -/
public theorem cover_line {q : ℕ} (C : Finset (Fin 3 → Fin q)) (hC : IsCovering 1 C)
    (a b : Fin q) (hab : ∀ c ∈ C, ¬ (c 0 = a ∧ c 1 = b)) :
    q ≤ (C.filter fun c => c 0 = a).card + (C.filter fun c => c 1 = b).card := by
  classical
  have hpick : ∀ z : Fin q, ∃ c ∈ C, c 2 = z ∧ (c 0 = a ∨ c 1 = b) := by
    intro z
    obtain ⟨c, hc, hd⟩ := hC (w3 a b z)
    refine ⟨c, hc, ?_⟩
    rw [dist_three] at hd
    have h := hab c hc
    simp only [w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hd
    by_cases h0 : a = c 0
    · by_cases h1 : b = c 1
      · exact absurd ⟨h0.symm, h1.symm⟩ h
      · by_cases h2 : z = c 2
        · exact ⟨h2.symm, Or.inl h0.symm⟩
        · simp only [h0, h1, h2, ↓reduceIte] at hd
          omega
    · by_cases h1 : b = c 1
      · by_cases h2 : z = c 2
        · exact ⟨h2.symm, Or.inr h1.symm⟩
        · simp only [h0, h1, h2, ↓reduceIte] at hd
          omega
      · simp only [h0, h1, ↓reduceIte] at hd
        split_ifs at hd <;> omega
  choose f hfC hfz hfab using hpick
  have hinj : Function.Injective f := fun z z' h => by rw [← hfz z, ← hfz z', h]
  have hsub : univ.image f ⊆ C.filter fun c => c 0 = a ∨ c 1 = b := by
    intro c hc
    obtain ⟨z, -, rfl⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨hfC z, hfab z⟩
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, filter_or] at h1
  exact h1.trans (card_union_le _ _)

/-- The counting core: sizes `α`, `β` of the sets of rare first and second
symbols satisfy two lower bounds on `|C|`. -/
public theorem key {q : ℕ} (t₁ t₂ : ℕ) (ht : t₁ + t₂ < q) (C : Finset (Fin 3 → Fin q))
    (hC : IsCovering 1 C) :
    ∃ α β : ℕ, α ≤ q ∧ β ≤ q ∧ (1 ≤ α → β ≤ t₁) ∧ (1 ≤ β → α ≤ t₂) ∧
      α * β + (q - α) * (t₁ + 1) ≤ C.card ∧ α * β + (q - β) * (t₂ + 1) ≤ C.card := by
  classical
  set r : Fin q → ℕ := fun a => (C.filter fun c => c 0 = a).card with hr
  set s : Fin q → ℕ := fun b => (C.filter fun c => c 1 = b).card with hs
  set A := (univ : Finset (Fin q)).filter fun a => r a ≤ t₁ with hA
  set B := (univ : Finset (Fin q)).filter fun b => s b ≤ t₂ with hB
  -- every pair of rare symbols starts some codeword
  have inP : ∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ C, c 0 = a ∧ c 1 = b := by
    intro a ha b hb
    by_contra hno
    push Not at hno
    have := cover_line C hC a b fun c hc h => hno c hc h.1 h.2
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    simp only [hr, hs] at ha' hb'
    omega
  have rA : ∀ a ∈ A, B.card ≤ r a := by
    intro a ha
    have hsub : B ⊆ (C.filter fun c => c 0 = a).image fun c => c 1 := by
      intro b hb
      obtain ⟨c, hc, h0, h1⟩ := inP a ha b hb
      exact mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, h0⟩, h1⟩
    exact (card_le_card hsub).trans card_image_le
  have sB : ∀ b ∈ B, A.card ≤ s b := by
    intro b hb
    have hsub : A ⊆ (C.filter fun c => c 1 = b).image fun c => c 0 := by
      intro a ha
      obtain ⟨c, hc, h0, h1⟩ := inP a ha b hb
      exact mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, h1⟩, h0⟩
    exact (card_le_card hsub).trans card_image_le
  have sumr : C.card = ∑ a, r a := by
    rw [card_eq_sum_card_fiberwise (f := fun c : Fin 3 → Fin q => c 0) (s := C) (t := univ)
      (fun _ _ => mem_univ _)]
  have sums : C.card = ∑ b, s b := by
    rw [card_eq_sum_card_fiberwise (f := fun c : Fin 3 → Fin q => c 1) (s := C) (t := univ)
      (fun _ _ => mem_univ _)]
  have cardA : A.card + (univ.filter fun a => ¬ r a ≤ t₁).card = q := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have cardB : B.card + (univ.filter fun b => ¬ s b ≤ t₂).card = q := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  refine ⟨A.card, B.card, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro h1
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    exact (rA a ha).trans (mem_filter.mp ha).2
  · intro h1
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < B.card)
    exact (sB b hb).trans (mem_filter.mp hb).2
  · rw [sumr, ← sum_filter_add_sum_filter_not univ (fun a => r a ≤ t₁)]
    have h1 : A.card * B.card ≤ ∑ a ∈ A, r a := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum rA
    have h2 : (univ.filter fun a => ¬ r a ≤ t₁).card * (t₁ + 1) ≤
        ∑ a ∈ univ.filter fun a => ¬ r a ≤ t₁, r a := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun a ha => by have := (mem_filter.mp ha).2; omega
    have h3 : q - A.card = (univ.filter fun a => ¬ r a ≤ t₁).card := by omega
    rw [h3]
    exact add_le_add h1 h2
  · rw [sums, ← sum_filter_add_sum_filter_not univ (fun b => s b ≤ t₂)]
    have h1 : B.card * A.card ≤ ∑ b ∈ B, s b := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum sB
    have h2 : (univ.filter fun b => ¬ s b ≤ t₂).card * (t₂ + 1) ≤
        ∑ b ∈ univ.filter fun b => ¬ s b ≤ t₂, s b := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun b hb => by have := (mem_filter.mp hb).2; omega
    have h3 : q - B.card = (univ.filter fun b => ¬ s b ≤ t₂).card := by omega
    rw [h3, mul_comm (A.card)]
    exact add_le_add h1 h2

/-- `K₄(3, 1) ≥ 8` (Kalbfleisch and Stanton 1969). -/
public theorem lower_4_3_1 : LowerBound 4 3 1 8 := by
  intro C hC
  obtain ⟨α, β, hα, hβ, h1, h2, h3, h4⟩ := key 1 2 (by norm_num) C hC
  by_contra hlt
  interval_cases α <;> interval_cases β <;> omega

/-- `K₅(3, 1) ≥ 13` (Kalbfleisch and Stanton 1969). -/
public theorem lower_5_3_1 : LowerBound 5 3 1 13 := by
  intro C hC
  obtain ⟨α, β, hα, hβ, h1, h2, h3, h4⟩ := key 2 2 (by norm_num) C hC
  by_contra hlt
  interval_cases α <;> interval_cases β <;> omega

/-- `K₃(3, 1) ≥ 5` (control: the known value). -/
public theorem lower_3_3_1 : LowerBound 3 3 1 5 := by
  intro C hC
  obtain ⟨α, β, hα, hβ, h1, h2, h3, h4⟩ := key 1 1 (by norm_num) C hC
  by_contra hlt
  interval_cases α <;> interval_cases β <;> omega

end LeapsInBounds.Proofs.QaryCoveringLengthThree
