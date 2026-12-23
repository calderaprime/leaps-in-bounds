module

public import LeapsInBounds.Proofs.BookRamseyRow4.Steps19

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# `R(B_4, B_19) ≤ 45`

The colouring is 16-regular (`reg19`) and every red edge is tight (`red_tight19`). Then `h = 4`, `μ = 7`,
`Z = 2A + 4I`, `v = 52`, `T0 = 144`, `T1 = -144` and `-576 ≤ T2 ≤ 2304 - 12 (45 - 2j)`, where `j` is the number of
pairs with `D = 4`. Each such pair `a, b` gives `e_a - e_b` with `D (e_a - e_b) = -4 (e_a - e_b)`, so `Z^2 = 68` on
it, and `68` is not a square: the rounded sign sum with cancellation (`sign_sum_E`) has error `(44 - j) ε`, and
`end19` closes the cell.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C19

open Finset Matrix LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 45 → Fin 45 → ℤ}

/-- The row sums of squares and the row form `D_i A D_iᵀ`. -/
def Sq19 (A : Fin 45 → Fin 45 → ℤ) (i : Fin 45) : ℤ := ∑ j, deficit 3 (19 - 1) A i j ^ 2
def Qf19 (A : Fin 45 → Fin 45 → ℤ) (i : Fin 45) : ℤ :=
  ∑ j, ∑ l, deficit 3 (19 - 1) A i j * A j l * deficit 3 (19 - 1) A i l

/-- The rows with an entry 4. -/
def S4 (A : Fin 45 → Fin 45 → ℤ) : Finset (Fin 45) := univ.filter (fun i => ∃ b, deficit 3 (19 - 1) A i b = 4)

/-- The partner in a pair with `D = 4`. -/
noncomputable def p4 (A : Fin 45 → Fin 45 → ℤ) (i : Fin 45) : Fin 45 :=
  if hz : ∃ b, deficit 3 (19 - 1) A i b = 4 then hz.choose else i

section

variable (h : Avoiding 3 (19 - 1) A)
include h

theorem row_sum4 (i : Fin 45) : ∑ j, deficit 3 (19 - 1) A i j = 4 := by
  have := Sign.rowDeficit_regular h (reg19 h) i
  unfold rowDeficit at this
  rw [this]; norm_num [beta]

theorem Sq19_ge (i : Fin 45) : 4 ≤ Sq19 A i := by
  rw [← row_sum4 h i]
  apply sum_le_sum; intro j _
  have := Dnn19 h i j
  nlinarith

theorem Q19_nn (i : Fin 45) : 0 ≤ Qf19 A i :=
  sum_nonneg (fun j _ => sum_nonneg (fun l _ => mul_nonneg (mul_nonneg (Dnn19 h i j) (A_nonneg h j l))
    (Dnn19 h i l)))

theorem Q19_le (i : Fin 45) : Qf19 A i ≤ 16 - Sq19 A i := by
  have e : (16 : ℤ) - Sq19 A i = ∑ j, ∑ l, deficit 3 (19 - 1) A i j * (if j = l then 0 else 1) *
      deficit 3 (19 - 1) A i l := by
    have : (16 : ℤ) = (∑ j, deficit 3 (19 - 1) A i j) * (∑ l, deficit 3 (19 - 1) A i l) := by
      rw [row_sum4 h i]; norm_num
    rw [this, sum_mul_sum]
    unfold Sq19
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    have : ∀ l, deficit 3 (19 - 1) A i j * (if j = l then (0 : ℤ) else 1) * deficit 3 (19 - 1) A i l =
        deficit 3 (19 - 1) A i j * deficit 3 (19 - 1) A i l -
          if j = l then deficit 3 (19 - 1) A i j * deficit 3 (19 - 1) A i l else 0 := by
      intro l; split_ifs <;> ring
    rw [sum_congr rfl (fun l _ => this l), sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ j)]
    ring
  rw [e]
  apply sum_le_sum; intro j _; apply sum_le_sum; intro l _
  have d1 := Dnn19 h i j
  have d2 := Dnn19 h i l
  have : A j l ≤ if j = l then 0 else 1 := by
    split_ifs with e
    · subst e; rw [h.loopless]
    · rcases h.binary j l with e' | e' <;> rw [e'] ; norm_num
  have := mul_le_mul_of_nonneg_left this d1
  nlinarith

theorem Sq19_le10 (i : Fin 45) (h3 : ∀ j, deficit 3 (19 - 1) A i j ≤ 3) : Sq19 A i ≤ 10 := by
  have nn := Dnn19 h i
  have s4 := row_sum4 h i
  have hX : ∑ j, deficit 3 (19 - 1) A i j * (4 - deficit 3 (19 - 1) A i j) = 16 - Sq19 A i := by
    unfold Sq19
    have : ∀ j, deficit 3 (19 - 1) A i j * (4 - deficit 3 (19 - 1) A i j) =
        4 * deficit 3 (19 - 1) A i j - deficit 3 (19 - 1) A i j ^ 2 := fun j => by ring
    rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib, ← mul_sum, s4]; norm_num
  have tnn : ∀ j, 0 ≤ deficit 3 (19 - 1) A i j * (4 - deficit 3 (19 - 1) A i j) := fun j =>
    mul_nonneg (nn j) (by linarith [h3 j])
  have t3 : ∀ j, 1 ≤ deficit 3 (19 - 1) A i j → 3 ≤ deficit 3 (19 - 1) A i j * (4 - deficit 3 (19 - 1) A i j) := by
    intro j hj; have := h3 j; interval_cases (deficit 3 (19 - 1) A i j) <;> norm_num
  obtain ⟨j0, hj0⟩ : ∃ j, 1 ≤ deficit 3 (19 - 1) A i j := by
    by_contra hno; push Not at hno
    have : ∑ j, deficit 3 (19 - 1) A i j ≤ 0 := sum_nonpos (fun j _ => by linarith [hno j])
    linarith
  obtain ⟨j1, hne, hj1⟩ : ∃ j, j ≠ j0 ∧ 1 ≤ deficit 3 (19 - 1) A i j := by
    by_contra hno; push Not at hno
    have : ∑ j, deficit 3 (19 - 1) A i j = deficit 3 (19 - 1) A i j0 := by
      apply sum_eq_single j0
      · intro j _ hj; have := hno j hj; have := nn j; omega
      · intro hj; exact absurd (mem_univ j0) hj
    have := h3 j0; linarith
  have pair : deficit 3 (19 - 1) A i j0 * (4 - deficit 3 (19 - 1) A i j0) +
      deficit 3 (19 - 1) A i j1 * (4 - deficit 3 (19 - 1) A i j1) ≤
      ∑ j, deficit 3 (19 - 1) A i j * (4 - deficit 3 (19 - 1) A i j) := by
    rw [← sum_pair (f := fun j => deficit 3 (19 - 1) A i j * (4 - deficit 3 (19 - 1) A i j)) (Ne.symm hne)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => tnn j)
  have := t3 j0 hj0; have := t3 j1 hj1
  linarith

/-- The row bound `2 Q_i + 4 S_i ≤ 52 + 12 [an entry 4]`. -/
theorem row_bound19 (i : Fin 45) :
    2 * Qf19 A i + 4 * Sq19 A i ≤ 52 + 12 * (if ∃ b, deficit 3 (19 - 1) A i b = 4 then 1 else 0) := by
  have q := Q19_le h i
  have q0 := Q19_nn h i
  split_ifs with e
  · linarith
  · push Not at e
    have h3 : ∀ j, deficit 3 (19 - 1) A i j ≤ 3 := by
      intro j
      have le : deficit 3 (19 - 1) A i j ≤ ∑ l, deficit 3 (19 - 1) A i l :=
        single_le_sum (fun l (_ : l ∈ univ) => Dnn19 h i l) (mem_univ j)
      rw [row_sum4 h i] at le
      have := e j; omega
    have := Sq19_le10 h i h3
    linarith

/-- A row with an entry 4 is `4 e_b`. -/
theorem row4e {i b : Fin 45} (hb : deficit 3 (19 - 1) A i b = 4) (y : Fin 45) :
    deficit 3 (19 - 1) A i y = if y = b then 4 else 0 := by
  split_ifs with e
  · rw [e]; exact hb
  · have : deficit 3 (19 - 1) A i y + deficit 3 (19 - 1) A i b ≤ ∑ z, deficit 3 (19 - 1) A i z := by
      rw [← sum_pair (f := fun z => deficit 3 (19 - 1) A i z) e]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => Dnn19 h i z)
    rw [row_sum4 h i] at this
    have := Dnn19 h i y
    omega

theorem p4_spec {i : Fin 45} (hi : i ∈ S4 A) : deficit 3 (19 - 1) A i (p4 A i) = 4 := by
  have hz : ∃ b, deficit 3 (19 - 1) A i b = 4 := by simpa [S4] using hi
  unfold p4; rw [dite_eq_left hz]; exact hz.choose_spec

theorem p4_mem {i : Fin 45} (hi : i ∈ S4 A) : p4 A i ∈ S4 A := by
  simp only [S4, mem_filter, mem_univ, true_and]
  exact ⟨i, by rw [Dsym19 h]; exact p4_spec h hi⟩

theorem p4_p4 {i : Fin 45} (hi : i ∈ S4 A) : p4 A (p4 A i) = i := by
  have r := row4e h (p4_spec h (p4_mem h hi)) i
  rw [Dsym19 h, p4_spec h hi] at r
  split_ifs at r with c
  · exact c.symm
  · omega

theorem p4_ne {i : Fin 45} (hi : i ∈ S4 A) : p4 A i ≠ i := by
  intro c
  have := p4_spec h hi
  rw [c, deficit_diag h] at this; omega

end

section

variable (h : Avoiding 3 (19 - 1) A)
include h

/-- One representative of each pair. -/
noncomputable def T4 (A : Fin 45 → Fin 45 → ℤ) : Finset (Fin 45) := (S4 A).filter (fun i => i < p4 A i)

theorem card_S4 : (S4 A).card = 2 * (T4 A).card := by
  have split : S4 A = T4 A ∪ (S4 A).filter (fun i => p4 A i < i) := by
    ext i; simp only [T4, mem_union, mem_filter]
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (p4_ne h hi) with c | c
      · right; exact ⟨hi, c⟩
      · left; exact ⟨hi, c⟩
    · rintro (c | c); exact c.1; exact c.1
  have dj : Disjoint (T4 A) ((S4 A).filter (fun i => p4 A i < i)) := by
    rw [disjoint_left]; intro i h1 h2; simp only [T4, mem_filter] at h1 h2
    exact absurd (lt_trans h1.2 h2.2) (lt_irrefl _)
  have eq : ((S4 A).filter (fun i => p4 A i < i)).card = (T4 A).card := by
    apply card_nbij' (p4 A) (p4 A)
    · intro i hi; simp only [T4, coe_filter, Set.mem_ofPred_eq] at hi ⊢
      exact ⟨p4_mem h hi.1, by rw [p4_p4 h hi.1]; exact hi.2⟩
    · intro i hi; simp only [T4, coe_filter, Set.mem_ofPred_eq] at hi ⊢
      exact ⟨p4_mem h hi.1, by rw [p4_p4 h hi.1]; exact hi.2⟩
    · intro i hi; simp only [coe_filter, Set.mem_ofPred_eq] at hi; exact p4_p4 h hi.1
    · intro i hi; simp only [T4, coe_filter, Set.mem_ofPred_eq] at hi; exact p4_p4 h hi.1
  rw [split, card_union_of_disjoint dj, eq]; ring

/-- The cancelling vectors `e_a - e_b`. -/
noncomputable def wv (A : Fin 45 → Fin 45 → ℤ) (t : Fin (T4 A).card) : Fin 45 → ℝ :=
  Pi.single ((T4 A).equivFin.symm t).1 1 - Pi.single (p4 A ((T4 A).equivFin.symm t).1) 1

theorem wv_sum (t : Fin (T4 A).card) : ∑ i, wv A t i = 0 := by
  simp [wv, sum_sub_distrib]

theorem wv_D (t : Fin (T4 A).card) : Dm 19 A *ᵥ wv A t = (-(4 : ℝ)) • wv A t := by
  unfold wv
  set v := ((T4 A).equivFin.symm t).1
  have hv : v ∈ S4 A := (mem_filter.mp ((T4 A).equivFin.symm t).2).1
  rw [mulVec_sub, mulVec_single_one, mulVec_single_one]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Dm, Matrix.of_apply, Pi.single_apply]
  have r1 := row4e h (p4_spec h hv) i
  have r2 := row4e h (p4_spec h (p4_mem h hv)) i
  rw [p4_p4 h hv] at r2
  rw [Dsym19 h i v, Dsym19 h i (p4 A v), r1, r2]
  by_cases e1 : i = v
  · subst e1; rw [ite_eq_right (Ne.symm (p4_ne h hv)), ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (Ne.symm (p4_ne h hv))]; push_cast; ring
  · by_cases e2 : i = p4 A v
    · rw [ite_eq_left e2, ite_eq_right e1, ite_eq_right e1, ite_eq_left e2]; push_cast; ring
    · rw [ite_eq_right e2, ite_eq_right e1, ite_eq_right e1, ite_eq_right e2]; push_cast; ring

theorem wv_dot (s t : Fin (T4 A).card) : wv A s ⬝ᵥ wv A t = if s = t then 2 else 0 := by
  have single_dot : ∀ a b c d : Fin 45, ((Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ) : Fin 45 → ℝ) ⬝ᵥ
      (Pi.single c (1 : ℝ) - Pi.single d (1 : ℝ) : Fin 45 → ℝ)) =
      (if a = c then 1 else 0) - (if a = d then 1 else 0) - ((if b = c then 1 else 0) - (if b = d then 1 else 0)) := by
    intro a b c d
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, single_dotProduct, single_dotProduct, single_dotProduct,
      single_dotProduct]
    simp only [Pi.single_apply, one_mul]
  unfold wv
  rw [single_dot]
  have hu := mem_filter.mp ((T4 A).equivFin.symm s).2
  have hv := mem_filter.mp ((T4 A).equivFin.symm t).2
  by_cases st : s = t
  · subst st
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm (p4_ne h hu.1)), ite_eq_right (p4_ne h hu.1),
      ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right st]
    set u := ((T4 A).equivFin.symm s).1
    set v := ((T4 A).equivFin.symm t).1
    have uv : u ≠ v := by
      intro e; apply st
      exact (T4 A).equivFin.symm.injective (Subtype.ext e)
    have a1 : u ≠ p4 A v := by
      intro e
      have h2 := hv.2
      have h1 := hu.2
      rw [e, p4_p4 h hv.1] at h1
      have := congrArg Fin.val e
      simp only [Fin.lt_def] at h1 h2; omega
    have a2 : p4 A u ≠ v := by
      intro e
      have h1 := hu.2
      have h2 := hv.2
      rw [← e, p4_p4 h hu.1] at h2
      have := congrArg Fin.val e
      simp only [Fin.lt_def] at h1 h2; omega
    have a3 : p4 A u ≠ p4 A v := by
      intro e; apply uv
      rw [← p4_p4 h hu.1, ← p4_p4 h hv.1, e]
    rw [ite_eq_right uv, ite_eq_right a1, ite_eq_right a2, ite_eq_right a3]; norm_num

theorem trace0_19 : (Zm 4 A * Dm 19 A ^ 0).trace = 180 := by
  simp only [pow_zero, Matrix.mul_one, Matrix.trace, Matrix.diag, Zm, Matrix.of_apply, h.loopless, ite_true]
  norm_num

theorem trace1_19 : (Zm 4 A * Dm 19 A ^ 1).trace = 0 := by
  unfold Matrix.trace Matrix.diag
  apply sum_eq_zero; intro v _
  simp only [pow_one, Matrix.mul_apply, Zm, Dm, Matrix.of_apply]
  apply sum_eq_zero; intro x _
  by_cases e : v = x
  · subst e; rw [deficit_diag h]; simp
  · rw [ite_eq_right e]
    rcases h.binary v x with b | b
    · rw [b]; simp
    · rw [Dsym19 h x v, red_tight19 h b]; simp

theorem trace2_19 : 0 ≤ (Zm 4 A * Dm 19 A ^ 2).trace ∧
    (Zm 4 A * Dm 19 A ^ 2).trace ≤ 2340 + 12 * ((S4 A).card : ℝ) := by
  have hreg := reg19 h
  have e : (Zm 4 A * Dm 19 A ^ 2).trace = ∑ i, ((2 * Qf19 A i + 4 * Sq19 A i : ℤ) : ℝ) := by
    rw [pow_two, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    unfold Matrix.trace Matrix.diag
    apply sum_congr rfl; intro i _
    simp only [Matrix.mul_apply, Zm, Dm, Matrix.of_apply]
    have pt : ∀ j, (deficit 3 (19 - 1) A i j : ℝ) * ∑ l, (2 * (A j l : ℝ) + if j = l then ((4 : ℤ) : ℝ) else 0) *
        (deficit 3 (19 - 1) A l i : ℝ) =
        2 * ∑ l, (deficit 3 (19 - 1) A i j : ℝ) * (A j l : ℝ) * (deficit 3 (19 - 1) A i l : ℝ) +
          4 * (deficit 3 (19 - 1) A i j : ℝ) ^ 2 := by
      intro j
      have : ∀ l, (2 * (A j l : ℝ) + if j = l then ((4 : ℤ) : ℝ) else 0) * (deficit 3 (19 - 1) A l i : ℝ) =
          2 * ((A j l : ℝ) * (deficit 3 (19 - 1) A i l : ℝ)) +
            if j = l then 4 * (deficit 3 (19 - 1) A i j : ℝ) else 0 := by
        intro l
        rw [Dsym19 h l i]
        split_ifs with c
        · subst c; push_cast; ring
        · ring
      rw [sum_congr rfl (fun l _ => this l), sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ j), ← mul_sum,
        mul_add, mul_sum, mul_sum]
      congr 1
      · rw [mul_sum]; apply sum_congr rfl; intro l _; ring
      · ring
    rw [sum_congr rfl (fun j _ => pt j), sum_add_distrib, ← mul_sum, ← mul_sum]
    unfold Qf19 Sq19
    push_cast
    ring
  rw [e]
  constructor
  · apply sum_nonneg; intro i _
    have := Q19_nn h i; have := Sq19_ge h i
    exact_mod_cast (by linarith : (0 : ℤ) ≤ 2 * Qf19 A i + 4 * Sq19 A i)
  · have := sum_le_sum (fun i (_ : i ∈ univ) => (show ((2 * Qf19 A i + 4 * Sq19 A i : ℤ) : ℝ) ≤
      ((52 + 12 * (if ∃ b, deficit 3 (19 - 1) A i b = 4 then 1 else 0) : ℤ) : ℝ) by
        exact_mod_cast row_bound19 h i))
    have e1 : ∑ i, ((52 + 12 * (if ∃ b, deficit 3 (19 - 1) A i b = 4 then 1 else 0) : ℤ) : ℝ) =
        2340 + 12 * ((S4 A).card : ℝ) := by
      push_cast
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← sum_filter, sum_const]
      simp only [nsmul_eq_mul, mul_one, S4]
      norm_num
    linarith

end

/-- The cell `(4,19)@45` has no colouring. -/
theorem no_avoiding19 (h : Avoiding 3 (19 - 1) A) : False := by
  have hreg := reg19 h
  have zs := Z_sq (N := 45) (n := 19) (k := 16) h hreg
  have ev : (((2 * (16 : ℤ) - (((45 : ℕ) : ℤ) - 1 - 19) - 3) ^ 2 +
      4 * (16 - (2 * 16 - (((45 : ℕ) : ℤ) - 1 - 19))) : ℤ) : ℝ) = 52 := by push_cast; norm_num
  have em : ((4 * (2 * (16 : ℤ) - (((45 : ℕ) : ℤ) - 1 - 19)) : ℤ) : ℝ) = 28 := by push_cast; norm_num
  have ea : (2 * (16 : ℤ) - (((45 : ℕ) : ℤ) - 1 - 19) - 3 : ℤ) = 4 := by norm_num
  rw [ev, em, ea] at zs
  have hZs : (Zm 4 A).IsSymm := by
    ext i j; simp only [Zm, Matrix.transpose_apply, Matrix.of_apply]; rw [h.symm j i]
    by_cases e : i = j
    · subst e; rfl
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  have hDs : (Dm 19 A).IsSymm := by
    ext i j; simp only [Dm, Matrix.transpose_apply, Matrix.of_apply]; rw [Dsym19 h j i]
  have hD0 : ∀ i j, 0 ≤ Dm 19 A i j := by
    intro i j; simp only [Dm, Matrix.of_apply]; exact_mod_cast Dnn19 h i j
  have hZ1 : Zm 4 A *ᵥ one' = (36 : ℝ) • one' := by
    ext i
    simp only [Zm, mulVec, dotProduct, one', Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      sum_ite_eq, mem_univ, ite_true, ← mul_sum]
    have : ∑ j, (A i j : ℝ) = 16 := by
      have := hreg i; unfold deg at this; exact_mod_cast this
    rw [this]; norm_num
  have hD1 : Dm 19 A *ᵥ one' = (4 : ℝ) • one' := by
    ext i
    simp only [Dm, mulVec, dotProduct, one', Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    have := row_sum4 h i
    exact_mod_cast this
  have hZZ : ∀ x, Zm 4 A *ᵥ (Zm 4 A *ᵥ x) = (52 : ℝ) • x + ((28 : ℝ) * ∑ i, x i) • one' - (4 : ℝ) • (Dm 19 A *ᵥ x) := by
    intro x
    rw [mulVec_mulVec, zs, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct, one', mul_sum]
  set Mq : Matrix (Fin 45) (Fin 45) ℚ := Matrix.of fun i j => (2 * (A i j : ℚ) + if i = j then 4 else 0) - 36 / 45
  have hMq : Mz (Zm 4 A) 36 = Mq.map (algebraMap ℚ ℝ) := by
    ext i j
    simp only [Mz, Zm, Mq, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply, smul_eq_mul,
      eq_ratCast]
    split_ifs <;> push_cast <;> ring
  obtain ⟨p, hp⟩ := sign_sum_E (N := 45) (Z := Zm 4 A) (D := Dm 19 A) (z0 := 36) (h := 4) (v := 52) (m := 28)
    (by norm_num) hZs hDs hD0 hZ1 hD1 hZZ (by norm_num) (131 / 250) (397 / 1000) (3 / 1000) hP19 Mq hMq 68
    (by
      rw [Rat.isSquare_iff]
      rintro ⟨⟨r, hr⟩, _⟩
      have hr' : (68 : ℤ) = r * r := by simpa using hr
      have : r ≤ 9 := by nlinarith
      have : -9 ≤ r := by nlinarith
      interval_cases r <;> omega) (by norm_num) (wv A) (wv_sum h) (wv_D h) (wv_dot h)
  rw [trace0_19 h, trace1_19 h] at hp
  obtain ⟨t2lo, t2hi⟩ := trace2_19 h
  have cs := card_S4 h
  have jj : (T4 A).card ≤ 22 := by
    have := card_le_univ (S4 A); simp only [Fintype.card_fin] at this; omega
  apply end19 p (T4 A).card ((Zm 4 A * Dm 19 A ^ 2).trace - 36 * 4 ^ 2) (by linarith)
    (by
      have : ((S4 A).card : ℝ) = 2 * ((T4 A).card : ℝ) := by exact_mod_cast cs
      rw [this] at t2hi; linarith) jj
  convert hp using 2; push_cast; ring

end LeapsInBounds.Proofs.BookRamseyRow4.C19

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted in
theorem book_ramsey_4_19_upper : LeapsInBounds.BookRamsey.UpperBound 4 19 45 :=
  upperBound_of_no_avoiding (r := 3) (b := 18) (by norm_num) (by norm_num)
    (fun _ h => C19.no_avoiding19 (by simpa using h))

end LeapsInBounds.Proofs.BookRamseyRow4
