module

public import LeapsInBounds.Proofs.BookRamseyRow4.Tables
public import LeapsInBounds.Proofs.BookRamseyRow4.RegularSign
public import LeapsInBounds.Proofs.BookRamseyRow4.Poly13
public import LeapsInBounds.Proofs.BookRamseyRow4.RedDeficit
public import LeapsInBounds.Proofs.BookRamseyRow4.End13

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# `R(B_4, B_13) ≤ 34`: regularity, red deficits and the traces

Let `A` be a colouring of `K_34` with no red `B_4` and no blue `B_13`. By the screen the maximum degree is 13
(`retained13`), and the colouring is 13-regular (step 1). Then `h = 3`, `μ = 6`, `Z = 2A + 3I`, `v = 37`, and the
rounded sign sum (`regular_sign_sum`, `hP13`) gives `|S √37 - L| ≤ 33 ε √37` with `S = 2p - 33` odd. The traces are
`T0 = 73`, `T1 = 117 - 4P` (`P` the number of rows with red deficit 1) and `45 ≤ T2 ≤ 45 + 36j + 14P` (`j` the number
of zero-page edges); with the constraints on `(j, P)` (`nine`) this is impossible (`end13`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C13

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 34 → Fin 34 → ℤ}

/-- The endpoints of zero-page edges. -/
def J2 (A : Fin 34 → Fin 34 → ℤ) : ℕ := (univ.filter (fun v => ∃ x, A v x = 1 ∧ common A v x = 0)).card

/-- The rows with red deficit 1. -/
def Pc (A : Fin 34 → Fin 34 → ℤ) : ℕ := (univ.filter (fun v => redDef 13 A v = 1)).card

section

variable (h : Avoiding 3 (13 - 1) A)
include h

/-- Step 1: the colouring is 13-regular. -/
theorem reg13 : ∀ v, deg A v = 13 := by
  obtain ⟨u, hu, hu13⟩ := retained13 h
  have hmax : ∀ v, deg A v ≤ 13 := fun v => hu13 ▸ hu v
  -- losses
  set a : Fin 34 → ℤ := fun v => 13 - deg A v with ha
  have a0 : ∀ v, 0 ≤ a v := fun v => by simp only [ha]; linarith [hmax v]
  set A1 := ∑ v, a v
  set L : Fin 34 → ℤ := fun v => ∑ x, A v x * a x
  -- the loss rows
  have F : ∀ v, rowDeficit 3 (13 - 1) A v = 3 - 4 * a v - a v ^ 2 - A1 + 2 * L v := by
    intro v
    have e := deficit_row_sum 3 (13 - 1) A v
    have hs : ∑ j, deg A j = 442 - A1 := by
      simp only [A1, ha, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hl : ∑ j, A v j * deg A j = 13 * deg A v - L v := by
      simp only [L, ha, mul_sub, sum_sub_distrib, ← sum_mul]; unfold deg; ring
    rw [hs, hl] at e
    rw [e]; simp only [ha]; push_cast; ring
  have s0 : ∀ v, 0 ≤ rowDeficit 3 (13 - 1) A v := fun v => row_deficit_nonnegative h v
  -- the total budget: 102 - 12 A1 - 3 A2 ≥ 0
  have tot : 0 ≤ ∑ v, (3 - 12 * a v - 3 * a v ^ 2) := by
    have g := global_deficit_sum (A := A) 3 (13 - 1) h.symm
    have : ∀ v, beta 34 3 (13 - 1) (deg A v) = 3 - 12 * a v - 3 * a v ^ 2 := by
      intro v; simp only [ha]; unfold beta; push_cast; ring
    rw [sum_congr rfl (fun v _ => this v)] at g
    rw [← g]; exact sum_nonneg (fun v _ => s0 v)
  have A1le : A1 ≤ 6 := by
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
    have : A1 = 442 - ∑ v, deg A v := by
      simp only [A1, ha, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [this]
    obtain ⟨c, hc⟩ := ev
    exact ⟨221 - c, by rw [hc]; ring⟩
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
  -- every loss is 0 or 1
  have a1 : ∀ v, a v ≤ 1 := by
    intro v
    have := F v; have := s0 v; have := Lle v; have := a0 v
    nlinarith
  have L0 : ∀ v, 0 ≤ L v := fun v => sum_nonneg (fun x _ => mul_nonneg (A_nonneg h v x) (a0 x))
  -- a vertex of degree 13 has at most one low neighbour
  have one_low : ∀ o, deg A o = 13 → L o ≤ 1 := by
    intro o ho
    have rr := rooted_row 13 h o 5
    rw [ho] at rr
    have key : ∀ x, A o x * W 13 ((34 : ℕ) : ℤ) 13 5 (common A o x) (deg A x) =
        A o x * (15 - 13 * ((3 - common A o x) * (5 - common A o x) + 2 * (7 - common A o x) * a x)) := by
      intro x; simp only [ha]; unfold W; push_cast; ring
    rw [sum_congr rfl (fun x _ => key x)] at rr
    have cost : ∀ x, A o x * (8 * a x) ≤ A o x * ((3 - common A o x) * (5 - common A o x) +
        2 * (7 - common A o x) * a x) := by
      intro x
      rcases h.binary o x with e | e
      · rw [e]; ring_nf; exact le_refl _
      · rw [e]
        have q3 := h.red_cap o x e
        have q0 : 0 ≤ common A o x := by
          unfold common; exact sum_nonneg (fun k _ => mul_nonneg (A_nonneg h o k) (A_nonneg h k x))
        have := a0 x
        nlinarith
    have sc := sum_le_sum (fun x (_ : x ∈ univ) => cost x)
    have e1 : ∑ x, A o x * (15 - 13 * ((3 - common A o x) * (5 - common A o x) + 2 * (7 - common A o x) * a x)) =
        15 * 13 - 13 * ∑ x, A o x * ((3 - common A o x) * (5 - common A o x) + 2 * (7 - common A o x) * a x) := by
      have : ∑ x, A o x = 13 := ho
      rw [← this, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro x _; ring
    have e2 : ∑ x, A o x * (8 * a x) = 8 * L o := by
      simp only [L, mul_sum]; apply sum_congr rfl; intro x _; ring
    rw [e1] at rr
    rw [e2] at sc
    omega
  -- the cases A1 = 0, 2, 4, 6
  have low_of : ∀ v, a v = 0 ∨ a v = 1 := fun v => by have := a1 v; have := a0 v; omega
  have deg_of : ∀ v, a v = 0 → deg A v = 13 := fun v hv => by simp only [ha] at hv; linarith
  obtain ⟨c, hc⟩ := A1ev
  have cases : A1 = 0 ∨ A1 = 2 ∨ A1 = 4 ∨ A1 = 6 := by omega
  rcases cases with c0 | c2 | c4 | c6
  · intro v
    have : a v = 0 := by
      have := single_le_sum (fun x (_ : x ∈ univ) => a0 x) (mem_univ v)
      have := a0 v; simp only [A1] at c0; omega
    exact deg_of v this
  · exfalso
    -- a low vertex needs two low neighbours
    obtain ⟨v, hv⟩ : ∃ v, a v = 1 := by
      by_contra hno; push Not at hno
      have : A1 = 0 := sum_eq_zero (fun x _ => by rcases low_of x with e | e; exact e; exact absurd e (hno x))
      omega
    have := F v; have := s0 v; have := Lle v
    have : a v ^ 2 = 1 := by rw [hv]; norm_num
    omega
  · exfalso
    -- every low vertex has three low neighbours; count the low–high edges
    have l3 : ∀ v, a v = 1 → L v = 3 := by
      intro v hv; have := F v; have := s0 v; have := Lle v; rw [hv] at *; omega
    have lhs : ∑ v, a v * ∑ x, A v x * (1 - a x) = 36 := by
      have : ∀ v, a v * ∑ x, A v x * (1 - a x) = a v * 9 := by
        intro v
        rcases low_of v with e | e
        · rw [e]; ring
        · have hd : deg A v = 12 := by simp only [ha] at e; linarith
          have : ∑ x, A v x * (1 - a x) = deg A v - L v := by
            simp only [L, mul_sub, mul_one, sum_sub_distrib]; rfl
          rw [this, hd, l3 v e, e]; ring
      rw [sum_congr rfl (fun v _ => this v), ← sum_mul]; simp only [A1] at c4; rw [c4]; norm_num
    have rhs : ∑ v, a v * ∑ x, A v x * (1 - a x) = ∑ x, (1 - a x) * L x := by
      simp only [L, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro v _
      rw [h.symm v x]; ring
    have bound : ∑ x, (1 - a x) * L x ≤ ∑ x, (1 - a x) := by
      apply sum_le_sum; intro x _
      rcases low_of x with e | e
      · rw [e]; have := one_low x (deg_of x e); linarith
      · rw [e]; ring_nf; exact le_refl _
    have : ∑ x, (1 - a x) = 34 - A1 := by
      simp only [A1, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  · exfalso
    -- a high vertex needs two low neighbours
    obtain ⟨v, hv⟩ : ∃ v, a v = 0 := by
      by_contra hno; push Not at hno
      have : ∀ x, a x = 1 := fun x => by rcases low_of x with e | e; exact absurd e (hno x); exact e
      have : A1 = 34 := by simp only [A1, this, sum_const, card_univ, Fintype.card_fin]; norm_num
      omega
    have := F v; have := s0 v; have := one_low v (deg_of v hv)
    rw [hv] at *
    omega

theorem r13 (v : Fin 34) : redDef 13 A v = 1 ∨ redDef 13 A v = 3 := by
  have hreg := reg13 h
  have e := red_def_eq h hreg v
  have le := red_def_le h hreg v
  have ev := triAt_even h v
  have nn : 0 ≤ redDef 13 A v :=
    sum_nonneg (fun x _ => mul_nonneg (A_nonneg h v x) (deficit_nonnegative h v x))
  have b : beta 34 3 (13 - 1) 13 = 3 := by norm_num [beta]
  rw [b] at le
  obtain ⟨c, hc⟩ := ev
  omega

/-- Step 2: no red edge has exactly one page. -/
theorem no_one_page {x y : Fin 34} (hxy : A x y = 1) : common A x y ≠ 1 := by
  intro h1
  have hreg := reg13 h
  obtain ⟨w, hw⟩ := some_page h (by omega : 1 ≤ common A x y)
  have op := one_page h hreg (by norm_num) (by norm_num) hxy h1 hw
  have hw' := (mem_pages h).mp hw
  have t := tri_sum h x y w
  rw [hreg, hreg, hreg, h1, op.2, op.1] at t
  norm_num at t

theorem sumR : ∑ v, redDef 13 A v = 102 - 2 * (Pc A : ℤ) := by
  have : ∀ v, redDef 13 A v = 3 - 2 * (if redDef 13 A v = 1 then 1 else 0) := by
    intro v; rcases r13 h v with e | e <;> simp [e]
  rw [sum_congr rfl (fun v _ => this v), sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const]
  simp [Pc]

/-- The zero-page indicator of an ordered pair. -/
def zp (A : Fin 34 → Fin 34 → ℤ) (v x : Fin 34) : ℤ := if A v x = 1 ∧ common A v x = 0 then 1 else 0

theorem zp_le (v : Fin 34) : 3 * ∑ x, zp A v x ≤ redDef 13 A v := by
  have hreg := reg13 h
  unfold redDef
  rw [mul_sum]
  apply sum_le_sum; intro x _
  unfold zp
  split_ifs with c
  · have := red_common h v x c.1
    rw [c.2] at this
    rw [c.1]
    omega
  · have := mul_nonneg (A_nonneg h v x) (deficit_nonnegative h (r := 3) (b := 13 - 1) v x)
    simpa using this

theorem zp_row (v : Fin 34) : ∑ x, zp A v x = if ∃ x, A v x = 1 ∧ common A v x = 0 then 1 else 0 := by
  have le := zp_le h v
  have r := r13 h v
  have nn : ∀ x, 0 ≤ zp A v x := fun x => by unfold zp; split_ifs <;> norm_num
  split_ifs with ex
  · obtain ⟨x, hx⟩ := ex
    have : zp A v x = 1 := by unfold zp; rw [ite_eq_left hx]
    have := single_le_sum (fun y (_ : y ∈ univ) => nn y) (mem_univ x)
    omega
  · push Not at ex
    apply sum_eq_zero; intro x _
    unfold zp
    rw [ite_eq_right]
    intro c; exact ex x c.1 c.2

theorem J2_even : Even (J2 A) := by
  have e : (J2 A : ℤ) = ∑ v, ∑ x, zp A v x := by
    simp only [zp_row h]
    rw [← sum_filter, sum_const]; simp [J2]
  have sym : ∀ v x, zp A v x = zp A x v := by
    intro v x; unfold zp; rw [h.symm v x, common_comm h v x]
  have dg : ∀ v, zp A v v = 0 := by intro v; unfold zp; rw [h.loopless]; simp
  have ev : Even (∑ v, ∑ x, zp A v x) := by
    have e2 : ∑ v, ∑ x, zp A v x = 2 * ∑ v, ∑ x, if v < x then zp A v x else 0 := by
      have sw : ∑ v, ∑ x, (if x < v then zp A v x else 0) = ∑ v, ∑ x, (if v < x then zp A v x else 0) := by
        rw [sum_comm]
        apply sum_congr rfl; intro v _; apply sum_congr rfl; intro x _
        rw [sym]
      have split : ∀ v x, zp A v x = (if v < x then zp A v x else 0) + (if x < v then zp A v x else 0) := by
        intro v x
        rcases lt_trichotomy v x with c | c | c
        · rw [ite_eq_left c, ite_eq_right (not_lt.mpr c.le)]; ring
        · subst c; rw [dg]; simp
        · rw [ite_eq_right (not_lt.mpr c.le), ite_eq_left c]; ring
      rw [sum_congr rfl (fun v _ => sum_congr rfl (fun x _ => split v x))]
      simp only [sum_add_distrib, sw]
      ring
    rw [e2]; exact even_two_mul _
  rw [← e] at ev
  exact_mod_cast ev

theorem PJ_le : Pc A + J2 A ≤ 34 := by
  have disj : Disjoint (univ.filter (fun v => redDef 13 A v = 1))
      (univ.filter (fun v => ∃ x, A v x = 1 ∧ common A v x = 0)) := by
    rw [disjoint_filter]
    intro v _ h1 ⟨x, hx⟩
    have le := zp_le h v
    have : zp A v x = 1 := by unfold zp; rw [ite_eq_left hx]
    have nn : ∀ y, 0 ≤ zp A v y := fun y => by unfold zp; split_ifs <;> norm_num
    have := single_le_sum (fun y (_ : y ∈ univ) => nn y) (mem_univ x)
    omega
  have := card_union_of_disjoint disj
  have := card_le_univ (univ.filter (fun v => redDef 13 A v = 1) ∪
    univ.filter (fun v => ∃ x, A v x = 1 ∧ common A v x = 0))
  simp only [Fintype.card_fin] at this
  unfold Pc J2
  omega

theorem P_dvd : 3 ∣ Pc A := by
  have hreg := reg13 h
  have six := six_dvd_tri h
  have : ∑ v, triAt A v = ∑ v, (39 - redDef 13 A v) := by
    apply sum_congr rfl; intro v _; rw [red_def_eq h hreg v]; ring
  rw [this, sum_sub_distrib, sumR h] at six
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at six
  have : (3 : ℤ) ∣ (Pc A : ℤ) := by omega
  exact_mod_cast this

theorem trace0 : (Zm 3 A * Dm 13 A ^ 0).trace = 102 := by
  simp only [pow_zero, Matrix.mul_one, Matrix.trace, Matrix.diag, Zm, Matrix.of_apply, h.loopless, ite_true]
  norm_num

theorem trace1 : (Zm 3 A * Dm 13 A ^ 1).trace = 204 - 4 * (Pc A : ℝ) := by
  have hreg := reg13 h
  have e : (Zm 3 A * Dm 13 A ^ 1).trace = 2 * ∑ v, (redDef 13 A v : ℝ) := by
    unfold Matrix.trace Matrix.diag
    rw [mul_sum]
    apply sum_congr rfl; intro v _
    simp only [pow_one, Matrix.mul_apply, Zm, Dm, Matrix.of_apply]
    have pt : ∀ x, (2 * (A v x : ℝ) + if v = x then ((3 : ℤ) : ℝ) else 0) * (deficit 3 (13 - 1) A x v : ℝ) =
        2 * ((A v x : ℝ) * (deficit 3 (13 - 1) A v x : ℝ)) := by
      intro x
      by_cases e : v = x
      · subst e; rw [deficit_diag h]; simp [h.loopless]
      · rw [ite_eq_right e, deficit_symm h hreg x v]; ring
    rw [sum_congr rfl (fun x _ => pt x), ← mul_sum]
    unfold redDef; push_cast; rfl
  rw [e]
  have := sumR h
  have c : (∑ v, (redDef 13 A v : ℝ)) = 102 - 2 * (Pc A : ℝ) := by exact_mod_cast this
  rw [c]; ring

/-- The row sums of squares and the row form `D_i A D_iᵀ`. -/
def Sq (A : Fin 34 → Fin 34 → ℤ) (i : Fin 34) : ℤ := ∑ j, deficit 3 (13 - 1) A i j ^ 2
def Qf (A : Fin 34 → Fin 34 → ℤ) (i : Fin 34) : ℤ := ∑ j, ∑ l, deficit 3 (13 - 1) A i j * A j l * deficit 3 (13 - 1) A i l

theorem row_sum3 (i : Fin 34) : ∑ j, deficit 3 (13 - 1) A i j = 3 := by
  have := Sign.rowDeficit_regular h (reg13 h) i
  unfold rowDeficit at this
  rw [this]; norm_num [beta]

theorem Sq_ge (i : Fin 34) : 3 ≤ Sq A i := by
  rw [← row_sum3 h i]
  apply sum_le_sum; intro j _
  have := deficit_nonnegative h (r := 3) (b := 13 - 1) i j
  nlinarith

theorem Qf_nonneg (i : Fin 34) : 0 ≤ Qf A i :=
  sum_nonneg (fun j _ => sum_nonneg (fun l _ => mul_nonneg (mul_nonneg (deficit_nonnegative h i j)
    (A_nonneg h j l)) (deficit_nonnegative h i l)))

theorem Qf_le (i : Fin 34) : Qf A i ≤ 9 - Sq A i := by
  have e : (9 : ℤ) - Sq A i = ∑ j, ∑ l, deficit 3 (13 - 1) A i j * (if j = l then 0 else 1) * deficit 3 (13 - 1) A i l := by
    have : (9 : ℤ) = (∑ j, deficit 3 (13 - 1) A i j) * (∑ l, deficit 3 (13 - 1) A i l) := by rw [row_sum3 h i]; norm_num
    rw [this, sum_mul_sum]
    unfold Sq
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    have : ∀ l, deficit 3 (13 - 1) A i j * (if j = l then (0 : ℤ) else 1) * deficit 3 (13 - 1) A i l =
        deficit 3 (13 - 1) A i j * deficit 3 (13 - 1) A i l - if j = l then deficit 3 (13 - 1) A i j * deficit 3 (13 - 1) A i l else 0 := by
      intro l; split_ifs <;> ring
    rw [sum_congr rfl (fun l _ => this l), sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ j)]
    ring
  rw [e]
  apply sum_le_sum; intro j _; apply sum_le_sum; intro l _
  have d1 := deficit_nonnegative h (r := 3) (b := 13 - 1) i j
  have d2 := deficit_nonnegative h (r := 3) (b := 13 - 1) i l
  have : A j l ≤ if j = l then 0 else 1 := by
    split_ifs with e
    · subst e; rw [h.loopless]
    · rcases h.binary j l with e' | e' <;> rw [e'] ; norm_num
  have := mul_le_mul_of_nonneg_left this d1
  nlinarith

theorem Sq_le9 (i : Fin 34) : Sq A i ≤ 9 := by
  have := Qf_le h i; have := Qf_nonneg h i; linarith

theorem Sq_le5 (i : Fin 34) (h2 : ∀ j, deficit 3 (13 - 1) A i j ≤ 2) : Sq A i ≤ 5 := by
  have nn := fun j => deficit_nonnegative h (r := 3) (b := 13 - 1) i j
  have s3 := row_sum3 h i
  -- X = ∑ D_j (3 - D_j) = 9 - Sq
  have hX : ∑ j, deficit 3 (13 - 1) A i j * (3 - deficit 3 (13 - 1) A i j) = 9 - Sq A i := by
    unfold Sq
    have : ∀ j, deficit 3 (13 - 1) A i j * (3 - deficit 3 (13 - 1) A i j) = 3 * deficit 3 (13 - 1) A i j - deficit 3 (13 - 1) A i j ^ 2 := fun j => by ring
    rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib, ← mul_sum, s3]; norm_num
  have tnn : ∀ j, 0 ≤ deficit 3 (13 - 1) A i j * (3 - deficit 3 (13 - 1) A i j) := fun j => mul_nonneg (nn j) (by linarith [h2 j])
  have t2 : ∀ j, 1 ≤ deficit 3 (13 - 1) A i j → 2 ≤ deficit 3 (13 - 1) A i j * (3 - deficit 3 (13 - 1) A i j) := by
    intro j hj; have := h2 j; interval_cases (deficit 3 (13 - 1) A i j) <;> norm_num
  obtain ⟨j0, hj0⟩ : ∃ j, 1 ≤ deficit 3 (13 - 1) A i j := by
    by_contra hno; push Not at hno
    have : ∑ j, deficit 3 (13 - 1) A i j ≤ 0 := sum_nonpos (fun j _ => by linarith [hno j])
    linarith
  obtain ⟨j1, hne, hj1⟩ : ∃ j, j ≠ j0 ∧ 1 ≤ deficit 3 (13 - 1) A i j := by
    by_contra hno; push Not at hno
    have : ∑ j, deficit 3 (13 - 1) A i j = deficit 3 (13 - 1) A i j0 := by
      apply sum_eq_single j0
      · intro j _ hj; have := hno j hj; have := nn j; omega
      · intro hj; exact absurd (mem_univ j0) hj
    have := h2 j0; linarith
  have := add_le_add (t2 j0 hj0) (t2 j1 hj1)
  have pair : deficit 3 (13 - 1) A i j0 * (3 - deficit 3 (13 - 1) A i j0) + deficit 3 (13 - 1) A i j1 * (3 - deficit 3 (13 - 1) A i j1) ≤ ∑ j, deficit 3 (13 - 1) A i j * (3 - deficit 3 (13 - 1) A i j) := by
    rw [← sum_pair (f := fun j => deficit 3 (13 - 1) A i j * (3 - deficit 3 (13 - 1) A i j)) (Ne.symm hne)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => tnn j)
  linarith

/-- Marked neighbours (red, deficit 1) of a vertex are blue to each other. -/
theorem marked_blue {i x y : Fin 34} (hx : A i x = 1) (dx : deficit 3 (13 - 1) A i x = 1) (hy : A i y = 1) (dy : deficit 3 (13 - 1) A i y = 1)
    (_hne : x ≠ y) : A x y = 0 := by
  have hreg := reg13 h
  rcases h.binary x y with e | e
  · exact e
  · exfalso
    have cx : common A i x = 2 := by have := red_common h i x hx; omega
    have yp : y ∈ pages A i x := (mem_pages h).mpr ⟨hy, e⟩
    obtain ⟨z, hz, hzy⟩ := other_page h yp (by omega)
    have := page_slack h hreg (by norm_num) (by norm_num) hx yp hz (Ne.symm hzy)
    have := deficit_nonnegative h (r := 3) (b := 13 - 1) i z
    have := deficit_nonnegative h (r := 3) (b := 13 - 1) x y
    have := deficit_nonnegative h (r := 3) (b := 13 - 1) x z
    have := deficit_nonnegative h (r := 3) (b := 13 - 1) y z
    omega

/-- Red deficits are 0, 1 or 3. -/
theorem red_D {i x : Fin 34} (hx : A i x = 1) : deficit 3 (13 - 1) A i x = 0 ∨ deficit 3 (13 - 1) A i x = 1 ∨ deficit 3 (13 - 1) A i x = 3 := by
  have := red_common h i x hx
  have n1 := no_one_page h hx
  have nn : 0 ≤ common A i x := by
    unfold common; exact sum_nonneg (fun k _ => mul_nonneg (A_nonneg h i k) (A_nonneg h k x))
  have := h.red_cap i x hx
  omega

/-- The blue part of row `i`. -/
theorem blue_sum (i : Fin 34) : ∑ x, (1 - A i x) * deficit 3 (13 - 1) A i x = 3 - redDef 13 A i := by
  have e : ∑ x, (1 - A i x) * deficit 3 (13 - 1) A i x =
      ∑ x, deficit 3 (13 - 1) A i x - ∑ x, A i x * deficit 3 (13 - 1) A i x := by
    rw [← sum_sub_distrib]; exact sum_congr rfl (fun x _ => by ring)
  rw [e, row_sum3 h i]; rfl

theorem entry_le_part {i x : Fin 34} : deficit 3 (13 - 1) A i x ≤ A i x * deficit 3 (13 - 1) A i x + (1 - A i x) * deficit 3 (13 - 1) A i x := by
  ring_nf; exact le_refl _

/-- The row bound: `2 Q_i + 3 S_i ≤ 9 + 18 [zero-page endpoint] + 14 [r_i = 1]`. -/
theorem row_bound (i : Fin 34) :
    2 * Qf A i + 3 * Sq A i ≤ 9 + 18 * (if ∃ x, A i x = 1 ∧ common A i x = 0 then 1 else 0) +
      14 * (if redDef 13 A i = 1 then 1 else 0) := by
  have nn := fun j => deficit_nonnegative h (r := 3) (b := 13 - 1) i j
  have q1 := Qf_le h i
  have sq9 := Sq_le9 h i
  have rd := r13 h i
  have bs := blue_sum h i
  have rterm : ∀ x, 0 ≤ A i x * deficit 3 (13 - 1) A i x := fun x => mul_nonneg (A_nonneg h i x) (nn x)
  have bterm : ∀ x, 0 ≤ (1 - A i x) * deficit 3 (13 - 1) A i x := fun x =>
    mul_nonneg (by rcases h.binary i x with e | e <;> rw [e] <;> norm_num) (nn x)
  have red_le : ∀ x, A i x * deficit 3 (13 - 1) A i x ≤ redDef 13 A i := fun x =>
    single_le_sum (fun y (_ : y ∈ univ) => rterm y) (mem_univ x)
  have blue_le : ∀ x, (1 - A i x) * deficit 3 (13 - 1) A i x ≤ 3 - redDef 13 A i := fun x => by
    rw [← bs]; exact single_le_sum (fun y (_ : y ∈ univ) => bterm y) (mem_univ x)
  split_ifs with hz hr hr
  · -- zero-page endpoint: r = 1 is impossible
    exfalso
    obtain ⟨x, hx, hc⟩ := hz
    have d3 : deficit 3 (13 - 1) A i x = 3 := by have := red_common h i x hx; omega
    have := red_le x
    rw [hx, d3] at this
    omega
  · linarith
  · -- r = 1: every entry is at most 2
    have h2 : ∀ j, deficit 3 (13 - 1) A i j ≤ 2 := by
      intro j
      have a := red_le j; have b := blue_le j
      rcases h.binary i j with e | e <;> rw [e] at a b <;> simp only [zero_mul, one_mul, sub_zero, sub_self] at a b <;> omega
    have := Sq_le5 h i h2
    linarith
  · -- r = 3, no zero-page edge: three marked neighbours, pairwise blue
    have r3 : redDef 13 A i = 3 := by omega
    have h1 : ∀ j, deficit 3 (13 - 1) A i j ≤ 1 := by
      intro j
      have b := blue_le j
      rw [r3] at b
      rcases h.binary i j with e | e
      · rw [e] at b; simp only [one_mul, sub_zero, sub_self] at b; omega
      · rcases red_D h e with d | d | d
        · omega
        · omega
        · exfalso; apply hz; refine ⟨j, e, ?_⟩
          have := red_common h i j e; omega
    have sq : Sq A i = 3 := by
      have := Sq_ge h i
      have : Sq A i ≤ ∑ j, deficit 3 (13 - 1) A i j := by
        unfold Sq; apply sum_le_sum; intro j _; have := h1 j; have := nn j; nlinarith
      rw [row_sum3 h i] at this; omega
    have q0 : Qf A i = 0 := by
      unfold Qf
      apply sum_eq_zero; intro j _; apply sum_eq_zero; intro l _
      have dj := nn j; have dl := nn l; have hj := h1 j; have hl := h1 l
      rcases (show deficit 3 (13 - 1) A i j = 0 ∨ deficit 3 (13 - 1) A i j = 1 by omega) with e1 | e1
      · rw [e1]; ring
      rcases (show deficit 3 (13 - 1) A i l = 0 ∨ deficit 3 (13 - 1) A i l = 1 by omega) with e2 | e2
      · rw [e2]; ring
      by_cases jl : j = l
      · subst jl; rw [h.loopless]; ring
      -- both are red marked neighbours
      have red_of : ∀ y, deficit 3 (13 - 1) A i y = 1 → A i y = 1 := by
        intro y hy
        have b := blue_le y
        rw [r3] at b
        rcases h.binary i y with e | e
        · rw [e] at b; simp only [one_mul, sub_zero, sub_self] at b; omega
        · exact e
      rw [marked_blue h (red_of j e1) e1 (red_of l e2) e2 jl]; ring
    rw [sq, q0]; norm_num

theorem trace2 : 306 ≤ (Zm 3 A * Dm 13 A ^ 2).trace ∧
    (Zm 3 A * Dm 13 A ^ 2).trace ≤ 306 + 18 * (J2 A : ℝ) + 14 * (Pc A : ℝ) := by
  have hreg := reg13 h
  -- tr(Z D^2) = tr(D Z D) = Σ_i (2 Q_i + 3 S_i)
  have e : (Zm 3 A * Dm 13 A ^ 2).trace = ∑ i, ((2 * Qf A i + 3 * Sq A i : ℤ) : ℝ) := by
    rw [pow_two, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    unfold Matrix.trace Matrix.diag
    apply sum_congr rfl; intro i _
    simp only [Matrix.mul_apply, Zm, Dm, Matrix.of_apply]
    have pt : ∀ j, (deficit 3 (13 - 1) A i j : ℝ) * ∑ l, (2 * (A j l : ℝ) + if j = l then ((3 : ℤ) : ℝ) else 0) *
        (deficit 3 (13 - 1) A l i : ℝ) =
        2 * ∑ l, (deficit 3 (13 - 1) A i j : ℝ) * (A j l : ℝ) * (deficit 3 (13 - 1) A i l : ℝ) +
          3 * (deficit 3 (13 - 1) A i j : ℝ) ^ 2 := by
      intro j
      have : ∀ l, (2 * (A j l : ℝ) + if j = l then ((3 : ℤ) : ℝ) else 0) * (deficit 3 (13 - 1) A l i : ℝ) =
          2 * ((A j l : ℝ) * (deficit 3 (13 - 1) A i l : ℝ)) +
            if j = l then 3 * (deficit 3 (13 - 1) A i j : ℝ) else 0 := by
        intro l
        rw [deficit_symm h hreg l i]
        split_ifs with c
        · subst c; push_cast; ring
        · ring
      rw [sum_congr rfl (fun l _ => this l), sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ j), ← mul_sum,
        mul_add, mul_sum, mul_sum]
      congr 1
      · rw [mul_sum]; apply sum_congr rfl; intro l _; ring
      · ring
    rw [sum_congr rfl (fun j _ => pt j), sum_add_distrib, ← mul_sum, ← mul_sum]
    unfold Qf Sq
    push_cast
    ring
  have lo : ∀ i, (9 : ℤ) ≤ 2 * Qf A i + 3 * Sq A i := fun i => by
    have := Qf_nonneg h i; have := Sq_ge h i; linarith
  rw [e]
  constructor
  · have := sum_le_sum (fun i (_ : i ∈ univ) => (show ((9 : ℤ) : ℝ) ≤ ((2 * Qf A i + 3 * Sq A i : ℤ) : ℝ) by
      exact_mod_cast lo i))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this ⊢; linarith
  · have := sum_le_sum (fun i (_ : i ∈ univ) => (show ((2 * Qf A i + 3 * Sq A i : ℤ) : ℝ) ≤
      ((9 + 18 * (if ∃ x, A i x = 1 ∧ common A i x = 0 then 1 else 0) +
        14 * (if redDef 13 A i = 1 then 1 else 0) : ℤ) : ℝ) by exact_mod_cast row_bound h i))
    have e1 : ∑ i, ((9 + 18 * (if ∃ x, A i x = 1 ∧ common A i x = 0 then 1 else 0) +
        14 * (if redDef 13 A i = 1 then 1 else 0) : ℤ) : ℝ) = 306 + 18 * (J2 A : ℝ) + 14 * (Pc A : ℝ) := by
      push_cast
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← sum_filter, ← sum_filter, sum_const, sum_const]
      simp only [nsmul_eq_mul, mul_one, J2, Pc]
      norm_num
    linarith

end

end LeapsInBounds.Proofs.BookRamseyRow4.C13
