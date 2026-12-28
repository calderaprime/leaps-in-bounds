module

public import LeapsInBounds.Proofs.CageWindowSlow
public import LeapsInBounds.Proofs.CageWindowSplit
import Mathlib.Tactic

/-!
# The window theorem for odd girth with a fourth column (Theorem CW3)

Setting of `CageWindowCert`: `Excess G d k e`, `B = farMat G k` (a 0/1 matrix, symmetric, zero
diagonal, row sums `e`), `G(A) = J - B` (`aeval_Gpoly_cage`), `m_i = s2 G k e i = tr (F i (B² - e))`.

* **(g)** `P = B³ - (2e - 1) B` (`Pc`) has non-negative entries (`Pc_nonneg`, from `cube_ge`) and
  row sums `e (e-1)²` (`Pc_row`).
* **(h)** `r_i = tr (F i P)` (`r3`) is not negative, and `∑_{i ≤ k} r_i ≤ e (e-1)² n` (`sum_r3_le`),
  as `F 0 + … + F k = J - B` is a 0/1 matrix.
* **(i)** `∑_{i ≤ k} m_i + r_0 = (e² - e) n` (`sum_s2_add_r3`): an equation; `r_0 = tr B³`.
* **(S3)** Over the eigenvalues other than `d`, `∑ F i E_3 = r_i - e (e-1)² F i (d)` with
  `E_3 = -G³ + (2e - 1) G` (`exists_spectrum_cage3`).
* **Lemma L** (`link_le`, from run 5's `CageWindowTwo`): `2 j m_1 - m_2 ≤ j (j + 1) e n`.

A certificate `C3Cert` has `D`, weights `w_s`, rows `[c_i0, c_i1, c_i2, c_i3]` for `i = 0, …, k`
(`c_i3` multiplies `F i E_3`), `lam` (any sign), `rho ≥ 0`, `mu_1, …, mu_k ≥ 0` and link rows `(j, y)`
with `y ≥ 0`, under the conditions (`cap3OK`)
`c_i2 ≤ lam + mu_i + δ_i` (`δ_1 = ∑ 2 j y`, `δ_2 = -∑ y`, else `0`), `c_i3 ≤ rho` (`1 ≤ i ≤ k`) and
`c_03 ≤ lam + rho`. Its bound is (`cageU3`)
`U3 = c_00 n + ∑_{i ≤ k} F i (d) (-c_i0 + e c_i1 - (e² - e) c_i2 - e (e-1)² c_i3) + lam (e² - e) n
  + rho e (e-1)² n + ∑_{1 ≤ i ≤ k} mu_i e n F i (d) + n ∑ y j (j + 1) e`.

* `cage_sum3` (**Theorem CW3**): with the window counts `n_s` of `cage_sum`, every certificate with
  `C = ∑ c_ij F i E_j ≥ D w_s` on window `s` satisfies `D ∑ w_s n_s ≤ U3`.
* `cage_cert_sum3`, `no_excess_of_cert3` (a pair), `no_excess_of_cuts3` (cuts and an enumeration):
  the same with the conditions checked by computation; `cpoly` takes the fourth column for
  `G³ - (2e - 1) G = -E_3`, so the certificate is passed to it through `flip3`. The positivity test
  `posP` is that of `posAny` (`CageWindowSlow`), on each of the pieces into which the certificate's
  points `pts` cut a window (`pieces`); with no points it is `posAny`.
* `lower_of_prior`, `lower_of_prior_odd`: a proved bound `n(d, 2k+1) ≥ M + t` and the exclusion of
  the orders `M + e`, `t ≤ e < t'`, give `n(d, 2k+1) ≥ M + t'`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageWindowThree

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.CageWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d D e : ℕ}

/-! ### The matrix `P = B³ - (2e - 1) B` -/

variable (G) in
/-- `P = B³ - (2e - 1) B`. -/
noncomputable def Pc (D e : ℕ) : Matrix V V ℝ :=
  farMat G D * farMat G D * farMat G D - (2 * (e : ℝ) - 1) • farMat G D

variable (G) in
/-- `r_i = tr (F i P)`. -/
noncomputable def r3 (D e i : ℕ) : ℝ := (walkMat G ℝ i * Pc G D e).trace

/-- **(g)** `B³ ≥ (2e - 1) B` entrywise. -/
lemma Pc_nonneg (h : Excess G d D e) (x y : V) : 0 ≤ Pc G D e x y := by
  rw [Pc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_nonneg]
  have c : (farMat G D * farMat G D * farMat G D) x y =
      ((∑ z, ∑ w, far G D x z * far G D z w * far G D w y : ℕ) : ℝ) := by
    rw [Matrix.mul_apply, sum_comm]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    rfl
  rcases Nat.eq_zero_or_pos e with he | he
  · have zero : ∀ a b : V, far G D a b = 0 := fun a b =>
      sum_eq_zero_iff.mp (by rw [h.sum_far a, he]) b (mem_univ b)
    rw [c]
    simp [farMat, zero]
  have nat := cube_ge (e := e) (fun a b => far G D a b) (fun a b => far_symm D a b)
    (fun a => far_self D a) (fun a => h.sum_far a) x y
  have two : (((2 * e - 1 : ℕ)) : ℝ) = 2 * (e : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c, ← two]
  simp only [farMat, Matrix.of_apply]
  exact_mod_cast nat

lemma Pc_row (h : Excess G d D e) (x : V) :
    ∑ y, Pc G D e x y = (e : ℝ) * ((e : ℝ) - 1) ^ 2 := by
  have r1 : ∀ z, ∑ y, farMat G D z y = e := farMat_row h
  have r2 : ∀ z, ∑ y, (farMat G D * farMat G D) z y = (e : ℝ) * e := by
    intro z
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, r1, ← sum_mul]
  have r3' : ∑ y, (farMat G D * farMat G D * farMat G D) x y = (e : ℝ) * e * e := by
    simp only [Matrix.mul_apply (M := farMat G D * farMat G D)]
    rw [sum_comm]
    simp only [← mul_sum, r1, ← sum_mul, r2]
  simp only [Pc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
    r1, r3']
  ring

lemma Pc_symm (x y : V) : Pc G D e y x = Pc G D e x y := by
  have : (Pc G D e).IsSymm := by
    have hB : (farMat G D)ᵀ = farMat G D := by
      ext a b
      rw [Matrix.transpose_apply]
      exact farMat_symm b a
    unfold Matrix.IsSymm Pc
    rw [transpose_sub, transpose_mul, transpose_mul, transpose_smul, hB, Matrix.mul_assoc]
  exact this.apply x y

/-- **(h)**, first half: `r_i ≥ 0`. -/
lemma r3_nonneg (h : Excess G d D e) (i : ℕ) : 0 ≤ r3 G D e i :=
  tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => Pc_nonneg h x y

/-- **(h)**, second half: `∑_{i ≤ D} r_i ≤ e (e-1)² n`, as `F 0 + … + F D` is a 0/1 matrix. -/
lemma sum_r3_le (h : Excess G d D e) :
    ∑ i ∈ range (D + 1), r3 G D e i ≤ (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V := by
  have e1 : ∑ i ∈ range (D + 1), r3 G D e i =
      ∑ x, ∑ y, (mult (G := G) x D y : ℝ) * Pc G D e y x := by
    simp only [r3, tr_mul_eq]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, mult_eq_sum_walkNum]
    simp only [walkMat, Matrix.of_apply, Nat.cast_sum]
  rw [e1]
  have e2 : ∀ x, ∑ y, (mult (G := G) x D y : ℝ) * Pc G D e y x ≤
      (e : ℝ) * ((e : ℝ) - 1) ^ 2 := by
    intro x
    rw [← Pc_row h x]
    refine sum_le_sum fun y _ => ?_
    rw [Pc_symm x y]
    exact mul_le_of_le_one_left (Pc_nonneg h x y) (by exact_mod_cast mult_le_one h.girth x y)
  refine (sum_le_sum fun x _ => e2 x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ### The equation (i) -/

lemma walkMat_zero : walkMat G ℝ 0 = 1 := by
  ext x y
  simp only [walkMat, Matrix.of_apply, walkNum_zero, Matrix.one_apply]
  split_ifs <;> simp

lemma trace_farMat : (farMat G D).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, farMat, Matrix.of_apply, far_self, Nat.cast_zero,
    sum_const_zero]

/-- `r_0 = tr B³`. -/
lemma r3_zero : r3 G D e 0 = (farMat G D * farMat G D * farMat G D).trace := by
  rw [r3, walkMat_zero, Matrix.one_mul, Pc, trace_sub, trace_smul, trace_farMat, smul_zero,
    sub_zero]

/-- **(i)** `∑_{i ≤ D} tr (F i (B² - e)) + tr B³ = (e² - e) n`: the sum of the `F i` is `J - B`. -/
lemma sum_s2_add_r3 (h : Excess G d D e) :
    ∑ i ∈ range (D + 1), s2 G D e i + r3 G D e 0 = ((e : ℝ) ^ 2 - e) * Fintype.card V := by
  have hsum : ∑ i ∈ range (D + 1), walkMat G ℝ i = ones ℝ - farMat G D := by
    rw [← aeval_Gpoly_cage h, Gpoly, map_sum]
    simp only [aeval_wp h.regular ℝ]
  have e1 : ∑ i ∈ range (D + 1), s2 G D e i = ((ones ℝ - farMat G D) * Tc G D e).trace := by
    simp only [s2]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hsum]
  have JT : ((ones ℝ : Matrix V V ℝ) * Tc G D e).trace =
      ((e : ℝ) ^ 2 - e) * Fintype.card V := by
    rw [tr_mul_eq, sum_comm]
    simp only [ones, Matrix.of_apply, one_mul, Tc_row h, sum_const, card_univ, nsmul_eq_mul]
    ring
  have BT : (farMat G D * Tc G D e).trace = (farMat G D * farMat G D * farMat G D).trace := by
    rw [Tc, Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, Matrix.mul_one, trace_farMat,
      smul_zero, sub_zero, Matrix.mul_assoc]
  rw [e1, Matrix.sub_mul, trace_sub, JT, BT, r3_zero]
  ring

/-! ### Lemma L (from run 5's `CageWindowTwo`) -/

lemma s2_eq (i : ℕ) : s2 G D e i =
    (walkMat G ℝ i * (farMat G D * farMat G D)).trace - e * t0 G i := by
  unfold s2 Tc t0
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, Matrix.mul_one, smul_eq_mul]

lemma walkMat_one (hreg : G.IsRegularOfDegree d) : walkMat G ℝ 1 = G.adjMatrix ℝ := by
  rw [← aeval_wp hreg ℝ 1]
  simp [wp]

lemma walkMat_two (hreg : G.IsRegularOfDegree d) :
    walkMat G ℝ 2 = G.adjMatrix ℝ * G.adjMatrix ℝ - (d : ℝ) • 1 := by
  have h2 : wp ℝ d 2 = X * X - C (d : ℝ) := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, wp]
    simp [wp]
  rw [← aeval_wp hreg ℝ 2, h2, map_sub, map_mul, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one]

/-- The entries of `A B` are natural numbers. -/
lemma adj_far_nat (w z : V) : ∃ p : ℕ, (G.adjMatrix ℝ * farMat G D) w z = p := by
  refine ⟨∑ x, if G.Adj w x then far G D x z else 0, ?_⟩
  rw [Matrix.mul_apply]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  simp only [adjMatrix_apply, farMat, Matrix.of_apply]
  split_ifs <;> simp

lemma link_int (p j b : ℕ) (hb : b ≤ 1) :
    (0 : ℤ) ≤ (p : ℤ) * p - p - (b : ℤ) * (2 * j * p - j * (j + 1)) := by
  interval_cases b
  · simp only [Nat.cast_zero, zero_mul, sub_zero]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have h1 : (1 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Int.natCast_nonneg p)]
  · simp only [Nat.cast_one, one_mul]
    by_cases h : (p : ℤ) ≤ j
    · have h1 : (0 : ℤ) ≤ (j : ℤ) + 1 - p := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h) h1]
    · have h1 : (j : ℤ) + 1 ≤ p := by omega
      have h2 : (0 : ℤ) ≤ (p : ℤ) - j := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]

/-- Lemma L for matrices: `A`, `B` symmetric, `A B` with natural entries, `B` a 0/1 matrix. -/
lemma link_core (A B : Matrix V V ℝ) (n e d : ℝ) (j : ℕ) (hAT : Aᵀ = A) (hBT : Bᵀ = B)
    (hP : ∀ w z, ∃ p : ℕ, (A * B) w z = p) (hb : ∀ z w, ∃ b : ℕ, b ≤ 1 ∧ B z w = b)
    (sumP : ∑ w, ∑ z, (A * B) w z = d * e * n) (trBB : (B * B).trace = e * n)
    (sumB : ∑ w, ∑ z, B z w = e * n) :
    2 * (j : ℝ) * (A * (B * B)).trace - ((A * A - d • 1) * (B * B)).trace ≤
      (j : ℝ) * (j + 1) * e * n := by
  have hT : B * A = (A * B)ᵀ := by rw [transpose_mul, hAT, hBT]
  have m1 : (A * (B * B)).trace = ∑ w, ∑ z, (A * B) w z * B z w := by
    rw [← Matrix.mul_assoc, tr_mul_eq]
  have trAABB : (A * A * (B * B)).trace = ∑ w, ∑ z, (A * B) w z * (A * B) w z := by
    have e1 : (A * A * (B * B)).trace = (A * B * (B * A)).trace := by
      rw [Matrix.mul_assoc A A (B * B), Matrix.trace_mul_comm A (A * (B * B))]
      simp only [Matrix.mul_assoc]
    rw [e1, tr_mul_eq, hT]
    simp only [Matrix.transpose_apply]
  have m2 : ((A * A - d • 1) * (B * B)).trace =
      ∑ w, ∑ z, (A * B) w z * (A * B) w z - d * (e * n) := by
    rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, Matrix.one_mul, trBB, trAABB,
      smul_eq_mul]
  have key : ∀ w z, 0 ≤ (A * B) w z * (A * B) w z - (A * B) w z -
      (2 * (j : ℝ) * ((A * B) w z * B z w) - (j : ℝ) * (j + 1) * B z w) := by
    intro w z
    obtain ⟨p, hp⟩ := hP w z
    obtain ⟨b, hb1, hbz⟩ := hb z w
    have hi := link_int p j b hb1
    have hr : (0 : ℝ) ≤ (p : ℝ) * p - p - (b : ℝ) * (2 * j * p - j * (j + 1)) := by
      exact_mod_cast hi
    rw [hp, hbz]
    linarith
  have S := sum_nonneg fun w (_ : w ∈ (univ : Finset V)) =>
    sum_nonneg fun z (_ : z ∈ (univ : Finset V)) => key w z
  simp only [sum_sub_distrib, ← mul_sum] at S
  rw [sumP, sumB] at S
  rw [m1, m2]
  linarith

/-- **Lemma L**: `2 j m_1 - m_2 ≤ j (j + 1) e n`. -/
theorem link_le (h : Excess G d D e) (hD : 1 ≤ D) (j : ℕ) :
    2 * (j : ℝ) * s2 G D e 1 - s2 G D e 2 ≤ (j : ℝ) * (j + 1) * e * Fintype.card V := by
  have hAT : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := G.isSymm_adjMatrix
  have hBT : (farMat G D)ᵀ = farMat G D := by
    ext a b
    rw [Matrix.transpose_apply]
    exact farMat_symm b a
  obtain ⟨-, BJ, -⟩ := products_cage h
  have AJ : G.adjMatrix ℝ * ones ℝ = (d : ℝ) • ones ℝ := by
    have h1 := aeval_mul_ones (G := G) h.regular (X : ℝ[X])
    simpa using h1
  have z1 : t0 G 1 = 0 := by rw [t0_cage h (by omega)]; simp
  have z2 : t0 G 2 = 0 := by rw [t0_cage h (by omega)]; simp
  have sumP : ∑ w, ∑ z, (G.adjMatrix ℝ * farMat G D) w z =
      (d : ℝ) * e * (Fintype.card V : ℝ) := by
    have h1 : (G.adjMatrix ℝ * farMat G D * ones ℝ).trace =
        (d : ℝ) * e * (Fintype.card V : ℝ) := by
      rw [Matrix.mul_assoc, BJ, Matrix.mul_smul, AJ, smul_smul, trace_smul, tr_J, smul_eq_mul]
      ring
    rw [← h1, tr_mul_eq]
    simp [ones]
  have trBB : (farMat G D * farMat G D).trace = (e : ℝ) * (Fintype.card V : ℝ) := by
    rw [tr_mul_eq]
    have sq : ∀ x y, farMat G D x y * farMat G D y x = farMat G D x y := fun x y => by
      rw [farMat_symm y x, farMat_sq]
    simp only [sq, farMat_row h, sum_const, card_univ, nsmul_eq_mul]
    ring
  have sumB : ∑ w, ∑ z, farMat G D z w = (e : ℝ) * (Fintype.card V : ℝ) := by
    rw [sum_comm]
    simp only [farMat_row h, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hb : ∀ z w, ∃ b : ℕ, b ≤ 1 ∧ farMat G D z w = b := fun z w =>
    ⟨far G D z w, far_le_one (G := G) D z w, by simp only [farMat, Matrix.of_apply]⟩
  have e1 : s2 G D e 1 = (G.adjMatrix ℝ * (farMat G D * farMat G D)).trace := by
    rw [s2_eq, z1, mul_zero, sub_zero, walkMat_one h.regular]
  have e2 : s2 G D e 2 = ((G.adjMatrix ℝ * G.adjMatrix ℝ - (d : ℝ) • 1) *
      (farMat G D * farMat G D)).trace := by
    rw [s2_eq, z2, mul_zero, sub_zero, walkMat_two h.regular]
  rw [e1, e2]
  exact link_core (G.adjMatrix ℝ) (farMat G D) (Fintype.card V) e d j hAT hBT
    (fun w z => adj_far_nat w z) hb sumP trBB sumB

/-! ### The spectrum, with the third moment -/

/-- The trace of `F i (J - B)³`. -/
lemma traces_cage3 (h : Excess G d D e) (i : ℕ) :
    (walkMat G ℝ i * (ones ℝ - farMat G D) ^ 3).trace =
      (((Fintype.card V : ℝ) - 2 * e) * (Fintype.card V - e) + e ^ 2) * Fintype.card V *
        Fd d i - r3 G D e i - (2 * e - 1) * s1 G D i := by
  obtain ⟨JJ, BJ, JB⟩ := products_cage h
  set B := farMat G D with hB
  set J : Matrix V V ℝ := ones ℝ with hJ
  have trF : (walkMat G ℝ i * J).trace = Fintype.card V * Fd d i := by
    rw [hJ, walk_ones h.regular, trace_smul, tr_J, smul_eq_mul, mul_comm]
  have BBJ : B * B * J = ((e : ℝ) * e) • J := by
    rw [Matrix.mul_assoc, BJ, Matrix.mul_smul, BJ, smul_smul]
  have N2 : (J - B) * (J - B) = ((Fintype.card V : ℝ) - 2 * e) • J + B * B := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, JJ, JB, BJ]
    module
  have N3 : (J - B) ^ 3 =
      (((Fintype.card V : ℝ) - 2 * e) * (Fintype.card V - e) + e ^ 2) • J - B * B * B := by
    rw [pow_succ, pow_two, N2, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.smul_mul, JJ, JB, BBJ]
    module
  have BBB : B * B * B = Pc G D e + (2 * (e : ℝ) - 1) • B := by rw [Pc, sub_add_cancel]
  rw [N3, BBB, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, Matrix.mul_smul,
    Matrix.mul_smul, trace_smul, trace_smul, trF]
  simp only [smul_eq_mul, r3, s1, ← hB]
  ring

/-- **The spectrum and the sums**, `exists_spectrum_cage` with a fourth sum (S3). -/
theorem exists_spectrum_cage3 (h : Excess G d D e) : ∃ (l : V → ℝ) (i0 : V),
    (∀ k, k ≠ i0 → |(Gpoly d D).eval (l k)| ≤ e) ∧
    ∀ i : ℕ,
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) = t0 G i - Fd d i ∧
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) =
        e * Fd d i - s1 G D i ∧
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * ((Gpoly d D).eval (l k) ^ 2 - e) =
        s2 G D e i - ((e : ℝ) ^ 2 - e) * Fd d i ∧
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) *
          (-(Gpoly d D).eval (l k) ^ 3 + (2 * e - 1) * (Gpoly d D).eval (l k)) =
        r3 G D e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i := by
  have hA : (G.adjMatrix ℝ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  set l := hA.eigenvalues with hl
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have : Nonempty V := h.conn.nonempty
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos (α := V)
  -- `G(d) = n - e`
  have gd : (Gpoly d D).eval (d : ℝ) = n - e := by
    obtain ⟨x⟩ := this
    have e1 := congrFun (congrFun (aeval_mul_ones h.regular (Gpoly d D)) x) x
    rw [aeval_Gpoly_cage h] at e1
    have e2 : (((ones ℝ : Matrix V V ℝ) - farMat G D) * (ones ℝ : Matrix V V ℝ)) x x =
        n - e := by
      rw [Matrix.mul_apply]
      simp only [Matrix.sub_apply, ones, Matrix.of_apply, mul_one, sum_sub_distrib, farMat_row h,
        sum_const, card_univ, nsmul_eq_mul, hn]
    rw [e2] at e1
    simpa [ones] using e1.symm
  -- there is an eigenvalue `d`
  obtain ⟨i0, hi0⟩ : ∃ i0, l i0 = d := by
    by_contra hc
    push Not at hc
    set one : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => (1 : ℝ)) with hone
    have perp : ∀ k, inner ℝ (hA.eigenvectorBasis k) one = 0 := by
      intro k
      have := sum_eq_zero_of_eigen h.regular (hA.mulVec_eigenvectorBasis k) (hc k)
      simpa [PiLp.inner_apply, hone] using this
    have h1 := hA.eigenvectorBasis.sum_inner_mul_inner one one
    rw [sum_eq_zero fun k _ => by rw [perp k, mul_zero]] at h1
    have h2 : inner ℝ one one = n := by
      simp [hone, hn, EuclideanSpace.norm_sq_eq]
    linarith
  -- and only one
  have uniq : ∀ k, k ≠ i0 → l k ≠ d := by
    intro k hk c
    have con : ∀ j, l j = d → ∀ x y, hA.eigenvectorBasis j x = hA.eigenvectorBasis j y := by
      intro j hj x y
      have eig := hA.mulVec_eigenvectorBasis j
      rw [← hl, hj] at eig
      exact const_of_eigen h.conn h.regular eig x y
    obtain ⟨x⟩ := this
    have orth : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis i0) = 0 :=
      hA.eigenvectorBasis.orthonormal.inner_eq_zero hk
    have e1 : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis i0) =
        n * (hA.eigenvectorBasis k x * hA.eigenvectorBasis i0 x) := by
      rw [PiLp.inner_apply, sum_congr rfl (g := fun _ =>
        hA.eigenvectorBasis k x * hA.eigenvectorBasis i0 x) (fun y _ => by
          rw [con k c y x, con i0 hi0 y x]; simp [mul_comm])]
      rw [sum_const, card_univ, nsmul_eq_mul, hn]
    have zero : ∀ j, l j = d → hA.eigenvectorBasis j x = 0 → False := by
      intro j hj hz
      exact hA.eigenvectorBasis.orthonormal.ne_zero j (by ext y; simpa [con j hj y x] using hz)
    rw [e1] at orth
    rcases mul_eq_zero.mp ((mul_eq_zero.mp orth).resolve_left hn0.ne') with hz | hz
    · exact zero k c hz
    · exact zero i0 hi0 hz
  refine ⟨l, i0, fun k hk => abs_Gpoly_le_cage h hA k (uniq k hk), fun i => ?_⟩
  have W : aeval (G.adjMatrix ℝ) (wp ℝ d i) = walkMat G ℝ i := aeval_wp h.regular ℝ i
  have S : ∀ j : ℕ, ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) ^ j =
      (walkMat G ℝ i * (ones ℝ - farMat G D) ^ j).trace - Fd d i * (n - e) ^ j := by
    intro j
    have E := trace_aeval_eigenvalues hA (wp ℝ d i * Gpoly d D ^ j)
    simp only [eval_mul, eval_pow] at E
    rw [sum_erase_eq_sub (mem_univ i0), ← E, hi0, gd, map_mul, map_pow, W, aeval_Gpoly_cage h, Fd]
  obtain ⟨T1, T2⟩ := traces_cage h i
  have T3 := traces_cage3 h i
  have s0 := S 0
  have s1' := S 1
  have s2' := S 2
  have s3' := S 3
  simp only [pow_zero, mul_one] at s0
  simp only [pow_one] at s1'
  rw [pow_one] at T1
  rw [T1, ← hn] at s1'
  rw [T2, ← hn] at s2'
  rw [T3, ← hn] at s3'
  have s0' : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) = t0 G i - Fd d i := s0
  have s1'' : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) =
      e * Fd d i - s1 G D i := by rw [s1']; ring
  refine ⟨s0', s1'', ?_, ?_⟩
  · have split : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * ((Gpoly d D).eval (l k) ^ 2 - e) =
        ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) ^ 2 -
          e * ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [split, s2', s0']
    ring
  · have split : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) *
          (-(Gpoly d D).eval (l k) ^ 3 + (2 * e - 1) * (Gpoly d D).eval (l k)) =
        -∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) ^ 3 +
          (2 * e - 1) * ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) := by
      rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [split, s3', s1'']
    ring

/-! ### Certificates -/

/-- A certificate of Theorem CW3: `base` holds `D`, the weights, the rows `[c_i0, c_i1, c_i2, c_i3]`
for `i = 0, …, k` (`c_i3` is the coefficient of `F i E_3`, `E_3 = -G³ + (2e - 1) G`) and the limit;
`lam` (any sign), `rho ≥ 0`, `mu = [mu_1, …, mu_k]`, the rows "link j" with multiplier `y`, as
pairs `(j, y)`, and for the checker only: points at which each window is cut (`pts`, see `posP`). -/
structure C3Cert where
  base : Cert
  lam : ℤ
  rho : ℤ
  mu : List ℤ
  links : List (ℕ × ℤ)
  pts : List (List ℤ)

/-- `mu_(i+1)`. -/
def C3Cert.m (c : C3Cert) (i : ℕ) : ℤ := c.mu.getD i 0

/-- `∑ 2 j y`: what the link rows add to the cap of `c_12`. -/
def y1L : List (ℕ × ℤ) → ℤ
  | [] => 0
  | r :: l => r.2 * (2 * r.1) + y1L l

/-- `∑ y`: what the link rows take from the cap of `c_22`. -/
def y2L : List (ℕ × ℤ) → ℤ
  | [] => 0
  | r :: l => r.2 + y2L l

/-- `∑ y j (j + 1) e`. -/
def bL (e : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | r :: l => r.2 * (r.1 * (r.1 + 1) * e) + bL e l

lemma links_le {m1 m2 n : ℝ} {e : ℕ}
    (hl : ∀ j : ℕ, 2 * (j : ℝ) * m1 - m2 ≤ (j : ℝ) * (j + 1) * e * n) :
    ∀ l : List (ℕ × ℤ), (l.all fun r => decide (0 ≤ r.2)) = true →
      (y1L l : ℝ) * m1 - (y2L l : ℝ) * m2 ≤ (bL e l : ℝ) * n
  | [], _ => by simp [y1L, y2L, bL]
  | r :: l, hall => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have ih := links_le hl l hall.2
    have hy : (0 : ℝ) ≤ (r.2 : ℝ) := by exact_mod_cast hall.1
    have h1 := mul_le_mul_of_nonneg_left (hl r.1) hy
    simp only [y1L, y2L, bL]
    push_cast
    nlinarith [ih, h1]

/-- What the link rows add to the cap of `c_(i+1),2`. -/
def delta3 (c : C3Cert) (i : ℕ) : ℤ :=
  if i = 0 then y1L c.links else if i = 1 then -y2L c.links else 0

/-- `k ≥ 2`, `rho ≥ 0`, `y ≥ 0`, `c_03 ≤ lam + rho`, and for `1 ≤ i ≤ k`: `mu_i ≥ 0`,
`c_i2 ≤ lam + mu_i + δ_i`, `c_i3 ≤ rho`. -/
def cap3OK (k : ℕ) (c : C3Cert) : Bool :=
  decide (2 ≤ k) && decide (0 ≤ c.rho) && (c.links.all fun r => decide (0 ≤ r.2)) &&
    decide (c.base.co 0 3 ≤ c.lam + c.rho) &&
    allBelow (fun i => decide (0 ≤ c.m i) &&
      decide (c.base.co (i + 1) 2 ≤ c.lam + c.m i + delta3 c i) &&
      decide (c.base.co (i + 1) 3 ≤ c.rho)) k

/-- The bound `U3` of a certificate. -/
def cageU3 (d k e : ℕ) (n : ℤ) (c : C3Cert) : ℤ :=
  c.base.co 0 0 * n + isum (fun i => zeval (fpoly d i) d *
    (-c.base.co i 0 + e * c.base.co i 1 - ((e : ℤ) ^ 2 - e) * c.base.co i 2 -
      (e : ℤ) * ((e : ℤ) - 1) ^ 2 * c.base.co i 3)) (k + 1) +
  c.lam * (((e : ℤ) ^ 2 - e) * n) + c.rho * ((e : ℤ) * ((e : ℤ) - 1) ^ 2 * n) +
  isum (fun i => c.m i * (e * n * zeval (fpoly d (i + 1)) d)) k + bL e c.links * n

/-- `C(x) = ∑_{i ≤ k} F i (x) (c_i0 + c_i1 G + c_i2 (G² - e) + c_i3 E_3)` at a real point. -/
noncomputable def cval (d k e : ℕ) (c : Cert) (x : ℝ) : ℝ :=
  ∑ i ∈ range (k + 1), (wp ℝ d i).eval x *
    (c.co i 0 + c.co i 1 * (Gpoly d k).eval x + c.co i 2 * ((Gpoly d k).eval x ^ 2 - e) +
      c.co i 3 * (-(Gpoly d k).eval x ^ 3 + (2 * e - 1) * (Gpoly d k).eval x))

/-- **Theorem CW3.** With the numbers `n_s` of eigenvalues in the windows, every certificate with
`C ≥ D w_s` on window `s` satisfies `D ∑ w_s n_s ≤ U3`. -/
theorem cage_sum3 {k : ℕ} (h : Excess G d k e) {a b : ℕ → ℝ} (W : Windows d k e a b) :
    ∃ N : ℕ → ℕ, ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : C3Cert,
      cap3OK k c = true →
      (∀ s < k, ∀ x : ℝ, a s ≤ x → x ≤ b s → (c.base.D : ℝ) * c.base.wt s ≤ cval d k e c.base x) →
      c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) ≤ cageU3 d k e (Fintype.card V) c := by
  obtain ⟨l, i0, hg, hS⟩ := exists_spectrum_cage3 h
  set N : ℕ → ℕ := fun s => #((univ.erase i0).filter fun v => a s ≤ l v ∧ l v ≤ b s) with hN
  -- each eigenvalue other than `d` lies in exactly one window
  have only : ∀ v ∈ univ.erase i0, ∀ f : ℕ → ℝ, ∃ s < k, (a s ≤ l v ∧ l v ≤ b s) ∧
      ∑ t ∈ range k, f t * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = f s := by
    intro v hv f
    obtain ⟨s, hs, h1, h2⟩ := W.mem (l v) (hg v (ne_of_mem_erase hv))
    refine ⟨s, hs, ⟨h1, h2⟩, ?_⟩
    rw [sum_eq_single s]
    · rw [ite_eq_left ⟨h1, h2⟩, mul_one]
    · intro t ht hts
      rw [mem_range] at ht
      rw [ite_eq_right, mul_zero]
      rintro ⟨h3, h4⟩
      rcases Nat.lt_or_gt_of_ne hts with c1 | c1
      · have := W.sep s hs t c1
        linarith
      · have := W.sep t ht s c1
        linarith
    · intro c1; exact absurd (mem_range.mpr hs) c1
  have count : ∀ f : ℕ → ℝ, ∑ v ∈ univ.erase i0,
      ∑ t ∈ range k, f t * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) =
        ∑ t ∈ range k, f t * N t := by
    intro f
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum, sum_boole]
  have total : ∑ s ∈ range k, N s + 1 = Fintype.card V := by
    have h1 := count (fun _ => 1)
    have h2 : ∀ v ∈ univ.erase i0, ∑ t ∈ range k,
        (1 : ℝ) * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = 1 := by
      intro v hv
      obtain ⟨s, -, -, c⟩ := only v hv (fun _ => 1)
      exact c
    rw [sum_congr rfl h2, sum_const, card_erase_of_mem (mem_univ i0), card_univ,
      nsmul_eq_mul, mul_one] at h1
    simp only [one_mul] at h1
    have h3 : Fintype.card V - 1 = ∑ s ∈ range k, N s := by exact_mod_cast h1
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  refine ⟨N, total, fun c hcap hpos => ?_⟩
  have point : ∀ v ∈ univ.erase i0,
      ∑ s ∈ range k, ((c.base.D : ℝ) * c.base.wt s) *
        (if a s ≤ l v ∧ l v ≤ b s then 1 else 0) ≤ cval d k e c.base (l v) := by
    intro v hv
    obtain ⟨s, hs, ⟨h1, h2⟩, one⟩ := only v hv (fun s => (c.base.D : ℝ) * c.base.wt s)
    rw [one]; exact hpos s hs (l v) h1 h2
  have sumineq := sum_le_sum point
  rw [count] at sumineq
  -- the conditions of the certificate
  unfold cap3OK at hcap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
  obtain ⟨⟨⟨⟨hk2, hrho⟩, hy⟩, hc03⟩, hcaps⟩ := hcap
  have cap : ∀ i < k, 0 ≤ c.m i ∧ c.base.co (i + 1) 2 ≤ c.lam + c.m i + delta3 c i ∧
      c.base.co (i + 1) 3 ≤ c.rho := by
    intro i hi
    have := of_allBelow hcaps i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- the sum of `C` over the eigenvalues other than `d`
  have rhs : ∑ v ∈ univ.erase i0, cval d k e c.base (l v) =
      ∑ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) := by
    simp only [cval]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨S0, S1, S2, S3⟩ := hS i
    rw [← S0, ← S1, ← S2, ← S3]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    ring
  have T0 : ∀ i ∈ range (k + 1), t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0 :=
    fun i hi => t0_cage h (by have := mem_range.mp hi; omega)
  have T1 : ∀ i ∈ range (k + 1), s1 G k i = 0 := fun i hi =>
    s1_zero (by have := mem_range.mp hi; omega)
  have rhs2 : ∑ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) =
      (c.base.co 0 0 : ℝ) * Fintype.card V + ∑ i ∈ range (k + 1), Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
          (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
      (∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i +
        ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i) := by
    have split : ∀ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) =
        (if i = 0 then (c.base.co i 0 : ℝ) * Fintype.card V else 0) + (Fd d i *
          (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
            (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
          ((c.base.co i 2 : ℝ) * s2 G k e i + (c.base.co i 3 : ℝ) * r3 G k e i)) := by
      intro i hi
      rw [T0 i hi, T1 i hi]
      split_ifs <;> ring
    rw [sum_congr rfl split, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_ite_eq' (range (k + 1)) 0, ite_eq_left (mem_range.mpr (Nat.succ_pos k))]
    ring
  -- the part that depends on the graph
  have m0 : s2 G k e 0 = 0 := s2_zero h
  have eqI := sum_s2_add_r3 h
  rw [sum_range_succ', m0, add_zero] at eqI
  have hR := sum_r3_le h
  rw [sum_range_succ'] at hR
  have links := links_le (m1 := s2 G k e 1) (m2 := s2 G k e 2) (n := (Fintype.card V : ℝ))
    (e := e) (fun j => link_le h (by omega) j) c.links hy
  have dsum : ∑ i ∈ range k, (delta3 c i : ℝ) * s2 G k e (i + 1) =
      (y1L c.links : ℝ) * s2 G k e 1 - (y2L c.links : ℝ) * s2 G k e 2 := by
    have sub : ∑ i ∈ range 2, (delta3 c i : ℝ) * s2 G k e (i + 1) =
        ∑ i ∈ range k, (delta3 c i : ℝ) * s2 G k e (i + 1) := by
      refine sum_subset (range_subset_range.mpr hk2) fun i _ hi => ?_
      rw [mem_range, not_lt] at hi
      have d0 : delta3 c i = 0 := by
        unfold delta3
        split_ifs <;> omega
      rw [d0, Int.cast_zero, zero_mul]
    have d0 : delta3 c 0 = y1L c.links := rfl
    have d1 : delta3 c 1 = -y2L c.links := rfl
    have t0' : (delta3 c 0 : ℝ) * s2 G k e (0 + 1) = (y1L c.links : ℝ) * s2 G k e 1 := by
      rw [d0]
    have t1' : (delta3 c 1 : ℝ) * s2 G k e (1 + 1) = -((y2L c.links : ℝ) * s2 G k e 2) := by
      rw [d1]; simp
    rw [← sub, sum_range_succ, sum_range_one, t0', t1']
    ring
  have bud : ∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i +
        ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i ≤
      (c.lam : ℝ) * (((e : ℝ) ^ 2 - e) * Fintype.card V) +
        (c.rho : ℝ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V) +
        ∑ i ∈ range k, (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) +
        (bL e c.links : ℝ) * Fintype.card V := by
    have A2 : ∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i =
        ∑ i ∈ range k, (c.base.co (i + 1) 2 : ℝ) * s2 G k e (i + 1) := by
      rw [sum_range_succ', m0, mul_zero, add_zero]
    have A3 : ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i =
        ∑ i ∈ range k, (c.base.co (i + 1) 3 : ℝ) * r3 G k e (i + 1) +
          (c.base.co 0 3 : ℝ) * r3 G k e 0 := sum_range_succ' _ _
    rw [A2, A3]
    have each2 : ∀ i ∈ range k, (c.base.co (i + 1) 2 : ℝ) * s2 G k e (i + 1) ≤
        (c.lam : ℝ) * s2 G k e (i + 1) + (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) +
          (delta3 c i : ℝ) * s2 G k e (i + 1) := by
      intro i hi
      obtain ⟨c1, c2, -⟩ := cap i (mem_range.mp hi)
      have c1' : (0 : ℝ) ≤ c.m i := by exact_mod_cast c1
      have c2' : (c.base.co (i + 1) 2 : ℝ) ≤ c.lam + c.m i + delta3 c i := by exact_mod_cast c2
      have h1 := mul_le_mul_of_nonneg_right c2' (s2_nonneg h (i + 1))
      have h2 := mul_le_mul_of_nonneg_left (s2_le h (i + 1)) c1'
      linarith
    have each3 : ∀ i ∈ range k, (c.base.co (i + 1) 3 : ℝ) * r3 G k e (i + 1) ≤
        (c.rho : ℝ) * r3 G k e (i + 1) := by
      intro i hi
      obtain ⟨-, -, c3⟩ := cap i (mem_range.mp hi)
      have c3' : (c.base.co (i + 1) 3 : ℝ) ≤ c.rho := by exact_mod_cast c3
      exact mul_le_mul_of_nonneg_right c3' (r3_nonneg h (i + 1))
    have zero3 : (c.base.co 0 3 : ℝ) * r3 G k e 0 ≤ ((c.lam : ℝ) + c.rho) * r3 G k e 0 := by
      have c3' : (c.base.co 0 3 : ℝ) ≤ c.lam + c.rho := by exact_mod_cast hc03
      exact mul_le_mul_of_nonneg_right c3' (r3_nonneg h 0)
    have S2 := sum_le_sum each2
    have S3 := sum_le_sum each3
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, dsum] at S2
    rw [← mul_sum] at S3
    have hr : (0 : ℝ) ≤ c.rho := by exact_mod_cast hrho
    have hR' : (c.rho : ℝ) * ∑ i ∈ range k, r3 G k e (i + 1) + c.rho * r3 G k e 0 ≤
        c.rho * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hR hr
    have lamI : (c.lam : ℝ) * ∑ i ∈ range k, s2 G k e (i + 1) + c.lam * r3 G k e 0 =
        c.lam * (((e : ℝ) ^ 2 - e) * Fintype.card V) := by rw [← mul_add, eqI]
    rw [add_mul] at zero3
    linarith [S2, S3, zero3, hR', lamI, links]
  have Fz : ∀ i, Fd d i = (zeval (fpoly d i) d : ℝ) := fun i => by
    rw [Fd, ← peval_fpoly, show ((d : ℕ) : ℝ) = ((d : ℤ) : ℝ) by norm_cast, peval_intCast]
  have Ucast : (cageU3 d k e (Fintype.card V) c : ℝ) =
      (c.base.co 0 0 : ℝ) * Fintype.card V + ∑ i ∈ range (k + 1), Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
          (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
      ((c.lam : ℝ) * (((e : ℝ) ^ 2 - e) * Fintype.card V) +
        (c.rho : ℝ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V) +
        ∑ i ∈ range k, (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) +
        (bL e c.links : ℝ) * Fintype.card V) := by
    rw [cageU3, isum_eq, isum_eq]
    simp only [Fz]
    push_cast
    ring
  have lhs : ∑ s ∈ range k, (c.base.D : ℝ) * c.base.wt s * N s =
      (c.base.D : ℝ) * ∑ s ∈ range k, (c.base.wt s : ℝ) * N s := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [lhs, rhs, rhs2] at sumineq
  have fin : ((c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) : ℤ) : ℝ) ≤
      (cageU3 d k e (Fintype.card V) c : ℝ) := by
    rw [Ucast]
    push_cast
    linarith
  exact_mod_cast fin

/-! ### The checker -/

/-- The certificate with the fourth column for `G³ - (2e - 1) G = -E_3`, as `cpoly` takes it. -/
def flip3 (c : Cert) : Cert :=
  ⟨c.D, c.w, c.c.map fun r => [r.getD 0 0, r.getD 1 0, r.getD 2 0, -r.getD 3 0], c.limit⟩

lemma flip3_co (c : Cert) (i : ℕ) :
    (flip3 c).co i 0 = c.co i 0 ∧ (flip3 c).co i 1 = c.co i 1 ∧
    (flip3 c).co i 2 = c.co i 2 ∧ (flip3 c).co i 3 = -c.co i 3 := by
  simp only [flip3, Cert.co, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases c.c[i]? with _ | r <;> simp

/-- With `k + 1` rows, `cpoly` of `flip3 c` is `C`. -/
lemma peval_flip3 (d k e : ℕ) (c : Cert) (hL : c.c.length = k + 1) (x : ℝ) :
    peval (cpoly d k e (flip3 c)) x = cval d k e c x := by
  rw [peval_cpoly, cval]
  have len : (flip3 c).c.length = k + 1 := by simp [flip3, hL]
  rw [len]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨h0, h1, h2, h3⟩ := flip3_co c i
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- `F ≥ 0` on `[a / DW, b / DW]`: the fast test, or else the full one (as in `posAny`). -/
def piece (DW a b : ℤ) (F : List ℤ) : Bool :=
  decide (a < b) && (checkT keep (hsub a (b - a) DW F) || checkOn DW a b F)

lemma piece_sound {DW a b : ℤ} {F : List ℤ} (h : piece DW a b F = true) (hW : 0 < DW) (x : ℝ)
    (ha : (a : ℝ) / DW ≤ x) (hb : x ≤ (b : ℝ) / DW) : 0 ≤ peval F x := by
  unfold piece at h
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hab, h | h⟩ := h
  · have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
    have hab' : (0 : ℝ) < b - a := by rw [sub_pos]; exact_mod_cast hab
    rw [div_le_iff₀ hW'] at ha
    rw [le_div_iff₀ hW'] at hb
    set t : ℝ := (DW * x - a) / (b - a) with ht
    have t0 : 0 ≤ t := div_nonneg (by linarith) hab'.le
    have t1 : t ≤ 1 := by rw [ht, div_le_one hab']; linarith
    have h1 := checkT_sound keep _ h t t0 t1
    have e1 := peval_hsub a (b - a) DW hW'.ne' t F
    have ex : ((a : ℝ) + ((b - a : ℤ) : ℝ) * t) / DW = x := by
      rw [ht]; push_cast
      rw [mul_div_cancel₀ _ hab'.ne']
      field_simp
      ring
    rw [ex] at e1
    have h2 : 0 ≤ (DW : ℝ) ^ F.length * peval F x := by
      rw [← e1]; exact mul_nonneg hW'.le h1
    exact nonneg_of_mul_nonneg_right h2 (pow_pos hW' _)
  · exact checkOn_sound hW hab h x ha hb

/-- `F ≥ 0` on `[a / DW, b / DW]`, cut at the points `ps`. -/
def pieces (DW : ℤ) (F : List ℤ) : ℤ → List ℤ → ℤ → Bool
  | a, [], b => piece DW a b F
  | a, p :: ps, b => piece DW a p F && pieces DW F p ps b

lemma pieces_sound {DW : ℤ} {F : List ℤ} (hW : 0 < DW) : ∀ (a : ℤ) (ps : List ℤ) (b : ℤ),
    pieces DW F a ps b = true → ∀ x : ℝ, (a : ℝ) / DW ≤ x → x ≤ (b : ℝ) / DW → 0 ≤ peval F x
  | a, [], b, h, x, ha, hb => piece_sound h hW x ha hb
  | a, p :: ps, b, h, x, ha, hb => by
    rw [pieces, Bool.and_eq_true] at h
    rcases le_or_gt x ((p : ℝ) / DW) with hx | hx
    · exact piece_sound h.1 hW x ha hx
    · exact pieces_sound hW p ps b h.2 x hx.le hb

/-- `C ≥ D w_s` on window `s`, the window cut at the points `pts s`. -/
def posP (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (pts : List (List ℤ)) (c : Cert) : Bool :=
  allBelow (fun s => pieces DW (padd (cpoly d k e c) [-(c.D * c.wt s)]) (wa win s)
    (pts.getD s []) (wb win s)) k

lemma posP_sound {d k e : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {pts : List (List ℤ)} {c : Cert}
    (h : posP d k e DW win pts c = true) (hW : 0 < DW) {s : ℕ} (hs : s < k) (x : ℝ)
    (ha : (wa win s : ℝ) / DW ≤ x) (hb : x ≤ (wb win s : ℝ) / DW) :
    (c.D : ℝ) * c.wt s ≤ peval (cpoly d k e c) x := by
  have h1 := pieces_sound hW _ _ _ (of_allBelow h s hs) x ha hb
  rw [peval_padd] at h1
  simp only [peval, mul_zero, add_zero, Int.cast_neg, Int.cast_mul] at h1
  linarith

/-- All conditions on one certificate; the claim is `∑ w_s n_s < limit`. -/
def ccert3OK (d k e : ℕ) (n DW : ℤ) (win : List (ℤ × ℤ)) (c : C3Cert) : Bool :=
  decide (0 < c.base.D) && decide (c.base.c.length = k + 1) && cap3OK k c &&
    posP d k e DW win c.pts (flip3 c.base) &&
    decide (cageU3 d k e n c < c.base.limit * c.base.D)

/-- `cage_sum3` with the conditions checked by computation. -/
theorem cage_cert_sum3 {k : ℕ} (h : Excess G d k e) {DW : ℤ} {win : List (ℤ × ℤ)}
    (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : C3Cert,
        ccert3OK d k e (Fintype.card V) DW win c = true →
          ∑ s ∈ range k, c.base.wt s * (N s : ℤ) < c.base.limit := by
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  obtain ⟨N, total, H⟩ := cage_sum3 h W
  refine ⟨N, total, fun c hc => ?_⟩
  unfold ccert3OK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hD, hL⟩, hcap⟩, hpos⟩, hbound⟩ := hc
  have key := H c hcap fun s hs x ha hb => by
    have := posP_sound hpos hW hs x ha hb
    rwa [peval_flip3 d k e c.base hL] at this
  have lt : c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) < c.base.D * c.base.limit := by
    rw [mul_comm c.base.D c.base.limit]
    exact lt_of_le_of_lt key hbound
  exact lt_of_mul_lt_mul_left lt hD.le

/-- The windows, and two certificates with opposite weights that leave no integer. -/
def cell3OK (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : C3Cert) : Bool :=
  winOK d k e DW win && ccert3OK d k e ((moore d k : ℤ) + e) DW win c₁ &&
    ccert3OK d k e ((moore d k : ℤ) + e) DW win c₂ &&
    allBelow (fun s => decide (c₂.base.wt s = -c₁.base.wt s)) k &&
    decide (c₁.base.limit + c₂.base.limit ≤ 1)

/-- **Exclusion by a pair of certificates**: no connected `d`-regular graph of girth at least
`2k + 1` has `M(d, k) + e` vertices. -/
theorem no_excess_of_cert3 {k : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : C3Cert)
    (hc : cell3OK d k e DW win c₁ c₂ = true) : ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold cell3OK at hc
  rw [hn] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hw, h1⟩, h2⟩, hopp⟩, hlim⟩ := hc
  obtain ⟨N, -, H⟩ := cage_cert_sum3 h hw
  have b1 := H c₁ h1
  have b2 := H c₂ h2
  have neg : ∑ s ∈ range k, c₂.base.wt s * (N s : ℤ) =
      -∑ s ∈ range k, c₁.base.wt s * (N s : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [of_decide_eq_true (of_allBelow hopp s (mem_range.mp hs)), neg_mul]
  omega

/-- The windows, `k` weights in every certificate, and the box that the cuts give is `bx`. -/
def cuts3OK (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List C3Cert)
    (bx : List (ℤ × ℤ)) : Bool :=
  winOK d k e DW win && ((cs.map C3Cert.base).all fun c => c.w.length == k) &&
    decide (boxOf (cs.map C3Cert.base) k ((moore d k : ℤ) + e) = bx)

/-- **Exclusion by cuts and an enumeration**: each certificate gives `∑ w_s n_s < limit`, and every
integer point of the box `bx` with the right sum breaks one of these cuts. The enumeration is a
hypothesis, so that it can be split (`noPoint_split`). -/
theorem no_excess_of_cuts3 {k : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List C3Cert)
    (bx : List (ℤ × ℤ)) (hw : cuts3OK d k e DW win cs bx = true)
    (hc : ∀ c ∈ cs, ccert3OK d k e ((moore d k : ℤ) + e) DW win c = true)
    (hno : noPoint ((cs.map C3Cert.base).map fun c => (c.w, c.limit)) bx
      ((moore d k : ℤ) + e - 1) [] = true) : ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold cuts3OK at hw
  rw [hn] at hw hc hno
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hwin, hlen⟩, hbx⟩ := hw
  obtain ⟨N, total, H⟩ := cage_cert_sum3 h hwin
  refine cuts_exclude_box (cs.map C3Cert.base) N total ?_ hlen bx hbx hno
  intro c hc'
  obtain ⟨cc, hcc, rfl⟩ := List.mem_map.mp hc'
  exact H cc (hc cc hcc)

/-! ### From a proved bound to a larger one -/

/-- **A proved bound `n(d, 2k+1) ≥ M(d, k) + t` and the exclusion of the orders `M(d, k) + e`,
`t ≤ e < t'`, give `n(d, 2k+1) ≥ M(d, k) + t'`.** -/
theorem lower_of_prior (d k t t' N N' : ℕ) (ht' : t' ≤ moore d k) (hN : N = moore d k + t)
    (hN' : N' = moore d k + t') (prior : Cage.LowerBound d (2 * k + 1) N)
    (h : ∀ e, t ≤ e → e < t' → ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      Excess G d k e → False) : Cage.LowerBound d (2 * k + 1) N' := by
  intro m hm G hG
  by_cases s : m < N
  · exact prior m s G hG
  obtain ⟨hdeg, hgirth⟩ := hG
  classical
  have hreg : G.IsRegularOfDegree d := fun v => by
    rw [← ncard_neighborSet_eq_degree]; exact hdeg v
  have hg : ((2 * k : ℕ) : ℕ∞) < G.egirth := by
    rw [hgirth]; exact_mod_cast Nat.lt_succ_self (2 * k)
  have hM1 : 1 ≤ moore d k := by unfold moore; exact Nat.le_add_right 1 _
  have v : Fin m := ⟨0, by omega⟩
  refine h (m - moore d k) (by omega) (by omega) m G
    ⟨?_, hreg, hg, by rw [Fintype.card_fin]; omega⟩
  have : Nonempty (Fin m) := ⟨v⟩
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  have disj : Disjoint (ends G x k) (ends G y k) := by
    rw [Finset.disjoint_left]
    exact fun z hx hy =>
      hxy ((reachable_of_mem_ends hg hx).symm.trans (reachable_of_mem_ends hg hy))
  have := card_le_univ (ends G x k ∪ ends G y k)
  rw [card_union_of_disjoint disj, card_ends hreg hg, card_ends hreg hg, Fintype.card_fin] at this
  omega

/-- The same for odd `d`: only the even excesses matter. -/
theorem lower_of_prior_odd (d k t t' N N' : ℕ) (hodd : Odd d) (hk : 1 ≤ k)
    (ht' : t' ≤ moore d k) (hN : N = moore d k + t) (hN' : N' = moore d k + t')
    (prior : Cage.LowerBound d (2 * k + 1) N)
    (h : ∀ e, t ≤ e → e < t' → Even e → ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      Excess G d k e → False) : Cage.LowerBound d (2 * k + 1) N' := by
  refine lower_of_prior d k t t' N N' ht' hN hN' prior fun e h1 h2 m G _ hG => ?_
  rcases Nat.even_or_odd e with even | odd
  · exact h e h1 h2 even m G hG
  · have hm : Even (Fintype.card (Fin m)) := even_card_of_odd_regular hG.regular hodd
    rw [hG.card, Nat.even_add] at hm
    exact Nat.not_even_iff_odd.mpr odd (hm.mp (even_moore hodd hk))

end LeapsInBounds.Proofs.CageWindowThree
