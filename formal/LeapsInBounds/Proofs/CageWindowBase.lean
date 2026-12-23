module

public import LeapsInBounds.Proofs.CageWindowGraph
public import LeapsInBounds.Proofs.RegularWindowBase
import Mathlib.Tactic

/-!
# Regular graphs of odd girth and order `M(d, D) + e`: matrices, traces and the spectrum

`Excess G d D e`: `G` is connected and `d`-regular of girth at least `2D + 1` with `M(d, D) + e`
vertices.

`A` is the adjacency matrix, `F i = walkMat G ℝ i` counts the non-backtracking walks of length `i`
(`F i = wp ℝ d i (A)`), `J` is the all-ones matrix, `B = farMat G D` the 0/1 matrix of the pairs
that no walk of length at most `D` joins (row sums `e`), `G = F 0 + … + F D`, so that
`G(A) = J - B`; `T = B² - e`.

* `t0_cage`: `tr (F i) = 0` for `1 ≤ i ≤ 2D`; `s1_zero`: `tr (F i B) = 0` for `i ≤ D`.
* `s2 G D e i = tr (F i T)`: it is `0` for `i = 0`, never negative, at most `e n F i (d)`, and
  the sum over `i ≤ D` is at most `(e² - e) n`.
* `exists_spectrum_cage`: exactly one eigenvalue of `A` is `d`, all others `l` have `|G l| ≤ e`,
  and for every `i` the sums over these others of `F i`, `F i G`, `F i (G² - e)` are
  `tr (F i) - F i (d)`, `e F i (d) - tr (F i B)`, `tr (F i T) - (e² - e) F i (d)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageWindow

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d D e : ℕ}

/-! ### The matrix `B` -/

variable (G) in
/-- `B`: `1` where no non-backtracking walk of length at most `D` joins `x` and `y`. -/
noncomputable def farMat (D : ℕ) : Matrix V V ℝ := Matrix.of fun x y => (far G D x y : ℝ)

variable (G) in
/-- `T = B² - e`. -/
noncomputable def Tc (D e : ℕ) : Matrix V V ℝ := farMat G D * farMat G D - (e : ℝ) • 1

variable (G) in
/-- `tr (F i B)`. -/
noncomputable def s1 (D i : ℕ) : ℝ := (walkMat G ℝ i * farMat G D).trace

variable (G) in
/-- `tr (F i T)`. -/
noncomputable def s2 (D e i : ℕ) : ℝ := (walkMat G ℝ i * Tc G D e).trace

lemma farMat_nonneg (x y : V) : 0 ≤ farMat G D x y := by
  simp only [farMat, Matrix.of_apply]; positivity

lemma farMat_symm (x y : V) : farMat G D x y = farMat G D y x := by
  simp only [farMat, Matrix.of_apply, far_symm D x y]

lemma farMat_le_one (x y : V) : farMat G D x y ≤ 1 := by
  simp only [farMat, Matrix.of_apply]
  exact_mod_cast far_le_one (G := G) D x y

lemma farMat_sq (x y : V) : farMat G D x y * farMat G D x y = farMat G D x y := by
  simp only [farMat, Matrix.of_apply]
  have h1 := far_le_one (G := G) D x y
  have h2 : far G D x y = 0 ∨ far G D x y = 1 := by omega
  rcases h2 with h | h <;> simp [h]

lemma farMat_row (h : Excess G d D e) (x : V) : ∑ y, farMat G D x y = e := by
  simp only [farMat, Matrix.of_apply]
  exact_mod_cast h.sum_far x

/-- **`G(A) = J - B`**. -/
theorem aeval_Gpoly_cage (h : Excess G d D e) :
    aeval (G.adjMatrix ℝ) (Gpoly d D) = ones ℝ - farMat G D := by
  rw [Gpoly, map_sum]
  simp only [aeval_wp h.regular ℝ]
  ext x y
  simp only [Matrix.sum_apply, walkMat, Matrix.of_apply, Matrix.sub_apply, ones, farMat]
  rw [← Nat.cast_sum, ← mult_eq_sum_walkNum]
  have h1 := h.mult_add_far x y
  have h2 : ((mult (G := G) x D y : ℕ) : ℝ) + (far G D x y : ℝ) = 1 := by exact_mod_cast h1
  linarith

/-! ### Traces -/

/-- `tr (F 0) = n` and `tr (F i) = 0` for `1 ≤ i ≤ 2D`: no short closed walks. -/
lemma t0_cage (h : Excess G d D e) {i : ℕ} (hi : i ≤ 2 * D) :
    t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0 := by
  unfold t0
  simp only [Matrix.trace, Matrix.diag, walkMat, Matrix.of_apply]
  split_ifs with h0
  · subst h0
    simp [walkNum_zero]
  · exact sum_eq_zero fun x _ => by rw [walkNum_self h.girth h0 hi x, Nat.cast_zero]

/-- `tr (F i B) = 0` for `i ≤ D`: `F i` and `B` are never both non-zero. -/
lemma s1_zero {i : ℕ} (hi : i ≤ D) : s1 G D i = 0 := by
  unfold s1
  rw [tr_mul_eq]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  simp only [walkMat, farMat, Matrix.of_apply]
  rw [far_symm D y x]
  exact_mod_cast walkNum_mul_far hi x y

/-! ### `T` -/

lemma Tc_diag (h : Excess G d D e) (x : V) : Tc G D e x x = 0 := by
  have sq : ∀ z, farMat G D x z * farMat G D z x = farMat G D x z := fun z => by
    rw [farMat_symm z x, farMat_sq]
  simp only [Tc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.one_apply_eq, mul_one, sq, farMat_row h, sub_self]

lemma Tc_nonneg (h : Excess G d D e) (x y : V) : 0 ≤ Tc G D e x y := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [Tc_diag h]
  · simp only [Tc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [Matrix.one_apply_ne hxy, mul_zero, sub_zero]
    exact sum_nonneg fun z _ => mul_nonneg (farMat_nonneg x z) (farMat_nonneg z y)

lemma Tc_le (h : Excess G d D e) (x y : V) : Tc G D e x y ≤ e := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [Tc_diag h]; exact Nat.cast_nonneg e
  · simp only [Tc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [Matrix.one_apply_ne hxy, mul_zero, sub_zero, ← farMat_row h x]
    exact sum_le_sum fun z _ => mul_le_of_le_one_right (farMat_nonneg x z) (farMat_le_one z y)

lemma Tc_row (h : Excess G d D e) (x : V) : ∑ y, Tc G D e x y = (e : ℝ) ^ 2 - e := by
  simp only [Tc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    sum_sub_distrib, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, farMat_row h, ← sum_mul, Matrix.one_apply, sum_ite_eq, mem_univ, ite_true]
  ring

lemma Tc_symm (x y : V) : Tc G D e y x = Tc G D e x y := by
  have : (Tc G D e).IsSymm := by
    have hB : (farMat G D)ᵀ = farMat G D := by
      ext a b
      rw [Matrix.transpose_apply]
      exact farMat_symm b a
    unfold Matrix.IsSymm Tc
    rw [transpose_sub, transpose_mul, transpose_smul, transpose_one, hB]
  exact this.apply x y

/-- `tr (F 0 T) = tr (B²) - e n = 0`. -/
lemma s2_zero (h : Excess G d D e) : s2 G D e 0 = 0 := by
  unfold s2
  rw [tr_mul_eq]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  simp only [walkMat, Matrix.of_apply, walkNum_zero]
  split_ifs with hxy
  · subst hxy
    rw [Tc_diag h, mul_zero]
  · simp

lemma s2_nonneg (h : Excess G d D e) (i : ℕ) : 0 ≤ s2 G D e i :=
  tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => Tc_nonneg h x y

/-- The row sums of `F i` are `F i (d)`. -/
lemma walk_row (hreg : G.IsRegularOfDegree d) (i : ℕ) (x : V) :
    ∑ y, walkMat G ℝ i x y = Fd d i := by
  have h1 := congrFun (congrFun (walk_ones hreg i) x) x
  simpa [Matrix.mul_apply, ones] using h1

/-- `tr (F i T) ≤ e n F i (d)`, as the entries of `T` are at most `e`. -/
lemma s2_le (h : Excess G d D e) (i : ℕ) :
    s2 G D e i ≤ (e : ℝ) * Fintype.card V * Fd d i := by
  unfold s2
  rw [tr_mul_eq]
  have e2 : ∀ x, ∑ y, walkMat G ℝ i x y * Tc G D e y x ≤ Fd d i * e := by
    intro x
    rw [← walk_row h.regular i x, sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Tc_le h y x) (walk_nonneg i x y)
  refine (sum_le_sum fun x _ => e2 x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- `∑_{i ≤ D} tr (F i T) ≤ (e² - e) n`, as `F 0 + … + F D` is a 0/1 matrix. -/
lemma sum_s2_le (h : Excess G d D e) :
    ∑ i ∈ range (D + 1), s2 G D e i ≤ ((e : ℝ) ^ 2 - e) * Fintype.card V := by
  have e1 : ∑ i ∈ range (D + 1), s2 G D e i =
      ∑ x, ∑ y, (mult (G := G) x D y : ℝ) * Tc G D e y x := by
    simp only [s2, tr_mul_eq]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, mult_eq_sum_walkNum]
    simp only [walkMat, Matrix.of_apply, Nat.cast_sum]
  rw [e1]
  have e2 : ∀ x, ∑ y, (mult (G := G) x D y : ℝ) * Tc G D e y x ≤ (e : ℝ) ^ 2 - e := by
    intro x
    rw [← Tc_row h x]
    refine sum_le_sum fun y _ => ?_
    rw [Tc_symm x y]
    exact mul_le_of_le_one_left (Tc_nonneg h x y) (by exact_mod_cast mult_le_one h.girth x y)
  refine (sum_le_sum fun x _ => e2 x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ### Traces of `F i (J - B)^j` -/

lemma products_cage (h : Excess G d D e) :
    (ones ℝ : Matrix V V ℝ) * ones ℝ = (Fintype.card V : ℝ) • ones ℝ ∧
      farMat G D * ones ℝ = (e : ℝ) • ones ℝ ∧
      ones ℝ * farMat G D = (e : ℝ) • (ones ℝ : Matrix V V ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x y; simp [Matrix.mul_apply, ones]
  · ext x y
    simp only [Matrix.mul_apply, ones, Matrix.of_apply, mul_one, farMat_row h, Matrix.smul_apply,
      smul_eq_mul]
  · ext x y
    simp only [Matrix.mul_apply, ones, Matrix.of_apply, one_mul, farMat_symm _ y, farMat_row h,
      Matrix.smul_apply, smul_eq_mul, mul_one]

/-- The traces of `F i (J - B)^j` for `j = 1, 2`. -/
lemma traces_cage (h : Excess G d D e) (i : ℕ) :
    (walkMat G ℝ i * (ones ℝ - farMat G D) ^ 1).trace =
      Fintype.card V * Fd d i - s1 G D i ∧
    (walkMat G ℝ i * (ones ℝ - farMat G D) ^ 2).trace =
      ((Fintype.card V : ℝ) - 2 * e) * Fintype.card V * Fd d i + s2 G D e i + e * t0 G i := by
  obtain ⟨JJ, BJ, JB⟩ := products_cage h
  set B := farMat G D with hB
  set J : Matrix V V ℝ := ones ℝ with hJ
  have trF : (walkMat G ℝ i * J).trace = Fintype.card V * Fd d i := by
    rw [hJ, walk_ones h.regular, trace_smul, tr_J, smul_eq_mul, mul_comm]
  have N2 : (J - B) * (J - B) = ((Fintype.card V : ℝ) - 2 * e) • J + B * B := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, JJ, JB, BJ]
    module
  have BB : B * B = Tc G D e + (e : ℝ) • 1 := by rw [Tc, sub_add_cancel]
  refine ⟨?_, ?_⟩
  · rw [pow_one, Matrix.mul_sub, trace_sub, trF]; rfl
  · rw [pow_two, N2, BB, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, Matrix.mul_smul,
      Matrix.mul_smul, trace_smul, trace_smul, trF, Matrix.mul_one]
    simp only [smul_eq_mul, s2, t0]
    ring

/-! ### The spectrum -/

/-- The eigenvalues other than `d` belong to eigenvectors with sum `0`, on which `-B` acts as
`G(A)`; as the row sums of `B` are `e`, `|G| ≤ e` there. -/
lemma abs_Gpoly_le_cage (h : Excess G d D e) (hA : (G.adjMatrix ℝ).IsHermitian) (k : V)
    (hk : hA.eigenvalues k ≠ d) : |(Gpoly d D).eval (hA.eigenvalues k)| ≤ e := by
  set A := G.adjMatrix ℝ with hAdef
  set l := hA.eigenvalues k with hl
  set v : V → ℝ := ⇑(hA.eigenvectorBasis k) with hv
  have eig : A *ᵥ v = l • v := hA.mulVec_eigenvectorBasis k
  have sum0 : ∑ x, v x = 0 := sum_eq_zero_of_eigen h.regular eig hk
  have Jv : (ones ℝ : Matrix V V ℝ) *ᵥ v = 0 := by
    ext x
    simp [Matrix.mulVec, dotProduct, ones, sum0]
  have Bv : farMat G D *ᵥ v = (-(Gpoly d D).eval l) • v := by
    have e1 := aeval_mulVec_eigen eig (Gpoly d D)
    rw [hAdef, aeval_Gpoly_cage h, sub_mulVec, Jv, zero_sub] at e1
    rw [neg_smul, ← e1, neg_neg]
  have ne : ∃ x, v x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hA.eigenvectorBasis.orthonormal.ne_zero k (by ext x; simpa [hv] using hc x)
  obtain ⟨x1, hx1⟩ := ne
  obtain ⟨x0, -, hmax⟩ := exists_max_image univ (fun x => |v x|) ⟨x1, mem_univ _⟩
  have pos : 0 < |v x0| := lt_of_lt_of_le (abs_pos.mpr hx1) (hmax x1 (mem_univ _))
  have bound : |(Gpoly d D).eval l| * |v x0| ≤ e * |v x0| := by
    have e1 := congrFun Bv x0
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e1
    rw [← abs_neg ((Gpoly d D).eval l), ← abs_mul, ← e1, ← farMat_row h x0, sum_mul]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (farMat_nonneg x0 y)]
    exact mul_le_mul_of_nonneg_left (hmax y (mem_univ _)) (farMat_nonneg x0 y)
  exact le_of_mul_le_mul_right bound pos

/-- **The spectrum and the sums.** -/
theorem exists_spectrum_cage (h : Excess G d D e) : ∃ (l : V → ℝ) (i0 : V),
    (∀ k, k ≠ i0 → |(Gpoly d D).eval (l k)| ≤ e) ∧
    ∀ i : ℕ,
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) = t0 G i - Fd d i ∧
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) =
        e * Fd d i - s1 G D i ∧
      ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * ((Gpoly d D).eval (l k) ^ 2 - e) =
        s2 G D e i - ((e : ℝ) ^ 2 - e) * Fd d i := by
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
  have s0 := S 0
  have s1' := S 1
  have s2' := S 2
  simp only [pow_zero, mul_one] at s0
  simp only [pow_one] at s1'
  rw [pow_one] at T1
  rw [T1, ← hn] at s1'
  rw [T2, ← hn] at s2'
  refine ⟨s0, ?_, ?_⟩
  · rw [s1']; ring
  · have split : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * ((Gpoly d D).eval (l k) ^ 2 - e) =
        ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) * (Gpoly d D).eval (l k) ^ 2 -
          e * ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    have s0' : ∑ k ∈ univ.erase i0, (wp ℝ d i).eval (l k) = t0 G i - Fd d i := s0
    rw [split, s2', s0']
    ring

end LeapsInBounds.Proofs.CageWindow
