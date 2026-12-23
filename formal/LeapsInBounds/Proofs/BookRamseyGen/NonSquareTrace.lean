module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.Tactic

@[expose] public section

/-!
# Rational non-square trace cancellation

Orthonormal eigen-data of a real symmetric matrix (`EigData`, `eigData_mult`: multiplicities are root multiplicities
of the characteristic polynomial), the trace through it (`trace_eq`), Parseval and Bessel (`parseval`, `bessel`), and
the cancellation: a rational polynomial has the same root multiplicity at `√θ` and `-√θ` for a rational non-square
`θ` (`rootMult_neg`), so the eigenvalues `±√θ` of a rational symmetric matrix come in pairs of trace 0.

-/

namespace LeapsInBounds.Proofs.BookRamseyGen.NonSquareTrace

open Matrix Finset Polynomial

variable {N : ℕ}

/-- Orthonormal eigen-data of a real symmetric matrix `M`: columns `φ j`, eigenvalues `lam j`. -/
structure EigData (M : Matrix (Fin N) (Fin N) ℝ) where
  φ : Fin N → Fin N → ℝ
  lam : Fin N → ℝ
  eig : ∀ j, M *ᵥ φ j = lam j • φ j
  orth : ∀ j l, φ j ⬝ᵥ φ l = if j = l then 1 else 0
  comp : ∀ i i', ∑ j, φ j i * φ j i' = if i = i' then 1 else 0

theorem eigData_exists (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsSymm) : Nonempty (EigData M) := by
  have hH : M.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.eq
  let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
  refine ⟨⟨fun j => ⇑(hH.eigenvectorBasis j), hH.eigenvalues, fun j => hH.mulVec_eigenvectorBasis j, ?_, ?_⟩⟩
  · intro j l
    have := congrFun (congrFun h1 j) l
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    simp only [dotProduct]
    rw [← this]
    rfl
  · intro i i'
    have := congrFun (congrFun h2 i) i'
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    rw [← this]
    rfl

/-- The eigen-data of `eigData_exists`, with the multiplicities: `#{j : λ_j = r}` is the multiplicity of `r` as a
root of the characteristic polynomial. -/
theorem eigData_mult (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.IsSymm) :
    ∃ E : EigData M, ∀ r, ((univ.filter (fun j => E.lam j = r)).card : ℕ) = M.charpoly.rootMultiplicity r := by
  have hH : M.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.eq
  let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
  refine ⟨⟨fun j => ⇑(hH.eigenvectorBasis j), hH.eigenvalues, fun j => hH.mulVec_eigenvectorBasis j, ?_, ?_⟩, ?_⟩
  · intro j l
    have := congrFun (congrFun h1 j) l
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    simp only [dotProduct]
    rw [← this]
    rfl
  · intro i i'
    have := congrFun (congrFun h2 i) i'
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    rw [← this]
    rfl
  · intro r
    classical
    rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues, Multiset.count_map]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr (fun j _ => eq_comm)

/-- Trace through eigen-data: if `B φ_j = q_j φ_j` for all `j`, then `tr B = Σ q_j`. -/
theorem trace_eq {M : Matrix (Fin N) (Fin N) ℝ} (E : EigData M) (B : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ)
    (hB : ∀ j, B *ᵥ E.φ j = q j • E.φ j) : B.trace = ∑ j, q j := by
  have key : ∀ i, B i i = ∑ j, E.φ j i * (B *ᵥ E.φ j) i := by
    intro i
    have : ∀ j, (B *ᵥ E.φ j) i = ∑ i', B i i' * E.φ j i' := fun j => rfl
    simp only [this, mul_sum]
    rw [sum_comm]
    have : ∀ i', ∑ j, E.φ j i * (B i i' * E.φ j i') = B i i' * (if i = i' then 1 else 0) := by
      intro i'; rw [← E.comp i i', mul_sum]; exact sum_congr rfl (fun j _ => by ring)
    simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  unfold Matrix.trace Matrix.diag
  simp only [key, hB, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  have := E.orth j j
  simp only [ite_true, dotProduct] at this
  calc ∑ i, E.φ j i * (q j * E.φ j i) = q j * ∑ i, E.φ j i * E.φ j i := by rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
    _ = q j := by rw [this, mul_one]



/-- `X^2 - θ` is the minimal polynomial over `ℚ` of a real square root of a non-square `θ`. -/
theorem minpoly_sqrt (θ : ℚ) (hθ : ¬ IsSquare θ) (r : ℝ) (hr : r ^ 2 = θ) :
    minpoly ℚ r = X ^ 2 - C θ := by
  have irr : Irreducible (X ^ 2 - C θ : ℚ[X]) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two (fun x hx => hθ ⟨x, by rw [← hx]; ring⟩)
  have mon : (X ^ 2 - C θ : ℚ[X]).Monic := by
    apply Polynomial.monic_X_pow_sub_C; norm_num
  have root : aeval r (X ^ 2 - C θ : ℚ[X]) = 0 := by simp [hr]
  exact (minpoly.eq_of_irreducible_of_monic irr root mon).symm

theorem map_factor (θ : ℚ) (r : ℝ) (hr : r ^ 2 = θ) :
    (X ^ 2 - C θ : ℚ[X]).map (algebraMap ℚ ℝ) = (X - C r) * (X - C (-r)) := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have : (algebraMap ℚ ℝ) θ = r ^ 2 := by rw [hr]; simp
  rw [this, C_neg, C_pow]
  ring

theorem dvd_pow_of_le (q : ℚ[X]) (hq : q ≠ 0) (θ : ℚ) (hθ : ¬ IsSquare θ) (r : ℝ) (hr : r ^ 2 = θ) :
    ∀ i, i ≤ rootMultiplicity r (q.map (algebraMap ℚ ℝ)) → (X ^ 2 - C θ) ^ i ∣ q := by
  have r0 : r ≠ 0 := by
    rintro rfl
    apply hθ; refine ⟨0, ?_⟩
    have : ((θ : ℚ) : ℝ) = 0 := by rw [← hr]; ring
    simpa using this
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    obtain ⟨s, hs⟩ := ih (by omega)
    have hmap : q.map (algebraMap ℚ ℝ) = ((X - C r) ^ i * (X - C (-r)) ^ i) * s.map (algebraMap ℚ ℝ) := by
      rw [hs, Polynomial.map_mul, Polynomial.map_pow, map_factor θ r hr, mul_pow]
    have ne : ((X - C r) ^ i * (X - C (-r)) ^ i) * s.map (algebraMap ℚ ℝ) ≠ 0 := by
      rw [← hmap]; exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hq
    have ne1 : (X - C r) ^ i * (X - C (-r)) ^ i ≠ 0 := left_ne_zero_of_mul ne
    rw [hmap, rootMultiplicity_mul ne, rootMultiplicity_mul ne1, rootMultiplicity_X_sub_C_pow] at hi
    have z : rootMultiplicity r ((X - C (-r)) ^ i) = 0 := by
      apply rootMultiplicity_eq_zero
      simp only [IsRoot, eval_pow, eval_sub, eval_X, eval_C, sub_neg_eq_add]
      apply pow_ne_zero
      intro h2; apply r0; linarith
    rw [z] at hi
    have root : (s.map (algebraMap ℚ ℝ)).IsRoot r := by
      by_contra hn
      rw [rootMultiplicity_eq_zero hn] at hi
      omega
    have ae : aeval r s = 0 := by rw [aeval_def, ← eval_map]; exact root
    have dv := minpoly.dvd ℚ r ae
    rw [minpoly_sqrt θ hθ r hr] at dv
    obtain ⟨u, hu⟩ := dv
    exact ⟨u, by rw [hs, hu, pow_succ]; ring⟩

/-- A rational polynomial has the same multiplicity at `√θ` and `-√θ`. -/
theorem rootMult_neg (q : ℚ[X]) (θ : ℚ) (hθ : ¬ IsSquare θ) (r : ℝ) (hr : r ^ 2 = θ) :
    rootMultiplicity r (q.map (algebraMap ℚ ℝ)) = rootMultiplicity (-r) (q.map (algebraMap ℚ ℝ)) := by
  by_cases hq : q = 0
  · subst hq; simp
  have qm : q.map (algebraMap ℚ ℝ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hq
  have one_dir : ∀ s : ℝ, s ^ 2 = θ →
      rootMultiplicity s (q.map (algebraMap ℚ ℝ)) ≤ rootMultiplicity (-s) (q.map (algebraMap ℚ ℝ)) := by
    intro s hs
    obtain ⟨u, hu⟩ := dvd_pow_of_le q hq θ hθ s hs _ le_rfl
    set m := rootMultiplicity s (q.map (algebraMap ℚ ℝ))
    rw [le_rootMultiplicity_iff qm]
    refine ⟨(X - C s) ^ m * u.map (algebraMap ℚ ℝ), ?_⟩
    rw [hu, Polynomial.map_mul, Polynomial.map_pow, map_factor θ s hs, mul_pow]
    ring
  exact le_antisymm (one_dir r hr) (by have := one_dir (-r) (by rw [neg_sq]; exact hr); rwa [neg_neg] at this)


/-- Parseval through eigen-data: `w ⬝ w = Σ_l (φ_l ⬝ w)^2`. -/
theorem parseval {M : Matrix (Fin N) (Fin N) ℝ} (E : EigData M) (w : Fin N → ℝ) :
    w ⬝ᵥ w = ∑ l, (E.φ l ⬝ᵥ w) ^ 2 := by
  have : ∀ l, (E.φ l ⬝ᵥ w) ^ 2 = ∑ i, ∑ i', w i * w i' * (E.φ l i * E.φ l i') := by
    intro l
    simp only [dotProduct, pow_two, sum_mul, mul_sum]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun i' _ => by ring))
  simp only [this]
  rw [sum_comm]
  simp only [dotProduct]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  simp only [← mul_sum, E.comp i, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

/-- Bessel: for vectors with `w_s ⬝ w_t = 2 [s = t]` and a unit vector `x`, `Σ_s (x ⬝ w_s)^2 ≤ 2`. -/
theorem bessel {jj : ℕ} (w : Fin jj → Fin N → ℝ) (hwo : ∀ s t, w s ⬝ᵥ w t = if s = t then 2 else 0)
    (x : Fin N → ℝ) (hx : x ⬝ᵥ x = 1) : ∑ s, (x ⬝ᵥ w s) ^ 2 ≤ 2 := by
  set y : Fin N → ℝ := ∑ s, ((x ⬝ᵥ w s) / 2) • w s
  have xy : x ⬝ᵥ y = ∑ s, (x ⬝ᵥ w s) ^ 2 / 2 := by
    simp only [y, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact sum_congr rfl (fun s _ => by ring)
  have yy : y ⬝ᵥ y = ∑ s, (x ⬝ᵥ w s) ^ 2 / 2 := by
    simp only [y, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hwo]
    apply sum_congr rfl; intro s _
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have nn : 0 ≤ (x - y) ⬝ᵥ (x - y) := by
    simp only [dotProduct]; exact sum_nonneg (fun i _ => mul_self_nonneg _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hx, xy, dotProduct_comm y x, xy, yy] at nn
  have : ∑ s, (x ⬝ᵥ w s) ^ 2 / 2 = (∑ s, (x ⬝ᵥ w s) ^ 2) / 2 := by rw [sum_div]
  linarith

end LeapsInBounds.Proofs.BookRamseyGen.NonSquareTrace
