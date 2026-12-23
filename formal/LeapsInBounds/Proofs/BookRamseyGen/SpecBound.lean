module

public import LeapsInBounds.Proofs.BookRamseyGen.NonSquareTrace

/-!
# A trace bound from two non-square eigenvalue classes

Let `M` be a rational symmetric matrix and `Q, P₁, P₂, P₃` rational symmetric matrices with `Q + P₁ + P₂ + P₃ = 1`,
`P₁, P₂, P₃` idempotent, `Q M = 0`, and `P_i M² = θ_i P_i` for two distinct positive non-squares `θ₁, θ₂`. Then
(`spec_bound`)

  `(tr M)^2 ≤ tr P₃ · (tr M^2 - θ₁ tr P₁ - θ₂ tr P₂)`.

Proof, over an orthonormal eigenbasis `φ_j` of `M` (eigenvalues `λ_j`): `φ_jᵀ P_i φ_j ∈ [0, 1]` and their sum is
`tr P_i`. The vector `P_i φ_j` is zero unless `λ_j^2 = θ_i`, so at least `tr P_i` eigenvalues have `λ^2 = θ_i`, and
their sum is zero: `±√θ_i` have the same multiplicity (`rootMult_neg`). An eigenvector with `λ ≠ 0` and
`λ^2 ≠ θ₁, θ₂` has `Q φ = P₁ φ = P₂ φ = 0`, so `P₃ φ = φ`: there are at most `tr P₃` of them. Their eigenvalues sum
to `tr M` and their squares to at most `tr M^2 - θ₁ tr P₁ - θ₂ tr P₂`; Cauchy–Schwarz gives the bound.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Matrix Finset Polynomial LeapsInBounds.Proofs.BookRamseyGen.NonSquareTrace

variable {N : ℕ}

/-- `Σ_j φ_jᵀ B φ_j = tr B` for an orthonormal eigenbasis. -/
theorem sum_quad {M : Matrix (Fin N) (Fin N) ℝ} (E : EigData M) (B : Matrix (Fin N) (Fin N) ℝ) :
    ∑ j, E.φ j ⬝ᵥ (B *ᵥ E.φ j) = B.trace := by
  simp only [dotProduct, mulVec, mul_sum, Matrix.trace, Matrix.diag]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  have : ∀ k, ∑ j, E.φ j i * (B i k * E.φ j k) = B i k * (if i = k then 1 else 0) := by
    intro k; rw [← E.comp i k, mul_sum]; exact sum_congr rfl (fun j _ => by ring)
  simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

theorem dot_self_nonneg (x : Fin N → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact sum_nonneg (fun i _ => mul_self_nonneg _)

/-- For a symmetric idempotent `P`, `xᵀ P x = |P x|^2`. -/
theorem quad_proj (P : Matrix (Fin N) (Fin N) ℝ) (hs : P.IsSymm) (hi : P * P = P) (x : Fin N → ℝ) :
    x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  conv_lhs => rw [← hi, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hs.eq]

theorem quad_proj_le (P : Matrix (Fin N) (Fin N) ℝ) (hs : P.IsSymm) (hi : P * P = P) (x : Fin N → ℝ) :
    0 ≤ x ⬝ᵥ (P *ᵥ x) ∧ x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ x := by
  have hs' : (1 - P).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_sub, transpose_one, hs.eq]
  have hi' : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hi, one_mul, mul_one, one_mul]; abel
  have a := quad_proj P hs hi x
  have b := quad_proj (1 - P) hs' hi' x
  rw [sub_mulVec, one_mulVec, dotProduct_sub] at b
  have c1 := dot_self_nonneg (P *ᵥ x)
  have c2 := dot_self_nonneg ((1 - P) *ᵥ x)
  rw [sub_mulVec, one_mulVec] at c2
  constructor <;> linarith

/-- A vector `v` with `c • v = 0`, `c ≠ 0`, is zero. -/
theorem vec_zero_of_smul {c : ℝ} (hc : c ≠ 0) {v : Fin N → ℝ} (h : c • v = 0) : v = 0 := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact absurd h1 hc
  · exact h1

section Real

variable {M Q P₁ P₂ P₃ : Matrix (Fin N) (Fin N) ℝ} {θ₁ θ₂ : ℝ}

/-- `P φ = 0` for an eigenvector `φ` of `M` with `λ^2 ≠ θ` if `P M^2 = θ P`. -/
theorem proj_zero (E : EigData M) {P : Matrix (Fin N) (Fin N) ℝ} {θ : ℝ} (h : P * (M * M) = θ • P) (j : Fin N)
    (hj : E.lam j ^ 2 ≠ θ) : P *ᵥ E.φ j = 0 := by
  have e : (P * (M * M)) *ᵥ E.φ j = (θ • P) *ᵥ E.φ j := by rw [h]
  have m2 : (M * M) *ᵥ E.φ j = (E.lam j * E.lam j) • E.φ j := by
    rw [← mulVec_mulVec, E.eig, mulVec_smul, E.eig, smul_smul]
  rw [← mulVec_mulVec, m2, mulVec_smul, smul_mulVec] at e
  have : (E.lam j * E.lam j - θ) • (P *ᵥ E.φ j) = 0 := by rw [sub_smul, e, sub_self]
  exact vec_zero_of_smul (by intro h0; apply hj; rw [pow_two]; linarith) this

theorem spec_bound_R (E : EigData M) (hs1 : P₁.IsSymm) (hs2 : P₂.IsSymm) (hs3 : P₃.IsSymm) (hi1 : P₁ * P₁ = P₁)
    (hi2 : P₂ * P₂ = P₂) (hi3 : P₃ * P₃ = P₃) (hsum : Q + P₁ + P₂ + P₃ = 1) (hQM : Q * M = 0)
    (h1 : P₁ * (M * M) = θ₁ • P₁) (h2 : P₂ * (M * M) = θ₂ • P₂) (hθ : θ₁ ≠ θ₂) (pos1 : 0 < θ₁) (pos2 : 0 < θ₂)
    (pm1 : ∑ j, (if E.lam j ^ 2 = θ₁ then E.lam j else 0) = 0)
    (pm2 : ∑ j, (if E.lam j ^ 2 = θ₂ then E.lam j else 0) = 0) :
    M.trace ^ 2 ≤ P₃.trace * ((M * M).trace - θ₁ * P₁.trace - θ₂ * P₂.trace) := by
  classical
  set l := E.lam
  let Rj : Fin N → Prop := fun j => l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂
  let iA : Fin N → ℝ := fun j => if l j ^ 2 = θ₁ then 1 else 0
  let iB : Fin N → ℝ := fun j => if l j ^ 2 = θ₂ then 1 else 0
  let iR : Fin N → ℝ := fun j => if Rj j then 1 else 0
  have unit : ∀ j, E.φ j ⬝ᵥ E.φ j = 1 := fun j => by simpa using E.orth j j
  -- the counts
  have cA : P₁.trace ≤ ∑ j, iA j := by
    rw [← sum_quad E P₁]
    apply sum_le_sum; intro j _
    simp only [iA]
    split_ifs with hj
    · have := (quad_proj_le P₁ hs1 hi1 (E.φ j)).2; rw [unit] at this; exact this
    · rw [proj_zero E h1 j hj, dotProduct_zero]
  have cB : P₂.trace ≤ ∑ j, iB j := by
    rw [← sum_quad E P₂]
    apply sum_le_sum; intro j _
    simp only [iB]
    split_ifs with hj
    · have := (quad_proj_le P₂ hs2 hi2 (E.φ j)).2; rw [unit] at this; exact this
    · rw [proj_zero E h2 j hj, dotProduct_zero]
  have cR : ∑ j, iR j ≤ P₃.trace := by
    rw [← sum_quad E P₃]
    apply sum_le_sum; intro j _
    simp only [iR]
    split_ifs with hj
    · obtain ⟨n0, n1, n2⟩ := hj
      have q0 : Q *ᵥ E.φ j = 0 := by
        have e := congrArg (fun A => A *ᵥ E.φ j) hQM
        simp only [zero_mulVec] at e
        rw [← mulVec_mulVec, E.eig, mulVec_smul] at e
        exact vec_zero_of_smul n0 e
      have e := congrArg (fun A => A *ᵥ E.φ j) hsum
      simp only [add_mulVec, one_mulVec, q0, proj_zero E h1 j n1, proj_zero E h2 j n2, zero_add] at e
      rw [e, unit]
    · exact (quad_proj_le P₃ hs3 hi3 (E.φ j)).1
  -- the traces
  have t1 : M.trace = ∑ j, l j := trace_eq E M l E.eig
  have t2 : (M * M).trace = ∑ j, l j ^ 2 := by
    apply trace_eq E (M * M) (fun j => l j ^ 2)
    intro j
    rw [← mulVec_mulVec, E.eig, mulVec_smul, E.eig, smul_smul, pow_two]
  have dec1 : ∀ j, l j = (if l j ^ 2 = θ₁ then l j else 0) + (if l j ^ 2 = θ₂ then l j else 0) + iR j * l j := by
    intro j
    simp only [iR, Rj]
    by_cases a : l j ^ 2 = θ₁
    · have b : ¬ l j ^ 2 = θ₂ := fun b => hθ (a.symm.trans b)
      have : ¬ (l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂) := fun h => h.2.1 a
      simp only [eq_true a, eq_false b, eq_false this, ite_true, ite_false]; ring
    · by_cases b : l j ^ 2 = θ₂
      · have : ¬ (l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂) := fun h => h.2.2 b
        simp only [eq_false a, eq_true b, eq_false this, ite_true, ite_false]; ring
      · by_cases z : l j = 0
        · have : ¬ (l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂) := fun h => h.1 z
          rw [z]; simp [pos1.ne, pos2.ne]
        · have : l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂ := ⟨z, a, b⟩
          simp only [eq_false a, eq_false b, eq_true this, ite_true, ite_false]; ring
  have dec2 : ∀ j, l j ^ 2 = θ₁ * iA j + θ₂ * iB j + iR j * l j ^ 2 := by
    intro j
    simp only [iA, iB, iR, Rj]
    by_cases a : l j ^ 2 = θ₁
    · have b : ¬ l j ^ 2 = θ₂ := fun b => hθ (a.symm.trans b)
      have : ¬ (l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂) := fun h => h.2.1 a
      simp only [eq_true a, eq_false b, eq_false this, ite_true, ite_false]; rw [a]; ring
    · by_cases b : l j ^ 2 = θ₂
      · have : ¬ (l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂) := fun h => h.2.2 b
        simp only [eq_false a, eq_true b, eq_false this, ite_true, ite_false]; rw [b]; ring
      · by_cases z : l j = 0
        · have : ¬ (l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂) := fun h => h.1 z
          rw [z]; simp [pos1.ne, pos2.ne]
        · have : l j ≠ 0 ∧ l j ^ 2 ≠ θ₁ ∧ l j ^ 2 ≠ θ₂ := ⟨z, a, b⟩
          simp only [eq_false a, eq_false b, eq_true this, ite_true, ite_false]; ring
  have sR1 : ∑ j, iR j * l j = M.trace := by
    rw [t1, sum_congr rfl (fun j _ => dec1 j), sum_add_distrib, sum_add_distrib, pm1, pm2]; ring
  have sR2 : ∑ j, iR j * l j ^ 2 = (M * M).trace - θ₁ * ∑ j, iA j - θ₂ * ∑ j, iB j := by
    rw [t2, sum_congr rfl (fun j _ => dec2 j), sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
  -- Cauchy–Schwarz
  have cs := sum_mul_sq_le_sq_mul_sq univ iR (fun j => iR j * l j)
  have e1 : ∀ j, iR j * (iR j * l j) = iR j * l j := by intro j; simp only [iR]; split_ifs <;> simp
  have e2 : ∀ j, iR j ^ 2 = iR j := by intro j; simp only [iR]; split_ifs <;> simp
  have e3 : ∀ j, (iR j * l j) ^ 2 = iR j * l j ^ 2 := by intro j; simp only [iR]; split_ifs <;> simp
  simp only [e1, e2, e3] at cs
  rw [sR1] at cs
  have nR0 : 0 ≤ ∑ j, iR j := sum_nonneg (fun j _ => by simp only [iR]; split_ifs <;> norm_num)
  have S0 : 0 ≤ ∑ j, iR j * l j ^ 2 :=
    sum_nonneg (fun j _ => mul_nonneg (by simp only [iR]; split_ifs <;> norm_num) (sq_nonneg _))
  have hb : ∑ j, iR j * l j ^ 2 ≤ (M * M).trace - θ₁ * P₁.trace - θ₂ * P₂.trace := by
    rw [sR2]; nlinarith
  calc M.trace ^ 2 ≤ (∑ j, iR j) * ∑ j, iR j * l j ^ 2 := cs
    _ ≤ P₃.trace * ∑ j, iR j * l j ^ 2 := mul_le_mul_of_nonneg_right cR S0
    _ ≤ P₃.trace * ((M * M).trace - θ₁ * P₁.trace - θ₂ * P₂.trace) :=
        mul_le_mul_of_nonneg_left hb (le_trans nR0 cR)

end Real

/-- For a rational symmetric matrix, the eigenvalues `λ` with `λ^2 = θ` (a positive non-square) sum to zero. -/
theorem pm_sum_zero (Mq : Matrix (Fin N) (Fin N) ℚ) (E : EigData (Mq.map (Rat.castHom ℝ)))
    (hE : ∀ r, ((univ.filter (fun j => E.lam j = r)).card : ℕ) = (Mq.map (Rat.castHom ℝ)).charpoly.rootMultiplicity r)
    (θ : ℚ) (hθ : ¬ IsSquare θ) (pos : 0 < θ) :
    ∑ j, (if E.lam j ^ 2 = (θ : ℝ) then E.lam j else 0) = 0 := by
  classical
  set r : ℝ := Real.sqrt θ
  have hr : r ^ 2 = (θ : ℝ) := Real.sq_sqrt (by exact_mod_cast pos.le)
  have rpos : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have n1 : ¬ r = -r := by intro h; linarith
  have n2 : ¬ -r = r := by intro h; linarith
  have split : ∀ j, (if E.lam j ^ 2 = (θ : ℝ) then E.lam j else 0) =
      r * (if E.lam j = r then 1 else 0) - r * (if E.lam j = -r then 1 else 0) := by
    intro j
    by_cases a : E.lam j = r
    · have b : ¬ E.lam j = -r := by intro b; linarith
      simp [a, hr, n1]
    · by_cases b : E.lam j = -r
      · simp [b, hr, n2]
      · have c : ¬ E.lam j ^ 2 = (θ : ℝ) := by
          intro c
          have : (E.lam j - r) * (E.lam j + r) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h | h
          · exact a (by linarith)
          · exact b (by linarith)
        simp [a, b, c]
  have mult := rootMult_neg Mq.charpoly θ hθ r hr
  have cm : (Mq.map (Rat.castHom ℝ)).charpoly = Mq.charpoly.map (algebraMap ℚ ℝ) := by
    rw [Matrix.charpoly_map]; rfl
  have e1 := hE r
  have e2 := hE (-r)
  rw [cm] at e1 e2
  simp only [split, sum_sub_distrib, ← mul_sum, sum_boole]
  rw [e1, e2, mult]
  ring

/-- **The trace bound.** -/
theorem spec_bound (M Q P₁ P₂ P₃ : Matrix (Fin N) (Fin N) ℚ) (θ₁ θ₂ : ℚ) (hθ1 : ¬ IsSquare θ₁) (hθ2 : ¬ IsSquare θ₂)
    (hθ : θ₁ ≠ θ₂) (pos1 : 0 < θ₁) (pos2 : 0 < θ₂) (hM : M.IsSymm) (hs1 : P₁.IsSymm) (hs2 : P₂.IsSymm)
    (hs3 : P₃.IsSymm) (hi1 : P₁ * P₁ = P₁) (hi2 : P₂ * P₂ = P₂) (hi3 : P₃ * P₃ = P₃) (hsum : Q + P₁ + P₂ + P₃ = 1)
    (hQM : Q * M = 0) (h1 : P₁ * (M * M) = θ₁ • P₁) (h2 : P₂ * (M * M) = θ₂ • P₂) :
    M.trace ^ 2 ≤ P₃.trace * ((M * M).trace - θ₁ * P₁.trace - θ₂ * P₂.trace) := by
  set f := (Rat.castHom ℝ).mapMatrix (m := Fin N)
  have fmul : ∀ A B : Matrix (Fin N) (Fin N) ℚ, (A * B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) * B.map (Rat.castHom ℝ) :=
    fun A B => map_mul f A B
  have fsmul : ∀ (c : ℚ) (A : Matrix (Fin N) (Fin N) ℚ), (c • A).map (Rat.castHom ℝ) = (c : ℝ) • A.map (Rat.castHom ℝ) := by
    intro c A; ext i k; simp
  have ftr : ∀ A : Matrix (Fin N) (Fin N) ℚ, (A.map (Rat.castHom ℝ)).trace = (A.trace : ℝ) := by
    intro A; simp [Matrix.trace, Matrix.diag]
  have fsym : ∀ A : Matrix (Fin N) (Fin N) ℚ, A.IsSymm → (A.map (Rat.castHom ℝ)).IsSymm := fun A h => h.map _
  have hMr := fsym M hM
  obtain ⟨E, hE⟩ := eigData_mult (M.map (Rat.castHom ℝ)) hMr
  have key := spec_bound_R (Q := Q.map (Rat.castHom ℝ)) (θ₁ := (θ₁ : ℝ)) (θ₂ := (θ₂ : ℝ)) E
    (fsym _ hs1) (fsym _ hs2) (fsym _ hs3)
    (by rw [← fmul, hi1]) (by rw [← fmul, hi2]) (by rw [← fmul, hi3])
    (by have h := congrArg f hsum; simpa only [map_add, map_one, f, RingHom.mapMatrix_apply] using h)
    (by rw [← fmul, hQM]; ext; simp)
    (by rw [← fmul, ← fmul, h1, fsmul]) (by rw [← fmul, ← fmul, h2, fsmul])
    (by exact_mod_cast hθ) (by exact_mod_cast pos1) (by exact_mod_cast pos2)
    (pm_sum_zero M E hE θ₁ hθ1 pos1) (pm_sum_zero M E hE θ₂ hθ2 pos2)
  rw [← fmul, ftr, ftr, ftr, ftr, ftr] at key
  exact_mod_cast key

end LeapsInBounds.Proofs.BookRamseyGen
