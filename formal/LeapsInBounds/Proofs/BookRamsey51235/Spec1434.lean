module

public import LeapsInBounds.Proofs.BookRamseyGen.SpecBound

/-!
# R(B_5, B_12) <= 35: the linear algebra of `14^1 15^34`

The data of a graph with the histogram `14^1 15^34` (`Data1434`), in matrix form over `ℚ` on the 35 vertices:
the indicators `ex, sS, tT` of the vertex `x` of degree `14`, of `S = N(x)` and of `T = V ∖ N[x]`, the matrix
`Z = A + diag(δ) + 2I` (`TightBridge.Mz` at the reference degree `15`) with `Z^2 = diag(11 - 2 ex) + w 1ᵀ + 1 wᵀ - D`,
`w = 4 - ex`, and the deficits `D`, which on `T` form a perfect matching `p`.

With `Q` the projector onto `span{e_x, 1_S, 1_T}`, `M = Z (1 - Q)`, `P₋ = (diag 1_T - D_T)/2`,
`P₊ = (diag 1_T + D_T)/2 - J_T/20` and `P_S = diag 1_S - J_S/14`, the trace bound `spec_bound` with `θ = 12, 10`
gives `52^2 ≤ 13 · (356 - 120 - 90)`, which is false (`Data1434.false`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open Matrix Finset LeapsInBounds.Proofs.BookRamseyGen

/-- The data of `14^1 15^34` in matrix form. -/
structure Data1434 (ex sS tT : Fin 35 → ℚ) (Z D : Matrix (Fin 35) (Fin 35) ℚ) (p : Fin 35 → Fin 35) : Prop where
  cls : ∀ i, (ex i = 1 ∧ sS i = 0 ∧ tT i = 0) ∨ (ex i = 0 ∧ sS i = 1 ∧ tT i = 0) ∨ (ex i = 0 ∧ sS i = 0 ∧ tT i = 1)
  nX : ∑ i, ex i = 1
  nS : ∑ i, sS i = 14
  nT : ∑ i, tT i = 20
  Zs : Z.IsSymm
  Zx : Z *ᵥ ex = sS + ex
  ZS : Z *ᵥ sS = (6 : ℚ) • sS + (7 : ℚ) • tT + (14 : ℚ) • ex
  ZT : Z *ᵥ tT = (10 : ℚ) • sS + (10 : ℚ) • tT
  trZ : Z.trace = 69
  trZZ : (Z * Z).trace = 661
  Zsq : Z * Z = diagonal (fun i => 11 - 2 * ex i) + vecMulVec (fun i => 4 - ex i) (fun _ => 1) +
    vecMulVec (fun _ => 1) (fun i => 4 - ex i) - D
  Ds : D.IsSymm
  Drow : ∀ i, tT i = 1 → ∀ k, D i k = if k = p i then 1 else 0
  pT : ∀ i, tT i = 1 → tT (p i) = 1
  pp : ∀ i, tT i = 1 → p (p i) = i
  pne : ∀ i, tT i = 1 → p i ≠ i

/-- The deficits inside `T`. -/
def DTm (tT : Fin 35 → ℚ) (D : Matrix (Fin 35) (Fin 35) ℚ) : Matrix (Fin 35) (Fin 35) ℚ :=
  Matrix.of fun i k => tT i * tT k * D i k

theorem DTm_apply (tT : Fin 35 → ℚ) (D : Matrix (Fin 35) (Fin 35) ℚ) (i k : Fin 35) :
    DTm tT D i k = tT i * tT k * D i k := rfl

/-- The projector onto `span{e_x, 1_S, 1_T}`. -/
def Qm (ex sS tT : Fin 35 → ℚ) : Matrix (Fin 35) (Fin 35) ℚ :=
  vecMulVec ex ex + (1 / 14 : ℚ) • vecMulVec sS sS + (1 / 20 : ℚ) • vecMulVec tT tT

/-- The projector onto the differences of matched pairs. -/
def Pmm (tT : Fin 35 → ℚ) (D : Matrix (Fin 35) (Fin 35) ℚ) : Matrix (Fin 35) (Fin 35) ℚ :=
  (1 / 2 : ℚ) • (diagonal tT - DTm tT D)

/-- The projector onto the pair-constant vectors on `T` with sum zero. -/
def Ppm (tT : Fin 35 → ℚ) (D : Matrix (Fin 35) (Fin 35) ℚ) : Matrix (Fin 35) (Fin 35) ℚ :=
  (1 / 2 : ℚ) • (diagonal tT + DTm tT D) - (1 / 20 : ℚ) • vecMulVec tT tT

/-- The projector onto the vectors on `S` with sum zero. -/
def Psm (sS : Fin 35 → ℚ) : Matrix (Fin 35) (Fin 35) ℚ := diagonal sS - (1 / 14 : ℚ) • vecMulVec sS sS

namespace Data1434

variable {ex sS tT : Fin 35 → ℚ} {Z D : Matrix (Fin 35) (Fin 35) ℚ} {p : Fin 35 → Fin 35}
  (h : Data1434 ex sS tT Z D p)
include h

theorem pt (i : Fin 35) : ex i + sS i + tT i = 1 ∧ ex i * sS i = 0 ∧ ex i * tT i = 0 ∧ sS i * tT i = 0 ∧
    ex i * ex i = ex i ∧ sS i * sS i = sS i ∧ tT i * tT i = tT i := by
  rcases h.cls i with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]

theorem t01 (i : Fin 35) : tT i = 0 ∨ tT i = 1 := by
  rcases h.cls i with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [c]

theorem dot_lemmas : ex ⬝ᵥ ex = 1 ∧ sS ⬝ᵥ sS = 14 ∧ tT ⬝ᵥ tT = 20 ∧ ex ⬝ᵥ sS = 0 ∧ ex ⬝ᵥ tT = 0 ∧ sS ⬝ᵥ tT = 0 ∧
    sS ⬝ᵥ ex = 0 ∧ tT ⬝ᵥ ex = 0 ∧ tT ⬝ᵥ sS = 0 := by
  simp only [dotProduct]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.nX]; exact sum_congr rfl (fun i _ => (h.pt i).2.2.2.2.1)
  · rw [← h.nS]; exact sum_congr rfl (fun i _ => (h.pt i).2.2.2.2.2.1)
  · rw [← h.nT]; exact sum_congr rfl (fun i _ => (h.pt i).2.2.2.2.2.2)
  · exact sum_eq_zero (fun i _ => (h.pt i).2.1)
  · exact sum_eq_zero (fun i _ => (h.pt i).2.2.1)
  · exact sum_eq_zero (fun i _ => (h.pt i).2.2.2.1)
  · exact sum_eq_zero (fun i _ => by rw [mul_comm]; exact (h.pt i).2.1)
  · exact sum_eq_zero (fun i _ => by rw [mul_comm]; exact (h.pt i).2.2.1)
  · exact sum_eq_zero (fun i _ => by rw [mul_comm]; exact (h.pt i).2.2.2.1)

theorem Jx_diag : vecMulVec ex ex = diagonal ex := by
  ext i k
  rw [vecMulVec_apply, diagonal_apply]
  by_cases e : i = k
  · subst e; simp [(h.pt i).2.2.2.2.1]
  · simp only [e, ite_false]
    rcases h.cls i with ⟨a, -, -⟩ | ⟨a, -, -⟩ | ⟨a, -, -⟩
    · rcases h.cls k with ⟨b, -, -⟩ | ⟨b, -, -⟩ | ⟨b, -, -⟩
      · exfalso
        have := h.nX
        have s : ex i + ex k ≤ ∑ j, ex j := by
          rw [← sum_pair e]
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intro j _ _
          rcases h.cls j with ⟨c, -, -⟩ | ⟨c, -, -⟩ | ⟨c, -, -⟩ <;> rw [c]; norm_num
        rw [a, b] at s; linarith
      all_goals simp [b]
    all_goals simp [a]

theorem DT_row (i : Fin 35) (hi : tT i = 1) (k : Fin 35) : DTm tT D i k = if k = p i then 1 else 0 := by
  simp only [DTm_apply, hi, one_mul, h.Drow i hi k]
  split_ifs with e
  · subst e; rw [h.pT i hi]; ring
  · ring

omit h in
theorem DT_zero (i : Fin 35) (hi : tT i = 0) (k : Fin 35) : DTm tT D i k = 0 := by simp [DTm_apply, hi]

theorem D_colT (j k : Fin 35) (hk : tT k = 1) : D j k = if j = p k then 1 else 0 := by
  rw [h.Ds.apply k j, h.Drow k hk j]

theorem DT_symm : (DTm tT D).IsSymm := by
  ext i k
  simp only [transpose_apply, DTm_apply, h.Ds.apply i k]
  ring

theorem DT_DT : DTm tT D * DTm tT D = diagonal tT := by
  ext i k
  rw [Matrix.mul_apply, diagonal_apply]
  rcases h.t01 i with hi | hi
  · simp [DT_zero i hi, hi]
  · simp only [DT_row h i hi, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [DT_row h (p i) (h.pT i hi), h.pp i hi, hi]
    by_cases e : i = k
    · subst e; simp
    · simp [e, Ne.symm e]

theorem Dg_DT : diagonal tT * DTm tT D = DTm tT D := by
  ext i k
  rw [diagonal_mul]
  rcases h.t01 i with hi | hi <;> simp [hi, DT_zero i]

theorem DT_Dg : DTm tT D * diagonal tT = DTm tT D := by
  ext i k
  rw [mul_diagonal]
  rcases h.t01 k with hk | hk
  · simp [hk, DTm_apply]
  · simp [hk]

theorem Dg_Dg : diagonal tT * diagonal tT = diagonal tT := by
  rw [diagonal_mul_diagonal]; congr 1; funext i; exact (h.pt i).2.2.2.2.2.2

theorem DT_mulVec_T : DTm tT D *ᵥ tT = tT := by
  funext i
  simp only [mulVec, dotProduct]
  rcases h.t01 i with hi | hi
  · simp [DT_zero i hi, hi]
  · simp only [DT_row h i hi, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [h.pT i hi, hi]

theorem DT_mulVec_S : DTm tT D *ᵥ sS = 0 := by
  funext i
  simp only [mulVec, dotProduct, Pi.zero_apply]
  rcases h.t01 i with hi | hi
  · simp [DT_zero i hi]
  · simp only [DT_row h i hi, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    have := (h.pt (p i)).2.2.2.1
    rw [h.pT i hi, mul_one] at this; exact this

theorem DT_mulVec_X : DTm tT D *ᵥ ex = 0 := by
  funext i
  simp only [mulVec, dotProduct, Pi.zero_apply]
  rcases h.t01 i with hi | hi
  · simp [DT_zero i hi]
  · simp only [DT_row h i hi, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    have := (h.pt (p i)).2.2.1
    rw [h.pT i hi, mul_one] at this; exact this

theorem Dg_D : diagonal tT * D = DTm tT D := by
  ext i k
  rw [diagonal_mul]
  rcases h.t01 i with hi | hi
  · simp [hi, DT_zero i hi]
  · rw [DT_row h i hi, hi, one_mul, h.Drow i hi k]

theorem DT_D : DTm tT D * D = diagonal tT := by
  ext i k
  rw [Matrix.mul_apply, diagonal_apply]
  rcases h.t01 i with hi | hi
  · simp [DT_zero i hi, hi]
  · simp only [DT_row h i hi, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [h.Drow (p i) (h.pT i hi) k, h.pp i hi, hi]
    by_cases e : i = k
    · subst e; simp
    · simp [e, Ne.symm e]

theorem T_vecMul_D : tT ᵥ* D = tT := by
  funext k
  simp only [vecMul, dotProduct]
  rcases h.t01 k with hk | hk
  · rw [hk]
    apply sum_eq_zero
    intro j _
    rcases h.t01 j with hj | hj
    · rw [hj, zero_mul]
    · rw [hj, one_mul, h.Drow j hj k]
      split_ifs with e
      · exfalso; have := h.pT j hj; rw [← e, hk] at this; norm_num at this
      · rfl
  · simp only [D_colT h _ k hk, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [h.pT k hk, hk]

theorem trace_DT : (DTm tT D).trace = 0 := by
  apply sum_eq_zero
  intro i _
  simp only [Matrix.diag]
  rcases h.t01 i with hi | hi
  · exact DT_zero i hi i
  · rw [DT_row h i hi]; simp [Ne.symm (h.pne i hi)]

/-- Matrix-vector products of the three projectors on the indicators. -/
theorem P_vecs : Pmm tT D *ᵥ ex = 0 ∧ Pmm tT D *ᵥ sS = 0 ∧ Pmm tT D *ᵥ tT = 0 ∧
    Ppm tT D *ᵥ ex = 0 ∧ Ppm tT D *ᵥ sS = 0 ∧ Ppm tT D *ᵥ tT = 0 := by
  obtain ⟨-, -, dTT, -, -, -, -, dTX, dTS⟩ := h.dot_lemmas
  have dg : ∀ v : Fin 35 → ℚ, diagonal tT *ᵥ v = fun i => tT i * v i := fun v => by
    funext i; simp [mulVec_diagonal]
  have z1 : (fun i => tT i * ex i) = 0 := funext fun i => by rw [mul_comm]; exact (h.pt i).2.2.1
  have z2 : (fun i => tT i * sS i) = 0 := funext fun i => by rw [mul_comm]; exact (h.pt i).2.2.2.1
  have z3 : (fun i => tT i * tT i) = tT := funext fun i => (h.pt i).2.2.2.2.2.2
  simp only [Pmm, Ppm, smul_mulVec, sub_mulVec, add_mulVec, dg, z1, z2, z3, DT_mulVec_T h, DT_mulVec_S h,
    DT_mulVec_X h, vecMulVec_mulVec, dTT, dTX, dTS]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> simp
  ring

omit h in
theorem vmv_zero (u : Fin 35 → ℚ) : vecMulVec (0 : Fin 35 → ℚ) u = 0 := by ext i k; simp [vecMulVec_apply]

/-- `P₋ Q = 0` and `P₊ Q = 0`. -/
theorem PQ : Pmm tT D * Qm ex sS tT = 0 ∧ Ppm tT D * Qm ex sS tT = 0 := by
  obtain ⟨a1, a2, a3, b1, b2, b3⟩ := h.P_vecs
  simp only [Qm, Matrix.mul_add, Matrix.mul_smul, mul_vecMulVec, a1, a2, a3, b1, b2, b3, vmv_zero, smul_zero,
    add_zero, and_self]

theorem QQ : Qm ex sS tT * Qm ex sS tT = Qm ex sS tT := by
  obtain ⟨dXX, dSS, dTT, dXS, dXT, dST, dSX, dTX, dTS⟩ := h.dot_lemmas
  simp only [Qm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, vecMulVec_mul_vecMulVec,
    dXX, dSS, dTT, dXS, dXT, dST, dSX, dTX, dTS, zero_smul, one_smul, vecMulVec_smul, smul_smul]
  ext i k
  simp [vecMulVec_apply]

theorem ZQ : Z * Qm ex sS tT = Qm ex sS tT * Z := by
  have hx : ex ᵥ* Z = Z *ᵥ ex := by rw [← mulVec_transpose, h.Zs.eq]
  have hs : sS ᵥ* Z = Z *ᵥ sS := by rw [← mulVec_transpose, h.Zs.eq]
  have ht : tT ᵥ* Z = Z *ᵥ tT := by rw [← mulVec_transpose, h.Zs.eq]
  simp only [Qm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    hx, hs, ht, h.Zx, h.ZS, h.ZT]
  ext i k
  simp [vecMulVec_apply]
  ring

omit h in
theorem Qsym : (Qm ex sS tT).IsSymm := by
  unfold Qm Matrix.IsSymm
  simp only [transpose_add, transpose_smul, transpose_vecMulVec]

/-- The partition of the identity. -/
theorem Psum : Qm ex sS tT + Pmm tT D + Ppm tT D + Psm sS = 1 := by
  have hx := h.Jx_diag
  ext i k
  simp only [Qm, Pmm, Ppm, Psm, hx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
    vecMulVec_apply, smul_eq_mul, Matrix.one_apply]
  have := (h.pt i).1
  split_ifs with e
  · subst e; linarith
  · ring

theorem Pm_sym : (Pmm tT D).IsSymm := by
  unfold Pmm Matrix.IsSymm
  rw [transpose_smul, transpose_sub, diagonal_transpose, h.DT_symm.eq]

theorem Pp_sym : (Ppm tT D).IsSymm := by
  unfold Ppm Matrix.IsSymm
  rw [transpose_sub, transpose_smul, transpose_smul, transpose_add, diagonal_transpose, h.DT_symm.eq,
    transpose_vecMulVec]

omit h in
theorem Ps_sym : (Psm sS).IsSymm := by
  unfold Psm Matrix.IsSymm
  rw [transpose_sub, transpose_smul, diagonal_transpose, transpose_vecMulVec]

theorem Jt_lemmas : diagonal tT * vecMulVec tT tT = vecMulVec tT tT ∧ DTm tT D * vecMulVec tT tT = vecMulVec tT tT ∧
    vecMulVec tT tT * diagonal tT = vecMulVec tT tT ∧ vecMulVec tT tT * DTm tT D = vecMulVec tT tT ∧
    vecMulVec tT tT * vecMulVec tT tT = (20 : ℚ) • vecMulVec tT tT := by
  obtain ⟨-, -, dTT, -⟩ := h.dot_lemmas
  have z3 : (fun i => tT i * tT i) = tT := funext fun i => (h.pt i).2.2.2.2.2.2
  have vT : tT ᵥ* DTm tT D = tT := by rw [← mulVec_transpose, h.DT_symm.eq, h.DT_mulVec_T]
  have d1 : diagonal tT *ᵥ tT = tT := by funext i; rw [mulVec_diagonal]; exact congrFun z3 i
  have d2 : tT ᵥ* diagonal tT = tT := by funext i; rw [vecMul_diagonal]; exact congrFun z3 i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_vecMulVec, d1]
  · rw [mul_vecMulVec, h.DT_mulVec_T]
  · rw [vecMulVec_mul, d2]
  · rw [vecMulVec_mul, vT]
  · rw [vecMulVec_mul_vecMulVec, dTT, vecMulVec_smul]

theorem Pm_idem : Pmm tT D * Pmm tT D = Pmm tT D := by
  unfold Pmm
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub, h.Dg_Dg, h.Dg_DT, h.DT_Dg, h.DT_DT]
  module

theorem Pp_idem : Ppm tT D * Ppm tT D = Ppm tT D := by
  obtain ⟨j1, j2, j3, j4, j5⟩ := h.Jt_lemmas
  unfold Ppm
  simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.Dg_Dg, h.Dg_DT,
    h.DT_Dg, h.DT_DT, j1, j2, j3, j4, j5]
  module

theorem Ps_idem : Psm sS * Psm sS = Psm sS := by
  obtain ⟨-, dSS, -⟩ := h.dot_lemmas
  have z : (fun i => sS i * sS i) = sS := funext fun i => (h.pt i).2.2.2.2.2.1
  have js1 : diagonal sS * vecMulVec sS sS = vecMulVec sS sS := by
    rw [mul_vecMulVec]; congr 1; funext i; rw [mulVec_diagonal]; exact congrFun z i
  have js2 : vecMulVec sS sS * diagonal sS = vecMulVec sS sS := by
    rw [vecMulVec_mul]; congr 1; funext i; rw [vecMul_diagonal]; exact congrFun z i
  have js3 : vecMulVec sS sS * vecMulVec sS sS = (14 : ℚ) • vecMulVec sS sS := by
    rw [vecMulVec_mul_vecMulVec, dSS, vecMulVec_smul]
  have dd : diagonal sS * diagonal sS = diagonal sS := by rw [diagonal_mul_diagonal, z]
  unfold Psm
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, dd, js1, js2, js3]
  module

theorem fun_lemmas : (fun i => (4 : ℚ) - ex i) = (4 : ℚ) • sS + (4 : ℚ) • tT + (3 : ℚ) • ex ∧
    (fun _ => (1 : ℚ)) = ex + sS + tT ∧
    diagonal (fun i => 11 - 2 * ex i) = (11 : ℚ) • (1 : Matrix (Fin 35) (Fin 35) ℚ) - (2 : ℚ) • vecMulVec ex ex := by
  refine ⟨?_, ?_, ?_⟩
  · funext i; have := (h.pt i).1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · funext i; have := (h.pt i).1; simp only [Pi.add_apply]; linarith
  · rw [h.Jx_diag]; ext i k
    simp only [diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring

/-- `P₋ Z² = 12 P₋` and `P₊ Z² = 10 P₊`. -/
theorem PZZ : Pmm tT D * (Z * Z) = (12 : ℚ) • Pmm tT D ∧ Ppm tT D * (Z * Z) = (10 : ℚ) • Ppm tT D := by
  obtain ⟨a1, a2, a3, b1, b2, b3⟩ := h.P_vecs
  obtain ⟨j1, j2, j3, j4, j5⟩ := h.Jt_lemmas
  obtain ⟨fw, fo, fd⟩ := h.fun_lemmas
  have vT : tT ᵥ* D = tT := h.T_vecMul_D
  rw [h.Zsq, fw, fo, fd]
  constructor
  · simp only [mul_sub, mul_add, Matrix.mul_smul, mul_one, mul_vecMulVec, mulVec_add, mulVec_smul, a1, a2, a3,
      smul_zero, add_zero, vmv_zero]
    unfold Pmm
    rw [Matrix.smul_mul, sub_mul, h.Dg_D, h.DT_D]
    module
  · simp only [mul_sub, mul_add, Matrix.mul_smul, mul_one, mul_vecMulVec, mulVec_add, mulVec_smul, b1, b2, b3,
      smul_zero, add_zero, vmv_zero]
    unfold Ppm
    rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, add_mul, h.Dg_D, h.DT_D, vecMulVec_mul, vT]
    module

theorem IQ_comm : (1 - Qm ex sS tT) * Z = Z * (1 - Qm ex sS tT) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, h.ZQ]

theorem IQ_idem : (1 - Qm ex sS tT) * (1 - Qm ex sS tT) = 1 - Qm ex sS tT := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, h.QQ, sub_self, sub_zero]

theorem M_sym : (Z * (1 - Qm ex sS tT)).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_sub, transpose_one, Qsym.eq, h.Zs.eq, h.IQ_comm]

theorem QM : Qm ex sS tT * (Z * (1 - Qm ex sS tT)) = 0 := by
  rw [← Matrix.mul_assoc, ← h.ZQ, Matrix.mul_assoc, mul_sub, mul_one, h.QQ, sub_self, Matrix.mul_zero]

theorem MM : Z * (1 - Qm ex sS tT) * (Z * (1 - Qm ex sS tT)) = Z * Z * (1 - Qm ex sS tT) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Qm ex sS tT), h.IQ_comm, Matrix.mul_assoc, h.IQ_idem,
    ← Matrix.mul_assoc]

theorem traces : (Z * (1 - Qm ex sS tT)).trace = 52 ∧
    (Z * (1 - Qm ex sS tT) * (Z * (1 - Qm ex sS tT))).trace = 356 ∧
    (Pmm tT D).trace = 10 ∧ (Ppm tT D).trace = 9 ∧ (Psm sS).trace = 13 := by
  obtain ⟨dXX, dSS, dTT, dXS, dXT, dST, dSX, dTX, dTS⟩ := h.dot_lemmas
  have zz : ∀ u, (Z * Z) *ᵥ u = Z *ᵥ (Z *ᵥ u) := fun u => (mulVec_mulVec u Z Z).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_sub, mul_one, trace_sub, h.trZ]
    simp only [Qm, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, mul_vecMulVec, trace_vecMulVec, h.Zx,
      h.ZS, h.ZT, add_dotProduct, smul_dotProduct, dXX, dSS, dTT, dXS, dST, dSX, dTS, smul_eq_mul]
    norm_num
  · rw [h.MM, mul_sub, mul_one, trace_sub, h.trZZ]
    simp only [Qm, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, mul_vecMulVec, trace_vecMulVec, zz, h.Zx,
      h.ZS, h.ZT, mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dXX, dSS, dTT, dXS, dXT, dST, dSX, dTX,
      dTS, smul_eq_mul]
    norm_num
  · simp only [Pmm, trace_smul, trace_sub, trace_diagonal, h.trace_DT, h.nT, smul_eq_mul]
    norm_num
  · simp only [Ppm, trace_sub, trace_smul, trace_add, trace_diagonal, h.trace_DT, h.nT, trace_vecMulVec, dTT,
      smul_eq_mul]
    norm_num
  · simp only [Psm, trace_sub, trace_smul, trace_diagonal, h.nS, trace_vecMulVec, dSS, smul_eq_mul]
    norm_num

/-- The data is contradictory: the trace bound fails. -/
theorem false : False := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := h.traces
  have key := spec_bound (Z * (1 - Qm ex sS tT)) (Qm ex sS tT) (Pmm tT D) (Ppm tT D) (Psm sS) 12 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.M_sym h.Pm_sym h.Pp_sym (Ps_sym)
    h.Pm_idem h.Pp_idem h.Ps_idem h.Psum h.QM
    (by rw [h.MM, ← Matrix.mul_assoc, h.PZZ.1, Matrix.smul_mul, mul_sub, mul_one, h.PQ.1, sub_zero])
    (by rw [h.MM, ← Matrix.mul_assoc, h.PZZ.2, Matrix.smul_mul, mul_sub, mul_one, h.PQ.2, sub_zero])
  rw [t1, t2, t3, t4, t5] at key
  norm_num at key

end Data1434

end LeapsInBounds.Proofs.BookRamsey51235
