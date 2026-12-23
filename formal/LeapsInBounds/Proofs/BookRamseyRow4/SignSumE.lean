module

public import LeapsInBounds.Proofs.BookRamseyRow4.SignSum

@[expose] public section

/-!
# The rounded sign sum with a cancelling subspace

The setting of `sign_sum`, with `Z - (z0/N) J` rational and `θ = v + 4h` a rational non-square. Let `w_1, …, w_j`
be vectors with zero sum, `D w_s = -h w_s` and `w_s ⬝ w_t = 2 [s = t]` (at `(4,19)@45`: `e_a - e_b` for the pairs
with `D_ab = h`). Then (`sign_sum_E`) `|(2p - (N - 1)) √v - L| ≤ (N - 1 - j) ε √v`.

The eigenvalues `λ` with `λ^2 = θ` are `±√θ`; they have the same multiplicity (`rootMult_neg`: a rational
polynomial has the same multiplicity at `√θ` and `-√θ`, since `X^2 - θ` is the minimal polynomial of `√θ`), and the
error `sign(λ) √v - λ P(λ^2)` is odd in `λ`, so these eigenvalues contribute no error. There are at least `j` of them:
each `w_s` lies in their span, and Bessel's inequality bounds the diagonal of the projector `Σ w_s w_sᵀ / 2`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.Sign

open Matrix Finset Polynomial LeapsInBounds.Proofs.BookRamseyGen.NonSquareTrace

variable {N : ℕ}
section

variable {Z D : Matrix (Fin N) (Fin N) ℝ} {z0 h v m : ℝ}

/-- **The rounded sign sum with a cancelling subspace.** -/
theorem sign_sum_E (hN : 0 < N) (hZs : Z.IsSymm) (hDs : D.IsSymm) (hD0 : ∀ i j, 0 ≤ D i j)
    (hZ1 : Z *ᵥ one' = z0 • one') (hD1 : D *ᵥ one' = h • one')
    (hZZ : ∀ x, Z *ᵥ (Z *ᵥ x) = v • x + (m * ∑ i, x i) • one' - (4 : ℝ) • (D *ᵥ x)) (hv : 4 * h < v)
    (c1 c2 ε : ℝ)
    (hP : ∀ y, v - 4 * h ≤ y → y ≤ v + 4 * h →
      0 < Pf v c1 c2 y ∧ (1 - ε) ^ 2 * v ≤ y * Pf v c1 c2 y ^ 2 ∧ y * Pf v c1 c2 y ^ 2 ≤ (1 + ε) ^ 2 * v)
    (Mq : Matrix (Fin N) (Fin N) ℚ) (hMq : Mz Z z0 = Mq.map (algebraMap ℚ ℝ))
    (θ : ℚ) (hθ : ¬ IsSquare θ) (hθv : (θ : ℝ) = v + 4 * h)
    {jj : ℕ} (w : Fin jj → Fin N → ℝ) (hw0 : ∀ s, ∑ i, w s i = 0) (hwD : ∀ s, D *ᵥ w s = (-h) • w s)
    (hwo : ∀ s t, w s ⬝ᵥ w t = if s = t then 2 else 0) :
    ∃ p : ℕ, |(2 * (p : ℝ) - (N - 1)) * √v -
      (((Z * D ^ 0).trace - z0 * h ^ 0) + 4 * c1 / v * ((Z * D ^ 1).trace - z0 * h ^ 1) +
        16 * c2 / v ^ 2 * ((Z * D ^ 2).trace - z0 * h ^ 2))| ≤ ((N : ℝ) - 1 - jj) * ε * √v := by
  obtain ⟨E, hmult⟩ := eigData_mult (Mz Z z0) (Mz_symm hZs)
  have h0 : 0 ≤ h := by
    have := congrFun hD1 ⟨0, hN⟩
    simp only [mulVec, dotProduct, one', mul_one, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact sum_nonneg (fun j _ => hD0 _ _)
  have v0 : 0 < v := by linarith
  have ε0 : 0 ≤ ε := by
    obtain ⟨-, lo, -⟩ := hP v (by linarith) (by linarith)
    have : Pf v c1 c2 v = 1 := by unfold Pf; simp
    rw [this] at lo
    have q : (1 - ε) ^ 2 ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    by_contra hc; push Not at hc; nlinarith
  have tr := fun k => trace_ZD (m := m) hN hZs hDs hD0 hZ1 hD1 hZZ hv E k
  have cz := card_zero hN hZs hDs hD0 hZ1 hD1 hZZ hv E
  refine ⟨(univ.filter (fun j => 0 < E.lam j)).card, ?_⟩
  have eL : ((Z * D ^ 0).trace - z0 * h ^ 0) + 4 * c1 / v * ((Z * D ^ 1).trace - z0 * h ^ 1) +
      16 * c2 / v ^ 2 * ((Z * D ^ 2).trace - z0 * h ^ 2) = ∑ j, E.lam j * Pf v c1 c2 (E.lam j ^ 2) := by
    rw [tr 0, tr 1, tr 2]
    simp only [add_sub_cancel_left, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    unfold Pf; field_simp; ring
  set sg : Fin N → ℝ := fun j => (if 0 < E.lam j then 2 else 0) - (if E.lam j = 0 then 0 else 1)
  have eS : 2 * ((univ.filter (fun j => 0 < E.lam j)).card : ℝ) - (N - 1) = ∑ j, sg j := by
    simp only [sg]
    rw [sum_sub_distrib]
    have a : ∑ j, (if 0 < E.lam j then (2 : ℝ) else 0) = 2 * (univ.filter (fun j => 0 < E.lam j)).card := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    have b : ∑ j, (if E.lam j = 0 then (0 : ℝ) else 1) = N - 1 := by
      have : ∀ j, (if E.lam j = 0 then (0 : ℝ) else 1) = 1 - (if E.lam j = 0 then 1 else 0) := by
        intro j; split_ifs <;> norm_num
      rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib, ← sum_filter, sum_const, sum_const, cz]
      simp
    rw [a, b]
  rw [eL, eS, sum_mul, ← sum_sub_distrib]
  set err : Fin N → ℝ := fun j => sg j * √v - E.lam j * Pf v c1 c2 (E.lam j ^ 2)
  -- the square root of θ
  have θ0 : (0 : ℝ) < θ := by rw [hθv]; linarith
  set r : ℝ := √(θ : ℝ)
  have r0 : 0 < r := Real.sqrt_pos.mpr θ0
  have r2 : r ^ 2 = (θ : ℝ) := Real.sq_sqrt θ0.le
  set L := univ.filter (fun j => E.lam j ^ 2 = (θ : ℝ))
  -- (a) the eigenvalues ±√θ cancel
  have lamL : ∀ j, E.lam j ^ 2 = (θ : ℝ) ↔ E.lam j = r ∨ E.lam j = -r := by
    intro j; rw [← r2, sq_eq_sq_iff_eq_or_eq_neg]
  have cnt : (univ.filter (fun j => E.lam j = r)).card = (univ.filter (fun j => E.lam j = -r)).card := by
    rw [hmult, hmult, hMq, charpoly_map]
    exact rootMult_neg _ θ hθ r r2
  have sL : ∑ j ∈ L, err j = 0 := by
    have split : L = univ.filter (fun j => E.lam j = r) ∪ univ.filter (fun j => E.lam j = -r) := by
      ext j; simp only [L, mem_filter, mem_univ, true_and, mem_union, lamL]
    have disj : Disjoint (univ.filter (fun j => E.lam j = r)) (univ.filter (fun j => E.lam j = -r)) := by
      rw [disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; linarith
    rw [split, sum_union disj]
    have e1 : ∑ j ∈ univ.filter (fun j => E.lam j = r), err j =
        ∑ j ∈ univ.filter (fun j => E.lam j = r), (√v - r * Pf v c1 c2 (r ^ 2)) := by
      apply sum_congr rfl; intro j hj
      rw [mem_filter] at hj
      simp only [err, sg, hj.2, ite_eq_left r0, ite_eq_right r0.ne']
      ring
    have e2 : ∑ j ∈ univ.filter (fun j => E.lam j = -r), err j =
        ∑ j ∈ univ.filter (fun j => E.lam j = -r), -(√v - r * Pf v c1 c2 (r ^ 2)) := by
      apply sum_congr rfl; intro j hj
      rw [mem_filter] at hj
      simp only [err, sg, hj.2, ite_eq_right (show ¬ (0 < -r) by linarith), ite_eq_right (neg_ne_zero.mpr r0.ne'),
        neg_sq]
      ring
    rw [e1, e2, sum_const, sum_const, cnt, nsmul_eq_mul, nsmul_eq_mul]
    ring
  -- (b) the other eigenvalues
  have bnd : ∀ j, j ∉ L → |err j| ≤ (if E.lam j = 0 then 0 else 1) * (ε * √v) := by
    intro j _
    by_cases hl : E.lam j = 0
    · simp only [err, sg, hl, ite_true, lt_irrefl, ite_false]; simp
    · rw [ite_eq_right hl, one_mul]
      have rg := eig_range hN hZs hDs hD0 hZ1 hD1 hZZ hv E j hl
      have := eig_err v c1 c2 ε (E.lam j) v0 hl (hP _ rg.1 rg.2)
      simpa only [err, sg, ite_eq_right hl] using this
  -- (c) at least `jj` eigenvalues square to θ
  have Lcard : (jj : ℝ) ≤ L.card := by
    -- each w_s lies in the span of the φ_l with l ∈ L
    have ZZw : ∀ s, Mz Z z0 *ᵥ (Mz Z z0 *ᵥ w s) = (θ : ℝ) • w s := by
      intro s
      have e1 : Mz Z z0 *ᵥ w s = Z *ᵥ w s := by rw [Mz_mulVec, hw0 s, mul_zero, zero_smul, sub_zero]
      have sZ : ∑ i, (Z *ᵥ w s) i = 0 := by rw [sum_mulVec hZs hZ1, hw0 s, mul_zero]
      have e2 : Mz Z z0 *ᵥ (Z *ᵥ w s) = Z *ᵥ (Z *ᵥ w s) := by rw [Mz_mulVec, sZ, mul_zero, zero_smul, sub_zero]
      rw [e1, e2, hZZ, hw0 s, mul_zero, zero_smul, add_zero, hwD, smul_smul, hθv]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have symdot : ∀ (x y : Fin N → ℝ), x ⬝ᵥ (Mz Z z0 *ᵥ y) = (Mz Z z0 *ᵥ x) ⬝ᵥ y := by
      intro x y
      rw [dotProduct_mulVec, ← mulVec_transpose, (Mz_symm (z0 := z0) hZs).eq, dotProduct_comm]
    have off : ∀ s l, l ∉ L → E.φ l ⬝ᵥ w s = 0 := by
      intro s l hl
      have hl' : E.lam l ^ 2 ≠ (θ : ℝ) := by simpa [L] using hl
      have : E.φ l ⬝ᵥ (Mz Z z0 *ᵥ (Mz Z z0 *ᵥ w s)) = E.lam l ^ 2 * (E.φ l ⬝ᵥ w s) := by
        rw [symdot, E.eig l, smul_dotProduct, symdot, E.eig l, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [ZZw, dotProduct_smul, smul_eq_mul] at this
      have : (E.lam l ^ 2 - θ) * (E.φ l ⬝ᵥ w s) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd (by linarith) hl'
      · exact h1
    have tot : (2 * jj : ℝ) = ∑ l ∈ L, ∑ s, (E.φ l ⬝ᵥ w s) ^ 2 := by
      have : (2 * jj : ℝ) = ∑ s, w s ⬝ᵥ w s := by
        simp only [hwo, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [this, sum_congr rfl (fun s _ => parseval E (w s)), sum_comm]
      rw [← sum_filter_add_sum_filter_not univ (fun l => E.lam l ^ 2 = (θ : ℝ))]
      have z : ∑ l ∈ univ.filter (fun l => ¬ E.lam l ^ 2 = (θ : ℝ)), ∑ s, (E.φ l ⬝ᵥ w s) ^ 2 = 0 := by
        apply sum_eq_zero; intro l hl
        have hl' : l ∉ L := by simpa [L] using hl
        simp [off _ l hl']
      rw [z, add_zero]
    have each : ∀ l, ∑ s, (E.φ l ⬝ᵥ w s) ^ 2 ≤ 2 := by
      intro l
      have := E.orth l l
      rw [ite_eq_left rfl] at this
      exact bessel w hwo (E.φ l) this
    have := sum_le_sum (fun l (_ : l ∈ L) => each l)
    rw [← tot, sum_const, nsmul_eq_mul] at this
    linarith
  -- combine
  have allnz : ∑ j, (if E.lam j = 0 then (0 : ℝ) else 1) = N - 1 := by
    have : ∀ j, (if E.lam j = 0 then (0 : ℝ) else 1) = 1 - (if E.lam j = 0 then 1 else 0) := by
      intro j; split_ifs <;> norm_num
    rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib, ← sum_filter, sum_const, sum_const, cz]
    simp
  have Lnz : ∑ j ∈ L, (if E.lam j = 0 then (0 : ℝ) else 1) = L.card := by
    rw [sum_congr rfl (fun j hj => ?_), sum_const, nsmul_eq_mul, mul_one]
    have hj' : E.lam j ^ 2 = (θ : ℝ) := by simpa [L] using hj
    have : E.lam j ≠ 0 := by intro h0'; rw [h0'] at hj'; linarith
    exact ite_eq_right this
  have notL : ∑ j ∈ univ.filter (fun j => ¬ E.lam j ^ 2 = (θ : ℝ)), (if E.lam j = 0 then (0 : ℝ) else 1) =
      N - 1 - L.card := by
    have := sum_filter_add_sum_filter_not univ (fun j => E.lam j ^ 2 = (θ : ℝ))
      (fun j => if E.lam j = 0 then (0 : ℝ) else 1)
    change ∑ j ∈ L, _ + _ = _ at this
    rw [Lnz, allnz] at this
    linarith
  rw [← sum_filter_add_sum_filter_not univ (fun j => E.lam j ^ 2 = (θ : ℝ))]
  change |∑ j ∈ L, err j + _| ≤ _
  rw [sL, zero_add]
  calc |∑ j ∈ univ.filter (fun j => ¬ E.lam j ^ 2 = (θ : ℝ)), err j|
      ≤ ∑ j ∈ univ.filter (fun j => ¬ E.lam j ^ 2 = (θ : ℝ)), |err j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ univ.filter (fun j => ¬ E.lam j ^ 2 = (θ : ℝ)), (if E.lam j = 0 then 0 else 1) * (ε * √v) := by
        apply sum_le_sum; intro j hj
        exact bnd j (by simp only [L, mem_filter, mem_univ, true_and] at hj ⊢; exact hj)
    _ = ((N : ℝ) - 1 - L.card) * (ε * √v) := by rw [← sum_mul, notL]
    _ ≤ ((N : ℝ) - 1 - jj) * ε * √v := by
        have : 0 ≤ ε * √v := mul_nonneg ε0 (Real.sqrt_nonneg v)
        nlinarith

end

end LeapsInBounds.Proofs.BookRamseyRow4.Sign
