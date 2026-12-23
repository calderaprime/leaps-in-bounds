module

public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Cycles

@[expose] public section

/-!
# The row `m = 4`: CycleEq

The equality cases of the cycle rows for `r = 4, 5` and the cycle row for `r = 6`. Notation: a root `u` of maximum degree `k`, `H` the red graph on `N(u)`, `q_x = c_ux`, `a_x = k - d_x`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {b : ℤ} {n : ℤ}

/-- The equality case of the cycle row at `r = 4`: if `B_4 = 0`, every pair of the cycle is
tight, every vertex outside `N[u]` sees `t` or `t + 1` vertices of the cycle, and (for `t > 0`) every vertex of the
cycle has local degree `3`. -/
theorem cycle4_eq (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (e30 : A p3 p0 = 1) (n02 : A p0 p2 = 0) (n13 : A p1 p3 = 0) (d02 : p0 ≠ p2) (d13 : p1 ≠ p3) {t : ℤ} (ht0 : 0 ≤ t)
    (hB : cycB n N (deg A u) 4 (deg A p0 + deg A p1 + deg A p2 + deg A p3) t = 0) :
    cX A p0 p1 = 3 ∧ cX A p1 p2 = 3 ∧ cX A p2 p3 = 3 ∧ cX A p0 p3 = 3 ∧
      deg A p0 + deg A p2 - ((N : ℤ) - 1 - n) = cX A p0 p2 ∧ deg A p1 + deg A p3 - ((N : ℤ) - 1 - n) = cX A p1 p3 ∧
      (0 < t → cX A u p0 = 3 ∧ cX A u p1 = 3 ∧ cX A u p2 = 3 ∧ cX A u p3 = 3) ∧
      (∀ w, w ≠ u → A u w = 0 → (A p0 w + A p1 w + A p2 w + A p3 w) = t ∨ (A p0 w + A p1 w + A p2 w + A p3 w) = t + 1) := by
  have f01 : A p1 p0 = 1 := by rw [h.symm]; exact e01
  have f12 : A p2 p1 = 1 := by rw [h.symm]; exact e12
  have f23 : A p3 p2 = 1 := by rw [h.symm]; exact e23
  have f30 : A p0 p3 = 1 := by rw [h.symm]; exact e30
  have hsc : 0 ≤ ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w) - t - 1)) := sum_nonneg (fun w _ => mul_nonneg (Iu_nonneg h u w) (consec_nonneg _))
  have c0 := h.red_cap u p0 hu0; rw [common_eq_cX h] at c0
  have c1 := h.red_cap u p1 hu1; rw [common_eq_cX h] at c1
  have c2 := h.red_cap u p2 hu2; rw [common_eq_cX h] at c2
  have c3 := h.red_cap u p3 hu3; rw [common_eq_cX h] at c3
  have r01 := h.red_cap p0 p1 e01; rw [common_eq_cX h] at r01
  have q01 := eS_nonneg h u p0 p1
  have r12 := h.red_cap p1 p2 e12; rw [common_eq_cX h] at r12
  have q12 := eS_nonneg h u p1 p2
  have r23 := h.red_cap p2 p3 e23; rw [common_eq_cX h] at r23
  have q23 := eS_nonneg h u p2 p3
  have r03 := h.red_cap p0 p3 f30; rw [common_eq_cX h] at r03
  have q03 := eS_nonneg h u p0 p3
  have b02 := cap_blue n h d02 n02; rw [common_eq_cX h] at b02
  have m02_1 : A u p1 * A p0 p1 * A p2 p1 = 1 := by rw [hu1, e01, f12]; norm_num
  have m02_3 : A u p3 * A p0 p3 * A p2 p3 = 1 := by rw [hu3, f30, e23]; norm_num
  have g02 : 2 ≤ eS A u p0 p2 := by
    have sub : ({p1, p3} : Finset (Fin N)) ⊆ univ := subset_univ _
    have := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p0 v)) (A_nonneg h p2 v))
    rw [sum_insert (by simp [d13]), sum_singleton, m02_1, m02_3] at this
    unfold eS; linarith
  have b13 := cap_blue n h d13 n13; rw [common_eq_cX h] at b13
  have m13_0 : A u p0 * A p1 p0 * A p3 p0 = 1 := by rw [hu0, f01, e30]; norm_num
  have m13_2 : A u p2 * A p1 p2 * A p3 p2 = 1 := by rw [hu2, e12, f23]; norm_num
  have g13 : 2 ≤ eS A u p1 p3 := by
    have sub : ({p0, p2} : Finset (Fin N)) ⊆ univ := subset_univ _
    have := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p1 v)) (A_nonneg h p3 v))
    rw [sum_insert (by simp [d02]), sum_singleton, m13_0, m13_2] at this
    unfold eS; linarith
  have hcub : 0 ≤ (3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) := by linarith
  have htc : 0 ≤ 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3)) := mul_nonneg (by linarith) hcub
  have id := cycle4_id h hu0 hu1 hu2 hu3 t
  rw [hB] at id
  have tc0 : 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3)) = 0 := by linarith
  have sc0 : ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w) - t - 1)) = 0 := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro tpos
    have z : (3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) = 0 := by
      rcases mul_eq_zero.mp tc0 with e | e
      · omega
      · exact e
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro w hwu huw
    have z := (sum_eq_zero_iff_of_nonneg (f := fun v => Iu A u v * (((A p0 v + A p1 v + A p2 v + A p3 v) - t) * ((A p0 v + A p1 v + A p2 v + A p3 v) - t - 1))) (fun v _ => mul_nonneg (Iu_nonneg h u v) (consec_nonneg _))).mp sc0 w (mem_univ w)
    rw [Iu_out hwu huw, one_mul] at z
    rcases mul_eq_zero.mp z with e | e
    · left; linarith
    · right; linarith

/-- The equality case of the cycle row at `r = 5`: if `B_5 = 0`, every pair of the cycle is
tight, every vertex outside `N[u]` sees `t` or `t + 1` vertices of the cycle, and (for `t > 0`) every vertex of the
cycle has local degree `3`. -/
theorem cycle5_eq (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 p4 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (hu4 : A u p4 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (e34 : A p3 p4 = 1) (e40 : A p4 p0 = 1) (n02 : A p0 p2 = 0) (n03 : A p0 p3 = 0) (n13 : A p1 p3 = 0) (n14 : A p1 p4 = 0) (n24 : A p2 p4 = 0) (d02 : p0 ≠ p2) (d03 : p0 ≠ p3) (d13 : p1 ≠ p3) (d14 : p1 ≠ p4) (d24 : p2 ≠ p4) {t : ℤ} (ht0 : 0 ≤ t)
    (hB : cycB n N (deg A u) 5 (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4) t = 0) :
    cX A p0 p1 = 3 ∧ cX A p1 p2 = 3 ∧ cX A p2 p3 = 3 ∧ cX A p3 p4 = 3 ∧ cX A p0 p4 = 3 ∧
      deg A p0 + deg A p2 - ((N : ℤ) - 1 - n) = cX A p0 p2 ∧ deg A p0 + deg A p3 - ((N : ℤ) - 1 - n) = cX A p0 p3 ∧ deg A p1 + deg A p3 - ((N : ℤ) - 1 - n) = cX A p1 p3 ∧ deg A p1 + deg A p4 - ((N : ℤ) - 1 - n) = cX A p1 p4 ∧ deg A p2 + deg A p4 - ((N : ℤ) - 1 - n) = cX A p2 p4 ∧
      (0 < t → cX A u p0 = 3 ∧ cX A u p1 = 3 ∧ cX A u p2 = 3 ∧ cX A u p3 = 3 ∧ cX A u p4 = 3) ∧
      (∀ w, w ≠ u → A u w = 0 → (A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) = t ∨ (A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) = t + 1) := by
  have f01 : A p1 p0 = 1 := by rw [h.symm]; exact e01
  have f12 : A p2 p1 = 1 := by rw [h.symm]; exact e12
  have f23 : A p3 p2 = 1 := by rw [h.symm]; exact e23
  have f34 : A p4 p3 = 1 := by rw [h.symm]; exact e34
  have f40 : A p0 p4 = 1 := by rw [h.symm]; exact e40
  have hsc : 0 ≤ ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) - t - 1)) := sum_nonneg (fun w _ => mul_nonneg (Iu_nonneg h u w) (consec_nonneg _))
  have c0 := h.red_cap u p0 hu0; rw [common_eq_cX h] at c0
  have c1 := h.red_cap u p1 hu1; rw [common_eq_cX h] at c1
  have c2 := h.red_cap u p2 hu2; rw [common_eq_cX h] at c2
  have c3 := h.red_cap u p3 hu3; rw [common_eq_cX h] at c3
  have c4 := h.red_cap u p4 hu4; rw [common_eq_cX h] at c4
  have r01 := h.red_cap p0 p1 e01; rw [common_eq_cX h] at r01
  have q01 := eS_nonneg h u p0 p1
  have r12 := h.red_cap p1 p2 e12; rw [common_eq_cX h] at r12
  have q12 := eS_nonneg h u p1 p2
  have r23 := h.red_cap p2 p3 e23; rw [common_eq_cX h] at r23
  have q23 := eS_nonneg h u p2 p3
  have r34 := h.red_cap p3 p4 e34; rw [common_eq_cX h] at r34
  have q34 := eS_nonneg h u p3 p4
  have r04 := h.red_cap p0 p4 f40; rw [common_eq_cX h] at r04
  have q04 := eS_nonneg h u p0 p4
  have b02 := cap_blue n h d02 n02; rw [common_eq_cX h] at b02
  have m02_1 : A u p1 * A p0 p1 * A p2 p1 = 1 := by rw [hu1, e01, f12]; norm_num
  have g02 : 1 ≤ eS A u p0 p2 := by
    have := single_le_sum (f := fun v => A u v * A p0 v * A p2 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p0 v)) (A_nonneg h p2 v)) (mem_univ p1)
    rw [m02_1] at this; exact this
  have b03 := cap_blue n h d03 n03; rw [common_eq_cX h] at b03
  have m03_4 : A u p4 * A p0 p4 * A p3 p4 = 1 := by rw [hu4, f40, e34]; norm_num
  have g03 : 1 ≤ eS A u p0 p3 := by
    have := single_le_sum (f := fun v => A u v * A p0 v * A p3 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p0 v)) (A_nonneg h p3 v)) (mem_univ p4)
    rw [m03_4] at this; exact this
  have b13 := cap_blue n h d13 n13; rw [common_eq_cX h] at b13
  have m13_2 : A u p2 * A p1 p2 * A p3 p2 = 1 := by rw [hu2, e12, f23]; norm_num
  have g13 : 1 ≤ eS A u p1 p3 := by
    have := single_le_sum (f := fun v => A u v * A p1 v * A p3 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p1 v)) (A_nonneg h p3 v)) (mem_univ p2)
    rw [m13_2] at this; exact this
  have b14 := cap_blue n h d14 n14; rw [common_eq_cX h] at b14
  have m14_0 : A u p0 * A p1 p0 * A p4 p0 = 1 := by rw [hu0, f01, e40]; norm_num
  have g14 : 1 ≤ eS A u p1 p4 := by
    have := single_le_sum (f := fun v => A u v * A p1 v * A p4 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p1 v)) (A_nonneg h p4 v)) (mem_univ p0)
    rw [m14_0] at this; exact this
  have b24 := cap_blue n h d24 n24; rw [common_eq_cX h] at b24
  have m24_3 : A u p3 * A p2 p3 * A p4 p3 = 1 := by rw [hu3, e23, f34]; norm_num
  have g24 : 1 ≤ eS A u p2 p4 := by
    have := single_le_sum (f := fun v => A u v * A p2 v * A p4 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p2 v)) (A_nonneg h p4 v)) (mem_univ p3)
    rw [m24_3] at this; exact this
  have hcub : 0 ≤ (3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) := by linarith
  have htc : 0 ≤ 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4)) := mul_nonneg (by linarith) hcub
  have id := cycle5_id h hu0 hu1 hu2 hu3 hu4 t
  rw [hB] at id
  have tc0 : 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4)) = 0 := by linarith
  have sc0 : ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) - t - 1)) = 0 := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro tpos
    have z : (3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) = 0 := by
      rcases mul_eq_zero.mp tc0 with e | e
      · omega
      · exact e
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro w hwu huw
    have z := (sum_eq_zero_iff_of_nonneg (f := fun v => Iu A u v * (((A p0 v + A p1 v + A p2 v + A p3 v + A p4 v) - t) * ((A p0 v + A p1 v + A p2 v + A p3 v + A p4 v) - t - 1))) (fun v _ => mul_nonneg (Iu_nonneg h u v) (consec_nonneg _))).mp sc0 w (mem_univ w)
    rw [Iu_out hwu huw, one_mul] at z
    rcases mul_eq_zero.mp z with e | e
    · left; linarith
    · right; linarith

/-- The cycle row at `r = 6` as an exact identity: `B_6` is the sum of its slack terms.
`p0, p1, p2, p3, p4, p5` are vertices of `N(u)`; the identity needs nothing else. -/
theorem cycle6_id (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 p4 p5 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (hu4 : A u p4 = 1) (hu5 : A u p5 = 1) (t : ℤ) :
    cycB n N (deg A u) 6 (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4 + deg A p5) t =
      ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t - 1)) + 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) + (3 - cX A u p5)) + 2 * ((3 - cX A p0 p1 + eS A u p0 p1) + (3 - cX A p1 p2 + eS A u p1 p2) + (3 - cX A p2 p3 + eS A u p2 p3) + (3 - cX A p3 p4 + eS A u p3 p4) + (3 - cX A p4 p5 + eS A u p4 p5) + (3 - cX A p0 p5 + eS A u p0 p5)) + 2 * ((deg A p0 + deg A p2 - ((N : ℤ) - 1 - n) - cX A p0 p2 + eS A u p0 p2 - 1) + (deg A p0 + deg A p3 - ((N : ℤ) - 1 - n) - cX A p0 p3 + eS A u p0 p3 - 0) + (deg A p0 + deg A p4 - ((N : ℤ) - 1 - n) - cX A p0 p4 + eS A u p0 p4 - 1) + (deg A p1 + deg A p3 - ((N : ℤ) - 1 - n) - cX A p1 p3 + eS A u p1 p3 - 1) + (deg A p1 + deg A p4 - ((N : ℤ) - 1 - n) - cX A p1 p4 + eS A u p1 p4 - 0) + (deg A p1 + deg A p5 - ((N : ℤ) - 1 - n) - cX A p1 p5 + eS A u p1 p5 - 1) + (deg A p2 + deg A p4 - ((N : ℤ) - 1 - n) - cX A p2 p4 + eS A u p2 p4 - 1) + (deg A p2 + deg A p5 - ((N : ℤ) - 1 - n) - cX A p2 p5 + eS A u p2 p5 - 0) + (deg A p3 + deg A p5 - ((N : ℤ) - 1 - n) - cX A p3 p5 + eS A u p3 p5 - 1)) := by
  have a0 : A p0 u = 1 := by rw [h.symm]; exact hu0
  have a1 : A p1 u = 1 := by rw [h.symm]; exact hu1
  have a2 : A p2 u = 1 := by rw [h.symm]; exact hu2
  have a3 : A p3 u = 1 := by rw [h.symm]; exact hu3
  have a4 : A p4 u = 1 := by rw [h.symm]; exact hu4
  have a5 : A p5 u = 1 := by rw [h.symm]; exact hu5
  have yc := fun x y => ycnt_eq h u x y
  have sa := fun x => sumIA h u x
  have si := sumI h u
  have pt : ∀ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t - 1)) =
      2 * (Iu A u w * A p0 w * A p1 w + Iu A u w * A p0 w * A p2 w + Iu A u w * A p0 w * A p3 w + Iu A u w * A p0 w * A p4 w + Iu A u w * A p0 w * A p5 w + Iu A u w * A p1 w * A p2 w + Iu A u w * A p1 w * A p3 w + Iu A u w * A p1 w * A p4 w + Iu A u w * A p1 w * A p5 w + Iu A u w * A p2 w * A p3 w + Iu A u w * A p2 w * A p4 w + Iu A u w * A p2 w * A p5 w + Iu A u w * A p3 w * A p4 w + Iu A u w * A p3 w * A p5 w + Iu A u w * A p4 w * A p5 w) - 2 * t * (Iu A u w * A p0 w + Iu A u w * A p1 w + Iu A u w * A p2 w + Iu A u w * A p3 w + Iu A u w * A p4 w + Iu A u w * A p5 w) + t * (t + 1) * Iu A u w := by
    intro w
    have s0 := A_sq h p0 w
    have s1 := A_sq h p1 w
    have s2 := A_sq h p2 w
    have s3 := A_sq h p3 w
    have s4 := A_sq h p4 w
    have s5 := A_sq h p5 w
    linear_combination (Iu A u w) * (s0 + s1 + s2 + s3 + s4 + s5)
  rw [sum_congr rfl (fun w _ => pt w)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, yc, sa, si]
  simp only [a0, a1, a2, a3, a4, a5]
  unfold cycB
  ring

/-- The cycle row at `r = 6`: for an induced `6`-cycle `p0, p1, p2, p3, p4, p5` of the red graph on
`N(u)` and `t ≥ 0`, `B_6 ≥ 0`. -/
theorem cycle6_row (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 p4 p5 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (hu4 : A u p4 = 1) (hu5 : A u p5 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (e34 : A p3 p4 = 1) (e45 : A p4 p5 = 1) (e50 : A p5 p0 = 1) (n02 : A p0 p2 = 0) (n03 : A p0 p3 = 0) (n04 : A p0 p4 = 0) (n13 : A p1 p3 = 0) (n14 : A p1 p4 = 0) (n15 : A p1 p5 = 0) (n24 : A p2 p4 = 0) (n25 : A p2 p5 = 0) (n35 : A p3 p5 = 0) (d02 : p0 ≠ p2) (d03 : p0 ≠ p3) (d04 : p0 ≠ p4) (d13 : p1 ≠ p3) (d14 : p1 ≠ p4) (d15 : p1 ≠ p5) (d24 : p2 ≠ p4) (d25 : p2 ≠ p5) (d35 : p3 ≠ p5) {t : ℤ} (ht0 : 0 ≤ t) :
    0 ≤ cycB n N (deg A u) 6 (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4 + deg A p5) t := by
  have f01 : A p1 p0 = 1 := by rw [h.symm]; exact e01
  have f12 : A p2 p1 = 1 := by rw [h.symm]; exact e12
  have f23 : A p3 p2 = 1 := by rw [h.symm]; exact e23
  have f34 : A p4 p3 = 1 := by rw [h.symm]; exact e34
  have f45 : A p5 p4 = 1 := by rw [h.symm]; exact e45
  have f50 : A p0 p5 = 1 := by rw [h.symm]; exact e50
  have hsc : 0 ≤ ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t - 1)) := sum_nonneg (fun w _ => mul_nonneg (Iu_nonneg h u w) (consec_nonneg _))
  have c0 := h.red_cap u p0 hu0; rw [common_eq_cX h] at c0
  have c1 := h.red_cap u p1 hu1; rw [common_eq_cX h] at c1
  have c2 := h.red_cap u p2 hu2; rw [common_eq_cX h] at c2
  have c3 := h.red_cap u p3 hu3; rw [common_eq_cX h] at c3
  have c4 := h.red_cap u p4 hu4; rw [common_eq_cX h] at c4
  have c5 := h.red_cap u p5 hu5; rw [common_eq_cX h] at c5
  have r01 := h.red_cap p0 p1 e01; rw [common_eq_cX h] at r01
  have q01 := eS_nonneg h u p0 p1
  have r12 := h.red_cap p1 p2 e12; rw [common_eq_cX h] at r12
  have q12 := eS_nonneg h u p1 p2
  have r23 := h.red_cap p2 p3 e23; rw [common_eq_cX h] at r23
  have q23 := eS_nonneg h u p2 p3
  have r34 := h.red_cap p3 p4 e34; rw [common_eq_cX h] at r34
  have q34 := eS_nonneg h u p3 p4
  have r45 := h.red_cap p4 p5 e45; rw [common_eq_cX h] at r45
  have q45 := eS_nonneg h u p4 p5
  have r05 := h.red_cap p0 p5 f50; rw [common_eq_cX h] at r05
  have q05 := eS_nonneg h u p0 p5
  have b02 := cap_blue n h d02 n02; rw [common_eq_cX h] at b02
  have m02_1 : A u p1 * A p0 p1 * A p2 p1 = 1 := by rw [hu1, e01, f12]; norm_num
  have g02 : 1 ≤ eS A u p0 p2 := by
    have := single_le_sum (f := fun v => A u v * A p0 v * A p2 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p0 v)) (A_nonneg h p2 v)) (mem_univ p1)
    rw [m02_1] at this; exact this
  have b03 := cap_blue n h d03 n03; rw [common_eq_cX h] at b03
  have g03 : 0 ≤ eS A u p0 p3 := eS_nonneg h u p0 p3
  have b04 := cap_blue n h d04 n04; rw [common_eq_cX h] at b04
  have m04_5 : A u p5 * A p0 p5 * A p4 p5 = 1 := by rw [hu5, f50, e45]; norm_num
  have g04 : 1 ≤ eS A u p0 p4 := by
    have := single_le_sum (f := fun v => A u v * A p0 v * A p4 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p0 v)) (A_nonneg h p4 v)) (mem_univ p5)
    rw [m04_5] at this; exact this
  have b13 := cap_blue n h d13 n13; rw [common_eq_cX h] at b13
  have m13_2 : A u p2 * A p1 p2 * A p3 p2 = 1 := by rw [hu2, e12, f23]; norm_num
  have g13 : 1 ≤ eS A u p1 p3 := by
    have := single_le_sum (f := fun v => A u v * A p1 v * A p3 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p1 v)) (A_nonneg h p3 v)) (mem_univ p2)
    rw [m13_2] at this; exact this
  have b14 := cap_blue n h d14 n14; rw [common_eq_cX h] at b14
  have g14 : 0 ≤ eS A u p1 p4 := eS_nonneg h u p1 p4
  have b15 := cap_blue n h d15 n15; rw [common_eq_cX h] at b15
  have m15_0 : A u p0 * A p1 p0 * A p5 p0 = 1 := by rw [hu0, f01, e50]; norm_num
  have g15 : 1 ≤ eS A u p1 p5 := by
    have := single_le_sum (f := fun v => A u v * A p1 v * A p5 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p1 v)) (A_nonneg h p5 v)) (mem_univ p0)
    rw [m15_0] at this; exact this
  have b24 := cap_blue n h d24 n24; rw [common_eq_cX h] at b24
  have m24_3 : A u p3 * A p2 p3 * A p4 p3 = 1 := by rw [hu3, e23, f34]; norm_num
  have g24 : 1 ≤ eS A u p2 p4 := by
    have := single_le_sum (f := fun v => A u v * A p2 v * A p4 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p2 v)) (A_nonneg h p4 v)) (mem_univ p3)
    rw [m24_3] at this; exact this
  have b25 := cap_blue n h d25 n25; rw [common_eq_cX h] at b25
  have g25 : 0 ≤ eS A u p2 p5 := eS_nonneg h u p2 p5
  have b35 := cap_blue n h d35 n35; rw [common_eq_cX h] at b35
  have m35_4 : A u p4 * A p3 p4 * A p5 p4 = 1 := by rw [hu4, e34, f45]; norm_num
  have g35 : 1 ≤ eS A u p3 p5 := by
    have := single_le_sum (f := fun v => A u v * A p3 v * A p5 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p3 v)) (A_nonneg h p5 v)) (mem_univ p4)
    rw [m35_4] at this; exact this
  have hcub : 0 ≤ (3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) + (3 - cX A u p5) := by linarith
  have htc : 0 ≤ 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) + (3 - cX A u p5)) := mul_nonneg (by linarith) hcub
  have id := cycle6_id h hu0 hu1 hu2 hu3 hu4 hu5 t
  rw [id]; linarith

set_option maxHeartbeats 1000000 in
/-- The equality case of the cycle row at `r = 6`: if `B_6 = 0`, every pair of the cycle is
tight, every vertex outside `N[u]` sees `t` or `t + 1` vertices of the cycle, and (for `t > 0`) every vertex of the
cycle has local degree `3`. -/
theorem cycle6_eq (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 p4 p5 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (hu4 : A u p4 = 1) (hu5 : A u p5 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (e34 : A p3 p4 = 1) (e45 : A p4 p5 = 1) (e50 : A p5 p0 = 1) (n02 : A p0 p2 = 0) (n03 : A p0 p3 = 0) (n04 : A p0 p4 = 0) (n13 : A p1 p3 = 0) (n14 : A p1 p4 = 0) (n15 : A p1 p5 = 0) (n24 : A p2 p4 = 0) (n25 : A p2 p5 = 0) (n35 : A p3 p5 = 0) (d02 : p0 ≠ p2) (d03 : p0 ≠ p3) (d04 : p0 ≠ p4) (d13 : p1 ≠ p3) (d14 : p1 ≠ p4) (d15 : p1 ≠ p5) (d24 : p2 ≠ p4) (d25 : p2 ≠ p5) (d35 : p3 ≠ p5) {t : ℤ} (ht0 : 0 ≤ t)
    (hB : cycB n N (deg A u) 6 (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4 + deg A p5) t = 0) :
    cX A p0 p1 = 3 ∧ cX A p1 p2 = 3 ∧ cX A p2 p3 = 3 ∧ cX A p3 p4 = 3 ∧ cX A p4 p5 = 3 ∧ cX A p0 p5 = 3 ∧
      deg A p0 + deg A p2 - ((N : ℤ) - 1 - n) = cX A p0 p2 ∧ deg A p0 + deg A p3 - ((N : ℤ) - 1 - n) = cX A p0 p3 ∧ deg A p0 + deg A p4 - ((N : ℤ) - 1 - n) = cX A p0 p4 ∧ deg A p1 + deg A p3 - ((N : ℤ) - 1 - n) = cX A p1 p3 ∧ deg A p1 + deg A p4 - ((N : ℤ) - 1 - n) = cX A p1 p4 ∧ deg A p1 + deg A p5 - ((N : ℤ) - 1 - n) = cX A p1 p5 ∧ deg A p2 + deg A p4 - ((N : ℤ) - 1 - n) = cX A p2 p4 ∧ deg A p2 + deg A p5 - ((N : ℤ) - 1 - n) = cX A p2 p5 ∧ deg A p3 + deg A p5 - ((N : ℤ) - 1 - n) = cX A p3 p5 ∧
      (0 < t → cX A u p0 = 3 ∧ cX A u p1 = 3 ∧ cX A u p2 = 3 ∧ cX A u p3 = 3 ∧ cX A u p4 = 3 ∧ cX A u p5 = 3) ∧
      (∀ w, w ≠ u → A u w = 0 → (A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) = t ∨ (A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) = t + 1) := by
  have f01 : A p1 p0 = 1 := by rw [h.symm]; exact e01
  have f12 : A p2 p1 = 1 := by rw [h.symm]; exact e12
  have f23 : A p3 p2 = 1 := by rw [h.symm]; exact e23
  have f34 : A p4 p3 = 1 := by rw [h.symm]; exact e34
  have f45 : A p5 p4 = 1 := by rw [h.symm]; exact e45
  have f50 : A p0 p5 = 1 := by rw [h.symm]; exact e50
  have hsc : 0 ≤ ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t - 1)) := sum_nonneg (fun w _ => mul_nonneg (Iu_nonneg h u w) (consec_nonneg _))
  have c0 := h.red_cap u p0 hu0; rw [common_eq_cX h] at c0
  have c1 := h.red_cap u p1 hu1; rw [common_eq_cX h] at c1
  have c2 := h.red_cap u p2 hu2; rw [common_eq_cX h] at c2
  have c3 := h.red_cap u p3 hu3; rw [common_eq_cX h] at c3
  have c4 := h.red_cap u p4 hu4; rw [common_eq_cX h] at c4
  have c5 := h.red_cap u p5 hu5; rw [common_eq_cX h] at c5
  have r01 := h.red_cap p0 p1 e01; rw [common_eq_cX h] at r01
  have q01 := eS_nonneg h u p0 p1
  have r12 := h.red_cap p1 p2 e12; rw [common_eq_cX h] at r12
  have q12 := eS_nonneg h u p1 p2
  have r23 := h.red_cap p2 p3 e23; rw [common_eq_cX h] at r23
  have q23 := eS_nonneg h u p2 p3
  have r34 := h.red_cap p3 p4 e34; rw [common_eq_cX h] at r34
  have q34 := eS_nonneg h u p3 p4
  have r45 := h.red_cap p4 p5 e45; rw [common_eq_cX h] at r45
  have q45 := eS_nonneg h u p4 p5
  have r05 := h.red_cap p0 p5 f50; rw [common_eq_cX h] at r05
  have q05 := eS_nonneg h u p0 p5
  have b02 := cap_blue n h d02 n02; rw [common_eq_cX h] at b02
  have m02_1 : A u p1 * A p0 p1 * A p2 p1 = 1 := by rw [hu1, e01, f12]; norm_num
  have g02 : 1 ≤ eS A u p0 p2 := by
    have := single_le_sum (f := fun v => A u v * A p0 v * A p2 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p0 v)) (A_nonneg h p2 v)) (mem_univ p1)
    rw [m02_1] at this; exact this
  have b03 := cap_blue n h d03 n03; rw [common_eq_cX h] at b03
  have g03 : 0 ≤ eS A u p0 p3 := eS_nonneg h u p0 p3
  have b04 := cap_blue n h d04 n04; rw [common_eq_cX h] at b04
  have m04_5 : A u p5 * A p0 p5 * A p4 p5 = 1 := by rw [hu5, f50, e45]; norm_num
  have g04 : 1 ≤ eS A u p0 p4 := by
    have := single_le_sum (f := fun v => A u v * A p0 v * A p4 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p0 v)) (A_nonneg h p4 v)) (mem_univ p5)
    rw [m04_5] at this; exact this
  have b13 := cap_blue n h d13 n13; rw [common_eq_cX h] at b13
  have m13_2 : A u p2 * A p1 p2 * A p3 p2 = 1 := by rw [hu2, e12, f23]; norm_num
  have g13 : 1 ≤ eS A u p1 p3 := by
    have := single_le_sum (f := fun v => A u v * A p1 v * A p3 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p1 v)) (A_nonneg h p3 v)) (mem_univ p2)
    rw [m13_2] at this; exact this
  have b14 := cap_blue n h d14 n14; rw [common_eq_cX h] at b14
  have g14 : 0 ≤ eS A u p1 p4 := eS_nonneg h u p1 p4
  have b15 := cap_blue n h d15 n15; rw [common_eq_cX h] at b15
  have m15_0 : A u p0 * A p1 p0 * A p5 p0 = 1 := by rw [hu0, f01, e50]; norm_num
  have g15 : 1 ≤ eS A u p1 p5 := by
    have := single_le_sum (f := fun v => A u v * A p1 v * A p5 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p1 v)) (A_nonneg h p5 v)) (mem_univ p0)
    rw [m15_0] at this; exact this
  have b24 := cap_blue n h d24 n24; rw [common_eq_cX h] at b24
  have m24_3 : A u p3 * A p2 p3 * A p4 p3 = 1 := by rw [hu3, e23, f34]; norm_num
  have g24 : 1 ≤ eS A u p2 p4 := by
    have := single_le_sum (f := fun v => A u v * A p2 v * A p4 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p2 v)) (A_nonneg h p4 v)) (mem_univ p3)
    rw [m24_3] at this; exact this
  have b25 := cap_blue n h d25 n25; rw [common_eq_cX h] at b25
  have g25 : 0 ≤ eS A u p2 p5 := eS_nonneg h u p2 p5
  have b35 := cap_blue n h d35 n35; rw [common_eq_cX h] at b35
  have m35_4 : A u p4 * A p3 p4 * A p5 p4 = 1 := by rw [hu4, e34, f45]; norm_num
  have g35 : 1 ≤ eS A u p3 p5 := by
    have := single_le_sum (f := fun v => A u v * A p3 v * A p5 v) (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h p3 v)) (A_nonneg h p5 v)) (mem_univ p4)
    rw [m35_4] at this; exact this
  have hcub : 0 ≤ (3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) + (3 - cX A u p5) := by linarith
  have htc : 0 ≤ 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) + (3 - cX A u p5)) := mul_nonneg (by linarith) hcub
  have id := cycle6_id h hu0 hu1 hu2 hu3 hu4 hu5 t
  rw [hB] at id
  have tc0 : 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) + (3 - cX A u p5)) = 0 := by linarith
  have sc0 : ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w) - t - 1)) = 0 := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro tpos
    have z : (3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4) + (3 - cX A u p5) = 0 := by
      rcases mul_eq_zero.mp tc0 with e | e
      · omega
      · exact e
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro w hwu huw
    have z := (sum_eq_zero_iff_of_nonneg (f := fun v => Iu A u v * (((A p0 v + A p1 v + A p2 v + A p3 v + A p4 v + A p5 v) - t) * ((A p0 v + A p1 v + A p2 v + A p3 v + A p4 v + A p5 v) - t - 1))) (fun v _ => mul_nonneg (Iu_nonneg h u v) (consec_nonneg _))).mp sc0 w (mem_univ w)
    rw [Iu_out hwu huw, one_mul] at z
    rcases mul_eq_zero.mp z with e | e
    · left; linarith
    · right; linarith

end LeapsInBounds.Proofs.BookRamseyRow4
