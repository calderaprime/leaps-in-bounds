module

public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Pages

@[expose] public section

/-!
# The row `m = 4`: Cycles

The cycle rows for `r = 4, 5` and the girth consequences `no_c4`, `no_c5`. Notation: a root `u` of maximum degree `k`, `H` the red graph on `N(u)`, `q_x = c_ux`, `a_x = k - d_x`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {b : ℤ} {n : ℤ}

/-- The indicator of `Y = V ∖ N[u]`. -/
def Iu (A : Fin N → Fin N → ℤ) (u w : Fin N) : ℤ := if w = u then 0 else 1 - A u w

theorem Iu_nonneg (h : Avoiding 3 b A) (u w : Fin N) : 0 ≤ Iu A u w := by
  unfold Iu
  by_cases e : w = u
  · simp only [e, ↓reduceIte, le_refl]
  · simp only [e, ↓reduceIte]
    rcases h.binary u w with a | a <;> rw [a] <;> norm_num

theorem Iu_out {u w : Fin N} (hwu : w ≠ u) (huw : A u w = 0) : Iu A u w = 1 := by
  simp only [Iu, hwu, ↓reduceIte, huw, sub_zero]

theorem consec_nonneg (m : ℤ) : 0 ≤ m * (m - 1) := by
  rcases le_or_gt m 0 with e | e <;> nlinarith

/-- `|Y| = N - 1 - d_u`. -/
theorem sumI (h : Avoiding 3 b A) (u : Fin N) : ∑ w, Iu A u w = (N : ℤ) - 1 - deg A u := by
  have pt : ∀ w, Iu A u w = 1 - (if w = u then 1 else 0) - A u w := by
    intro w; unfold Iu
    by_cases e : w = u
    · subst e; simp only [↓reduceIte, h.loopless]; norm_num
    · simp only [e, ↓reduceIte]; ring
  rw [sum_congr rfl (fun w _ => pt w), sum_sub_distrib, sum_sub_distrib, sum_ite_eq']
  simp [deg]

/-- `|N(x) ∩ Y| = d_x - A_xu - c_ux`. -/
theorem sumIA (h : Avoiding 3 b A) (u x : Fin N) : ∑ w, Iu A u w * A x w = deg A x - A x u - cX A u x := by
  have pt : ∀ w, Iu A u w * A x w = A x w - (if w = u then A x w else 0) - A u w * A x w := by
    intro w; unfold Iu
    by_cases e : w = u
    · subst e; simp only [↓reduceIte, h.loopless]; ring
    · simp only [e, ↓reduceIte]; ring
  rw [sum_congr rfl (fun w _ => pt w), sum_sub_distrib, sum_sub_distrib, sum_ite_eq']
  simp [deg, cX]

/-- `|N(x) ∩ N(y) ∩ Y| = c_xy - A_xu A_yu - e`, where `e = eS A u x y` counts the common neighbours in `N(u)`. -/
theorem ycnt_eq (h : Avoiding 3 b A) (u x y : Fin N) :
    ∑ w, Iu A u w * A x w * A y w = cX A x y - A x u * A y u - eS A u x y := by
  have pt : ∀ w, Iu A u w * A x w * A y w =
      A x w * A y w - (if w = u then A x w * A y w else 0) - A u w * A x w * A y w := by
    intro w; unfold Iu
    by_cases e : w = u
    · subst e; simp only [↓reduceIte, h.loopless]; ring
    · simp only [e, ↓reduceIte]; ring
  rw [sum_congr rfl (fun w _ => pt w), sum_sub_distrib, sum_sub_distrib, sum_ite_eq']
  simp [cX, eS]

/-- `B_r`, with `D` the degree sum on the cycle: `2r + 2(r - 3)D - r(r - 3)(b + 1) - 2tD + 8tr +
t(t + 1)s`, `b = N - 1 - n`, `s = N - 1 - k`. -/
def cycB (n N k r D t : ℤ) : ℤ :=
  2 * r + 2 * (r - 3) * D - r * (r - 3) * ((N - 1 - n) + 1) - 2 * t * D + 8 * t * r + t * (t + 1) * (N - 1 - k)

/-- `B_r` is affine in `D` with slope `2(r - 3 - t)`. -/
theorem cycB_D (n N k r D t : ℤ) : cycB n N k r D t = cycB n N k r (r * k) t - 2 * (r - 3 - t) * (r * k - D) := by
  unfold cycB; ring

/-- The cycle row at `r = 4` as an exact identity: `B_4` is the sum of its slack terms.
`p0, p1, p2, p3` are vertices of `N(u)`; the identity needs nothing else. -/
theorem cycle4_id (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (t : ℤ) :
    cycB n N (deg A u) 4 (deg A p0 + deg A p1 + deg A p2 + deg A p3) t =
      ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w) - t - 1)) + 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3)) + 2 * ((3 - cX A p0 p1 + eS A u p0 p1) + (3 - cX A p1 p2 + eS A u p1 p2) + (3 - cX A p2 p3 + eS A u p2 p3) + (3 - cX A p0 p3 + eS A u p0 p3)) + 2 * ((deg A p0 + deg A p2 - ((N : ℤ) - 1 - n) - cX A p0 p2 + eS A u p0 p2 - 2) + (deg A p1 + deg A p3 - ((N : ℤ) - 1 - n) - cX A p1 p3 + eS A u p1 p3 - 2)) := by
  have a0 : A p0 u = 1 := by rw [h.symm]; exact hu0
  have a1 : A p1 u = 1 := by rw [h.symm]; exact hu1
  have a2 : A p2 u = 1 := by rw [h.symm]; exact hu2
  have a3 : A p3 u = 1 := by rw [h.symm]; exact hu3
  have yc := fun x y => ycnt_eq h u x y
  have sa := fun x => sumIA h u x
  have si := sumI h u
  have pt : ∀ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w) - t - 1)) =
      2 * (Iu A u w * A p0 w * A p1 w + Iu A u w * A p0 w * A p2 w + Iu A u w * A p0 w * A p3 w + Iu A u w * A p1 w * A p2 w + Iu A u w * A p1 w * A p3 w + Iu A u w * A p2 w * A p3 w) - 2 * t * (Iu A u w * A p0 w + Iu A u w * A p1 w + Iu A u w * A p2 w + Iu A u w * A p3 w) + t * (t + 1) * Iu A u w := by
    intro w
    have s0 := A_sq h p0 w
    have s1 := A_sq h p1 w
    have s2 := A_sq h p2 w
    have s3 := A_sq h p3 w
    linear_combination (Iu A u w) * (s0 + s1 + s2 + s3)
  rw [sum_congr rfl (fun w _ => pt w)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, yc, sa, si]
  simp only [a0, a1, a2, a3]
  unfold cycB
  ring

/-- The cycle row at `r = 4`: for an induced `4`-cycle `p0, p1, p2, p3` of the red graph on
`N(u)` and `t ≥ 0`, `B_4 ≥ 0`. -/
theorem cycle4_row (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (e30 : A p3 p0 = 1) (n02 : A p0 p2 = 0) (n13 : A p1 p3 = 0) (d02 : p0 ≠ p2) (d13 : p1 ≠ p3) {t : ℤ} (ht0 : 0 ≤ t) :
    0 ≤ cycB n N (deg A u) 4 (deg A p0 + deg A p1 + deg A p2 + deg A p3) t := by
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
  rw [id]; linarith

/-- The cycle row at `r = 5` as an exact identity: `B_5` is the sum of its slack terms.
`p0, p1, p2, p3, p4` are vertices of `N(u)`; the identity needs nothing else. -/
theorem cycle5_id (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 p4 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (hu4 : A u p4 = 1) (t : ℤ) :
    cycB n N (deg A u) 5 (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4) t =
      ∑ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) - t - 1)) + 2 * t * ((3 - cX A u p0) + (3 - cX A u p1) + (3 - cX A u p2) + (3 - cX A u p3) + (3 - cX A u p4)) + 2 * ((3 - cX A p0 p1 + eS A u p0 p1) + (3 - cX A p1 p2 + eS A u p1 p2) + (3 - cX A p2 p3 + eS A u p2 p3) + (3 - cX A p3 p4 + eS A u p3 p4) + (3 - cX A p0 p4 + eS A u p0 p4)) + 2 * ((deg A p0 + deg A p2 - ((N : ℤ) - 1 - n) - cX A p0 p2 + eS A u p0 p2 - 1) + (deg A p0 + deg A p3 - ((N : ℤ) - 1 - n) - cX A p0 p3 + eS A u p0 p3 - 1) + (deg A p1 + deg A p3 - ((N : ℤ) - 1 - n) - cX A p1 p3 + eS A u p1 p3 - 1) + (deg A p1 + deg A p4 - ((N : ℤ) - 1 - n) - cX A p1 p4 + eS A u p1 p4 - 1) + (deg A p2 + deg A p4 - ((N : ℤ) - 1 - n) - cX A p2 p4 + eS A u p2 p4 - 1)) := by
  have a0 : A p0 u = 1 := by rw [h.symm]; exact hu0
  have a1 : A p1 u = 1 := by rw [h.symm]; exact hu1
  have a2 : A p2 u = 1 := by rw [h.symm]; exact hu2
  have a3 : A p3 u = 1 := by rw [h.symm]; exact hu3
  have a4 : A p4 u = 1 := by rw [h.symm]; exact hu4
  have yc := fun x y => ycnt_eq h u x y
  have sa := fun x => sumIA h u x
  have si := sumI h u
  have pt : ∀ w, Iu A u w * (((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) - t) * ((A p0 w + A p1 w + A p2 w + A p3 w + A p4 w) - t - 1)) =
      2 * (Iu A u w * A p0 w * A p1 w + Iu A u w * A p0 w * A p2 w + Iu A u w * A p0 w * A p3 w + Iu A u w * A p0 w * A p4 w + Iu A u w * A p1 w * A p2 w + Iu A u w * A p1 w * A p3 w + Iu A u w * A p1 w * A p4 w + Iu A u w * A p2 w * A p3 w + Iu A u w * A p2 w * A p4 w + Iu A u w * A p3 w * A p4 w) - 2 * t * (Iu A u w * A p0 w + Iu A u w * A p1 w + Iu A u w * A p2 w + Iu A u w * A p3 w + Iu A u w * A p4 w) + t * (t + 1) * Iu A u w := by
    intro w
    have s0 := A_sq h p0 w
    have s1 := A_sq h p1 w
    have s2 := A_sq h p2 w
    have s3 := A_sq h p3 w
    have s4 := A_sq h p4 w
    linear_combination (Iu A u w) * (s0 + s1 + s2 + s3 + s4)
  rw [sum_congr rfl (fun w _ => pt w)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, yc, sa, si]
  simp only [a0, a1, a2, a3, a4]
  unfold cycB
  ring

/-- The cycle row at `r = 5`: for an induced `5`-cycle `p0, p1, p2, p3, p4` of the red graph on
`N(u)` and `t ≥ 0`, `B_5 ≥ 0`. -/
theorem cycle5_row (h : Avoiding 3 (n - 1) A) {u p0 p1 p2 p3 p4 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (hu4 : A u p4 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (e34 : A p3 p4 = 1) (e40 : A p4 p0 = 1) (n02 : A p0 p2 = 0) (n03 : A p0 p3 = 0) (n13 : A p1 p3 = 0) (n14 : A p1 p4 = 0) (n24 : A p2 p4 = 0) (d02 : p0 ≠ p2) (d03 : p0 ≠ p3) (d13 : p1 ≠ p3) (d14 : p1 ≠ p4) (d24 : p2 ≠ p4) {t : ℤ} (ht0 : 0 ≤ t) :
    0 ≤ cycB n N (deg A u) 5 (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4) t := by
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
  rw [id]; linarith

/-- No induced `4`-cycle in `H` when `B_4 < 0` (at `t = 1`, where `B_4` does not depend on the degrees). -/
theorem no_c4 (h : Avoiding 3 (n - 1) A) {u : Fin N} (hn4 : ∀ D, cycB n N (deg A u) 4 D 1 < 0) {p0 p1 p2 p3 : Fin N}
    (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1) (e01 : A p0 p1 = 1)
    (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (e30 : A p3 p0 = 1) (n02 : A p0 p2 = 0) (n13 : A p1 p3 = 0)
    (d02 : p0 ≠ p2) (d13 : p1 ≠ p3) : False := by
  have := cycle4_row h hu0 hu1 hu2 hu3 e01 e12 e23 e30 n02 n13 d02 d13 (t := 1) (by norm_num)
  linarith [hn4 (deg A p0 + deg A p1 + deg A p2 + deg A p3)]

/-- No induced `5`-cycle in `H` when `B_5 < 0` (at `t = 2`, where `B_5` does not depend on the degrees). -/
theorem no_c5 (h : Avoiding 3 (n - 1) A) {u : Fin N} (hn5 : ∀ D, cycB n N (deg A u) 5 D 2 < 0)
    {p0 p1 p2 p3 p4 : Fin N} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1) (hu3 : A u p3 = 1)
    (hu4 : A u p4 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (e34 : A p3 p4 = 1)
    (e40 : A p4 p0 = 1) (n02 : A p0 p2 = 0) (n03 : A p0 p3 = 0) (n13 : A p1 p3 = 0) (n14 : A p1 p4 = 0)
    (n24 : A p2 p4 = 0) (d02 : p0 ≠ p2) (d03 : p0 ≠ p3) (d13 : p1 ≠ p3) (d14 : p1 ≠ p4) (d24 : p2 ≠ p4) :
    False := by
  have := cycle5_row h hu0 hu1 hu2 hu3 hu4 e01 e12 e23 e34 e40 n02 n03 n13 n14 n24 d02 d03 d13 d14 d24 (t := 2)
    (by norm_num)
  linarith [hn5 (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4)]

end LeapsInBounds.Proofs.BookRamseyRow4
