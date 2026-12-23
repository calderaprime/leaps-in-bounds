module

public import LeapsInBounds.Proofs.BookRamseyRow4.RootedRow

@[expose] public section

/-!
# The row `m = 4`: the local degree bounds used by the screen

For a colouring with no red `B_4` and no blue `B_n` (`Avoiding 3 (n - 1) A`):
* `cap_blue`: a blue pair `xy` has red codegree at most `d_x + d_y - (N - 1 - n)`;
* `tri_sum`: `d_x + d_y + d_z - c_xy - c_yz - c_xz ≤ N` for any three vertices;
* `k4_sum`: a red `K_4` has degree sum at most `N + 14`;
* `two_page_bound`: for a red edge `ox` with two pages `y, z` that are blue
  to each other, `d_o + d_x ≤ n + 5 + c_ox + c_oy + c_oz`;
* `lp3`, `lp3max`, `lp2`: the greedy bounds for the linear programs of the triangle and edge scores.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {r b : ℤ}

theorem cap_blue (n : ℤ) (h : Avoiding 3 (n - 1) A) {x y : Fin N} (hne : x ≠ y) (hxy : A x y = 0) :
    common A x y ≤ deg A x + deg A y - ((N : ℤ) - 1 - n) := by
  have := deficit_nonnegative h x y
  unfold deficit at this
  rw [hxy] at this
  simp only [hne, ite_false] at this
  linarith

/-- Inclusion–exclusion on three red neighbourhoods. -/
theorem tri_sum (h : Avoiding r b A) (x y z : Fin N) :
    deg A x + deg A y + deg A z - common A x y - common A y z - common A x z ≤ (N : ℤ) := by
  have pt : ∀ w, A x w + A y w + A z w - A x w * A y w - A y w * A z w - A x w * A z w ≤ 1 := by
    intro w
    rcases h.binary x w with e1 | e1 <;> rcases h.binary y w with e2 | e2 <;>
      rcases h.binary z w with e3 | e3 <;> rw [e1, e2, e3] <;> norm_num
  have hs := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hs
  rw [common_eq_cX h, common_eq_cX h, common_eq_cX h]
  simp only [deg, cX]
  linarith

/-- The pointwise slack of the `K_4` count: `1 + (pairs) - (adjacencies)` at `w`. -/
def k4g (A : Fin N → Fin N → ℤ) (a c d e w : Fin N) : ℤ :=
  1 + (A a w * A c w + A a w * A d w + A a w * A e w + A c w * A d w + A c w * A e w + A d w * A e w) -
    (A a w + A c w + A d w + A e w)

/-- With page cap 3, a red `K_4` has degree sum at most `N + 14`. -/
theorem k4_sum (h : Avoiding 3 b A) {a c d e : Fin N} (hac : A a c = 1) (had : A a d = 1) (hae : A a e = 1)
    (hcd : A c d = 1) (hce : A c e = 1) (hde : A d e = 1) :
    deg A a + deg A c + deg A d + deg A e ≤ (N : ℤ) + 14 := by
  have ne : ∀ {u v : Fin N}, A u v = 1 → u ≠ v := fun huv e => by rw [e, h.loopless] at huv; norm_num at huv
  have g0 : ∀ w, 0 ≤ k4g A a c d e w := by
    intro w
    simp only [k4g]
    rcases h.binary a w with e1 | e1 <;> rcases h.binary c w with e2 | e2 <;>
      rcases h.binary d w with e3 | e3 <;> rcases h.binary e w with e4 | e4 <;>
      rw [e1, e2, e3, e4] <;> norm_num
  have hca : A c a = 1 := by rw [h.symm]; exact hac
  have hda : A d a = 1 := by rw [h.symm]; exact had
  have hea : A e a = 1 := by rw [h.symm]; exact hae
  have hdc : A d c = 1 := by rw [h.symm]; exact hcd
  have hec : A e c = 1 := by rw [h.symm]; exact hce
  have hed : A e d = 1 := by rw [h.symm]; exact hde
  have ga : k4g A a c d e a = 1 := by simp only [k4g, h.loopless, hca, hda, hea]; norm_num
  have gc : k4g A a c d e c = 1 := by simp only [k4g, h.loopless, hac, hdc, hec]; norm_num
  have gd : k4g A a c d e d = 1 := by simp only [k4g, h.loopless, had, hcd, hed]; norm_num
  have ge : k4g A a c d e e = 1 := by simp only [k4g, h.loopless, hae, hce, hde]; norm_num
  have ac := ne hac; have ad := ne had; have ae := ne hae; have cd := ne hcd; have ce := ne hce; have de := ne hde
  have four : (4 : ℤ) ≤ ∑ w, k4g A a c d e w := by
    have sub : ({a, c, d, e} : Finset (Fin N)) ⊆ univ := subset_univ _
    have := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => g0 w)
    rw [sum_insert (by simp [ac, ad, ae]), sum_insert (by simp [cd, ce]), sum_insert (by simp [de]),
      sum_singleton, ga, gc, gd, ge] at this
    linarith
  have expand : ∑ w, k4g A a c d e w = (N : ℤ) + (cX A a c + cX A a d + cX A a e + cX A c d + cX A c e + cX A d e) -
      (deg A a + deg A c + deg A d + deg A e) := by
    simp only [k4g, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, cX, deg]
  have c1 := h.red_cap a c hac; have c2 := h.red_cap a d had; have c3 := h.red_cap a e hae
  have c4 := h.red_cap c d hcd; have c5 := h.red_cap c e hce; have c6 := h.red_cap d e hde
  rw [common_eq_cX h] at c1 c2 c3 c4 c5 c6
  linarith

/-- The two-page bound: a red edge `ox` with two pages `y, z`, blue to each other. -/
theorem two_page_bound (n : ℤ) (h : Avoiding 3 (n - 1) A) {o x y z : Fin N} (hox : A o x = 1) (hoy : A o y = 1)
    (hoz : A o z = 1) (hxy : A x y = 1) (hxz : A x z = 1) (hyz : A y z = 0) (hne : y ≠ z) :
    deg A o + deg A x ≤ n + 5 + common A o x + common A o y + common A o z := by
  have tp := two_page A h.symm h.binary h.loopless hox hoy hxy hoz hxz
  rw [hyz] at tp
  have bl := cap_blue n h hne hyz
  have r1 := h.red_cap x y hxy
  have r2 := h.red_cap x z hxz
  rw [common_eq_cX h] at bl r1 r2
  rw [common_eq_cX h, common_eq_cX h, common_eq_cX h]
  have s1 : cX A y o = cX A o y := cX_comm A y o
  have s2 : cX A z o = cX A o z := cX_comm A z o
  have s3 : cX A y x = cX A x y := cX_comm A y x
  have s4 : cX A z x = cX A x z := cX_comm A z x
  simp only [Fintype.card_fin] at tp
  simp only [deg] at bl ⊢
  simp only [dX] at tp
  linarith

/-- The two-page bound with the deficits: a red edge `ox` with two pages `y, z`, blue to each other, has
`d_o + d_x + D_xy + D_xz + D_yz ≤ n + 5 + q_x + q_y + q_z`. -/
theorem two_page_D (n : ℤ) (h : Avoiding 3 (n - 1) A) {o x y z : Fin N} (hox : A o x = 1) (hoy : A o y = 1)
    (hoz : A o z = 1) (hxy : A x y = 1) (hxz : A x z = 1) (hyz : A y z = 0) (hne : y ≠ z) :
    deg A o + deg A x + deficit 3 (n - 1) A x y + deficit 3 (n - 1) A x z + deficit 3 (n - 1) A y z ≤
      n + 5 + common A o x + common A o y + common A o z := by
  have tp := two_page A h.symm h.binary h.loopless hox hoy hxy hoz hxz
  rw [hyz] at tp
  have bl := blue_pair_red_common 3 (n - 1) y z hne hyz
  have r1 := red_common h x y hxy
  have r2 := red_common h x z hxz
  rw [common_eq_cX h] at bl r1 r2
  rw [common_eq_cX h, common_eq_cX h, common_eq_cX h]
  have s1 : cX A y o = cX A o y := cX_comm A y o
  have s2 : cX A z o = cX A o z := cX_comm A z o
  have s3 : cX A y x = cX A x y := cX_comm A y x
  have s4 : cX A z x = cX A x z := cX_comm A z x
  simp only [Fintype.card_fin] at tp
  simp only [deg] at bl ⊢
  simp only [dX] at tp
  linarith

/-- The greedy bound for three variables with sorted slopes. -/
theorem lp3 {k L s1 s2 s3 d1 d2 d3 : ℤ} (h12 : s2 ≤ s1) (h23 : s3 ≤ s2) (h3 : 0 ≤ s3)
    (_hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hk1 : d1 ≤ k) (hk2 : d2 ≤ k) (hk3 : d3 ≤ k)
    (hL : d1 + d2 + d3 ≤ L) : s1 * d1 + s2 * d2 + s3 * d3 ≤ lpVal k L s1 s2 s3 := by
  unfold lpVal
  have m1 : d1 ≤ min k L := le_min hk1 (by linarith)
  have m2 : d1 + d2 ≤ min (2 * k) L := le_min (by linarith) (by linarith)
  have m3 : d1 + d2 + d3 ≤ min (3 * k) L := le_min (by linarith) hL
  nlinarith [mul_le_mul_of_nonneg_left m1 (sub_nonneg.mpr h12), mul_le_mul_of_nonneg_left m2 (sub_nonneg.mpr h23),
    mul_le_mul_of_nonneg_left m3 h3]

/-- The greedy bound for three variables with any nonnegative slopes. -/
theorem lp3max {k L s1 s2 s3 d1 d2 d3 : ℤ} (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hk1 : d1 ≤ k) (hk2 : d2 ≤ k) (hk3 : d3 ≤ k)
    (hL : d1 + d2 + d3 ≤ L) : s1 * d1 + s2 * d2 + s3 * d3 ≤ lpMax k L s1 s2 s3 := by
  unfold lpMax
  rcases le_total s2 s1 with a | a <;> rcases le_total s3 s2 with b' | b' <;> rcases le_total s3 s1 with c | c
  · have := lp3 a b' h3 hd1 hd2 hd3 hk1 hk2 hk3 hL
    exact le_trans this (le_max_of_le_left (le_max_left _ _))
  · have := lp3 a b' h3 hd1 hd2 hd3 hk1 hk2 hk3 hL
    exact le_trans this (le_max_of_le_left (le_max_left _ _))
  · have := lp3 c b' h2 hd1 hd3 hd2 hk1 hk3 hk2 (by linarith)
    exact le_trans (by linarith) (le_max_of_le_left (le_max_right _ _))
  · have := lp3 c a h2 hd3 hd1 hd2 hk3 hk1 hk2 (by linarith)
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · have := lp3 a c h3 hd2 hd1 hd3 hk2 hk1 hk3 (by linarith)
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
  · have := lp3 b' c h1 hd2 hd3 hd1 hk2 hk3 hk1 (by linarith)
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
  · have := lp3 a c h3 hd2 hd1 hd3 hk2 hk1 hk3 (by linarith)
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
  · have := lp3 b' a h1 hd3 hd2 hd1 hk3 hk2 hk1 (by linarith)
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

/-- The greedy bound for two variables with sorted slopes (no lower bounds needed). -/
theorem lp2 {X Y C s1 s2 d1 d2 : ℤ} (h12 : s2 ≤ s1) (h2 : 0 ≤ s2) (hX : d1 ≤ X) (hY : d2 ≤ Y)
    (hC : d1 + d2 ≤ C) : s1 * d1 + s2 * d2 ≤ s1 * X + s2 * min Y (C - X) := by
  have e : s1 * d1 + s2 * d2 = (s1 - s2) * d1 + s2 * (d1 + d2) := by ring
  rcases le_total Y (C - X) with m | m
  · rw [min_eq_left m]
    nlinarith [mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr h12), mul_le_mul_of_nonneg_left hY h2]
  · rw [min_eq_right m]
    nlinarith [mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr h12), mul_le_mul_of_nonneg_left hC h2]

end LeapsInBounds.Proofs.BookRamseyRow4
