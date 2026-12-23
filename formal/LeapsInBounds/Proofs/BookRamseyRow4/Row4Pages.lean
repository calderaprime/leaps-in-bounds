module

public import LeapsInBounds.Proofs.BookRamseyRow4.Screen

@[expose] public section

/-!
# The row `m = 4`: Pages

The two-page slack identity, tight cubic vertices, the mask count, the pages of an edge of `H` and the handshake in `H`. Notation: a root `u` of maximum degree `k`, `H` the red graph on `N(u)`, `q_x = c_ux`, `a_x = k - d_x`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {b : ℤ} {n : ℤ}

/-- `e_y`: the number of pages of the red edge `ux` adjacent to `y`. -/
def eS (A : Fin N → Fin N → ℤ) (u x y : Fin N) : ℤ := ∑ w, A u w * A x w * A y w

/-- `ρ`: the common red neighbours of `y, z` in `N(u) ∪ N(x)`, other than `u` and `x`. -/
def rhoS (A : Fin N → Fin N → ℤ) (u x y z : Fin N) : ℤ :=
  ∑ w, (A u w + A x w - A u w * A x w) * A y w * A z w - 2

/-- `σ`: the vertices outside `N(u) ∪ N(x)` adjacent to neither `y` nor `z`. -/
def sigS (A : Fin N → Fin N → ℤ) (u x y z : Fin N) : ℤ :=
  ∑ w, (1 - A u w) * (1 - A x w) * (1 - A y w) * (1 - A z w)

/-- The two-page slack identity, as an identity of sums: with `b = N - 1 - n`,
`d_u + d_x + D_uy + D_uz + D_xy + D_xz + D_yz + e_y + e_z + ρ + σ = n + 11 + c_ux`, where `D = 3 - c` on the four
spokes and `D_yz = d_y + d_z - b - c_yz`. -/
theorem two_page_eq (A : Fin N → Fin N → ℤ) (n : ℤ) (u x y z : Fin N) :
    dX A u + dX A x + (3 - cX A u y) + (3 - cX A u z) + (3 - cX A x y) + (3 - cX A x z) +
      (dX A y + dX A z - ((N : ℤ) - 1 - n) - cX A y z) + eS A u x y + eS A u x z + rhoS A u x y z +
      sigS A u x y z = n + 11 + cX A u x := by
  have pt : ∀ w, (1 - A u w) * (1 - A x w) * (1 - A y w) * (1 - A z w) +
      (A u w + A x w - A u w * A x w) * A y w * A z w + A u w * A x w * A y w + A u w * A x w * A z w =
      1 - A u w - A x w + A u w * A x w - A y w + A u w * A y w + A x w * A y w - A z w + A u w * A z w +
        A x w * A z w + A y w * A z w := by
    intro w; ring
  have s := sum_congr rfl (fun w (_ : w ∈ (univ : Finset (Fin N))) => pt w)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at s
  simp only [eS, rhoS, sigS, dX, cX]
  linarith

theorem eS_nonneg (h : Avoiding 3 b A) (u x y : Fin N) : 0 ≤ eS A u x y :=
  sum_nonneg (fun w _ => mul_nonneg (mul_nonneg (A_nonneg h u w) (A_nonneg h x w)) (A_nonneg h y w))

theorem sigS_nonneg (h : Avoiding 3 b A) (u x y z : Fin N) : 0 ≤ sigS A u x y z := by
  unfold sigS
  refine sum_nonneg (fun w _ => ?_)
  rcases h.binary u w with a | a <;> rcases h.binary x w with c | c <;> rcases h.binary y w with d | d <;>
    rcases h.binary z w with e | e <;> rw [a, c, d, e] <;> norm_num

/-- The pointwise term of `ρ` (before the correction `- 2` for `u` and `x`). -/
theorem rho_pt_nonneg (h : Avoiding 3 b A) (u x y z w : Fin N) :
    0 ≤ (A u w + A x w - A u w * A x w) * A y w * A z w := by
  rcases h.binary u w with a | a <;> rcases h.binary x w with c | c <;> rcases h.binary y w with d | d <;>
    rcases h.binary z w with e | e <;> rw [a, c, d, e] <;> norm_num

/-- `ρ ≥ 0`, and more: `ρ` is at least the pointwise term at any third vertex `w ∉ {u, x}`. -/
theorem rhoS_ge (h : Avoiding 3 b A) {u x y z : Fin N} (hux : A u x = 1) (huy : A u y = 1) (huz : A u z = 1)
    (hxy : A x y = 1) (hxz : A x z = 1) (w : Fin N) (hwu : w ≠ u) (hwx : w ≠ x) :
    (A u w + A x w - A u w * A x w) * A y w * A z w ≤ rhoS A u x y z := by
  have ne := red_ne h hux
  have tu : (A u u + A x u - A u u * A x u) * A y u * A z u = 1 := by
    rw [h.loopless, h.symm x u, hux, h.symm y u, huy, h.symm z u, huz]; norm_num
  have tx : (A u x + A x x - A u x * A x x) * A y x * A z x = 1 := by
    rw [h.loopless, hux, h.symm y x, hxy, h.symm z x, hxz]; norm_num
  have sub : ({u, x, w} : Finset (Fin N)) ⊆ univ := subset_univ _
  have := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => rho_pt_nonneg h u x y z v)
  rw [sum_insert (by simp [ne, hwu.symm]), sum_insert (by simp [hwx.symm]), sum_singleton, tu, tx] at this
  unfold rhoS
  linarith

theorem rhoS_nonneg (h : Avoiding 3 b A) {u x y z : Fin N} (hux : A u x = 1) (huy : A u y = 1) (huz : A u z = 1)
    (hxy : A x y = 1) (hxz : A x z = 1) : 0 ≤ rhoS A u x y z := by
  have ne := red_ne h hux
  have tu : (A u u + A x u - A u u * A x u) * A y u * A z u = 1 := by
    rw [h.loopless, h.symm x u, hux, h.symm y u, huy, h.symm z u, huz]; norm_num
  have tx : (A u x + A x x - A u x * A x x) * A y x * A z x = 1 := by
    rw [h.loopless, hux, h.symm y x, hxy, h.symm z x, hxz]; norm_num
  have sub : ({u, x} : Finset (Fin N)) ⊆ univ := subset_univ _
  have := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => rho_pt_nonneg h u x y z v)
  rw [sum_insert (by simp [ne]), sum_singleton, tu, tx] at this
  unfold rhoS
  linarith

/-- The slack terms of for a red edge `ux` with two pages `y, z` that are blue to each other: all are `≥ 0`, and
their sum is `n + 11 + c_ux - d_u - d_x`. -/
theorem two_page_slack (h : Avoiding 3 (n - 1) A) {u x y z : Fin N} (hux : A u x = 1) (huy : A u y = 1)
    (huz : A u z = 1) (hxy : A x y = 1) (hxz : A x z = 1) (hyz : A y z = 0) (hne : y ≠ z) :
    0 ≤ 3 - cX A u y ∧ 0 ≤ 3 - cX A u z ∧ 0 ≤ 3 - cX A x y ∧ 0 ≤ 3 - cX A x z ∧
      0 ≤ deg A y + deg A z - ((N : ℤ) - 1 - n) - cX A y z ∧
      0 ≤ eS A u x y ∧ 0 ≤ eS A u x z ∧ 0 ≤ rhoS A u x y z ∧ 0 ≤ sigS A u x y z ∧
      (3 - cX A u y) + (3 - cX A u z) + (3 - cX A x y) + (3 - cX A x z) +
        (deg A y + deg A z - ((N : ℤ) - 1 - n) - cX A y z) + eS A u x y + eS A u x z + rhoS A u x y z +
        sigS A u x y z = n + 11 + cX A u x - deg A u - deg A x := by
  have c1 := h.red_cap u y huy; have c2 := h.red_cap u z huz
  have c3 := h.red_cap x y hxy; have c4 := h.red_cap x z hxz
  have bl := cap_blue n h hne hyz
  rw [common_eq_cX h] at c1 c2 c3 c4 bl
  have id := two_page_eq A n u x y z
  simp only [← deg_eq_dX] at id
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, eS_nonneg h u x y, eS_nonneg h u x z,
    rhoS_nonneg h hux huy huz hxy hxz, sigS_nonneg h u x y z, by linarith⟩

/-- At a tight cubic edge (`c_ux = 3`, `d_u + d_x = n + 14`) every slack term of vanishes for every pair of
pages blue to each other. -/
theorem tight_pair (h : Avoiding 3 (n - 1) A) {u x y z : Fin N} (hux : A u x = 1) (huy : A u y = 1)
    (huz : A u z = 1) (hxy : A x y = 1) (hxz : A x z = 1) (hyz : A y z = 0) (hne : y ≠ z)
    (hq : cX A u x = 3) (ht : deg A u + deg A x = n + 14) :
    cX A u y = 3 ∧ cX A u z = 3 ∧ cX A x y = 3 ∧ cX A x z = 3 ∧
      deg A y + deg A z - ((N : ℤ) - 1 - n) = cX A y z ∧
      eS A u x y = 0 ∧ eS A u x z = 0 ∧ rhoS A u x y z = 0 ∧ sigS A u x y z = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, s⟩ := two_page_slack h hux huy huz hxy hxz hyz hne
  rw [hq] at s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Closure: at a tight cubic edge `ux`, if two pages `y, z` are adjacent, then every third page `w`
is adjacent to `y` (so the pages are pairwise nonadjacent or a triangle). -/
theorem tight_pages_closed (h : Avoiding 3 (n - 1) A) {u x y z w : Fin N} (hux : A u x = 1) (huy : A u y = 1)
    (huz : A u z = 1) (huw : A u w = 1) (hxy : A x y = 1) (hxz : A x z = 1) (hxw : A x w = 1) (hyz : A y z = 1)
    (hwy : w ≠ y) (hq : cX A u x = 3) (ht : deg A u + deg A x = n + 14) : A w y = 1 := by
  rcases h.binary w y with e | e
  · exfalso
    obtain ⟨-, -, -, -, -, -, ez, -, -⟩ := tight_pair h hux huw huy hxw hxy e hwy hq ht
    -- `z` is a page of `ux` adjacent to `y`, so `e_y ≥ 1`
    have hz1 : A u z * A x z * A y z = 1 := by rw [huz, hxz, hyz]; norm_num
    have : A u z * A x z * A y z ≤ eS A u x y :=
      single_le_sum (f := fun v => A u v * A x v * A y v)
        (fun v _ => mul_nonneg (mul_nonneg (A_nonneg h u v) (A_nonneg h x v)) (A_nonneg h y v)) (mem_univ z)
    linarith
  · exact e

/-- The pair term at `w` for two `H`-neighbours `y, z` of `x`: `1` when both have the same membership in `N(w)` as
`x`. Summed over the three pairs it is `C(m_x(w), 2)`. -/
def pairT (A : Fin N → Fin N → ℤ) (x y z w : Fin N) : ℤ :=
  A x w * A y w * A z w + (1 - A x w) * (1 - A y w) * (1 - A z w)

/-- One pair of: `∑_{w ∉ N[u]} [y, z same membership as x] ≤ ρ_yz + σ_yz`. -/
theorem pair_le (h : Avoiding 3 (n - 1) A) {u x y z : Fin N} (hux : A u x = 1) (huy : A u y = 1)
    (huz : A u z = 1) (hxy : A x y = 1) (hxz : A x z = 1) :
    ∑ w, (if w = u then 0 else (1 - A u w) * pairT A x y z w) ≤ rhoS A u x y z + sigS A u x y z := by
  have ne := red_ne h hux
  let g : Fin N → ℤ := fun w => (A u w + A x w - A u w * A x w) * A y w * A z w +
    (1 - A u w) * (1 - A x w) * (1 - A y w) * (1 - A z w) - (if w = u then 1 else 0) - (if w = x then 1 else 0)
  have pt : ∀ w, (if w = u then 0 else (1 - A u w) * pairT A x y z w) ≤ g w := by
    intro w
    simp only [g, pairT]
    by_cases e1 : w = u
    · subst e1
      have hx : ¬ w = x := ne
      simp only [hx, ↓reduceIte, h.loopless, h.symm x w, hux, h.symm y w, huy, h.symm z w, huz]
      norm_num
    by_cases e2 : w = x
    · subst e2
      simp only [e1, ↓reduceIte, hux, h.loopless, h.symm y w, hxy, h.symm z w, hxz]
      norm_num
    simp only [e1, e2, ↓reduceIte]
    rcases h.binary u w with a | a <;> rcases h.binary x w with c | c <;> rcases h.binary y w with d | d <;>
      rcases h.binary z w with e | e <;> rw [a, c, d, e] <;> norm_num
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  have hg : ∑ w, g w = rhoS A u x y z + sigS A u x y z := by
    simp only [g, rhoS, sigS, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    ring
  linarith

/-- The mask count: let `ux` be a red edge with `c_ux = 3`, whose three pages `p₁, p₂, p₃` are
pairwise blue. Then `∑_{w ∉ N[u]} C(m_x(w), 2) ≤ 3 (n + 14 - d_u - d_x)`, where the left side is written as the sum
of the three pair terms. -/
theorem mask_count (h : Avoiding 3 (n - 1) A) {u x p₁ p₂ p₃ : Fin N} (hux : A u x = 1)
    (hu1 : A u p₁ = 1) (hu2 : A u p₂ = 1) (hu3 : A u p₃ = 1) (hx1 : A x p₁ = 1) (hx2 : A x p₂ = 1)
    (hx3 : A x p₃ = 1) (h12 : A p₁ p₂ = 0) (h13 : A p₁ p₃ = 0) (h23 : A p₂ p₃ = 0)
    (n12 : p₁ ≠ p₂) (n13 : p₁ ≠ p₃) (n23 : p₂ ≠ p₃) (hq : cX A u x = 3) :
    ∑ w, (if w = u then 0 else
      (1 - A u w) * (pairT A x p₁ p₂ w + pairT A x p₁ p₃ w + pairT A x p₂ p₃ w)) ≤
      3 * (n + 14 - deg A u - deg A x) := by
  have s12 := two_page_slack h hux hu1 hu2 hx1 hx2 h12 n12
  have s13 := two_page_slack h hux hu1 hu3 hx1 hx3 h13 n13
  have s23 := two_page_slack h hux hu2 hu3 hx2 hx3 h23 n23
  have b12 : rhoS A u x p₁ p₂ + sigS A u x p₁ p₂ ≤ n + 14 - deg A u - deg A x := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, s⟩ := s12; rw [hq] at s; linarith
  have b13 : rhoS A u x p₁ p₃ + sigS A u x p₁ p₃ ≤ n + 14 - deg A u - deg A x := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, s⟩ := s13; rw [hq] at s; linarith
  have b23 : rhoS A u x p₂ p₃ + sigS A u x p₂ p₃ ≤ n + 14 - deg A u - deg A x := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, s⟩ := s23; rw [hq] at s; linarith
  have l12 := pair_le h hux hu1 hu2 hx1 hx2
  have l13 := pair_le h hux hu1 hu3 hx1 hx3
  have l23 := pair_le h hux hu2 hu3 hx2 hx3
  have split : ∀ w, (if w = u then 0 else
      (1 - A u w) * (pairT A x p₁ p₂ w + pairT A x p₁ p₃ w + pairT A x p₂ p₃ w)) =
      (if w = u then 0 else (1 - A u w) * pairT A x p₁ p₂ w) +
      (if w = u then 0 else (1 - A u w) * pairT A x p₁ p₃ w) +
      (if w = u then 0 else (1 - A u w) * pairT A x p₂ p₃ w) := by
    intro w; split_ifs <;> ring
  rw [sum_congr rfl (fun w _ => split w), sum_add_distrib, sum_add_distrib]
  linarith

theorem pages_filter (h : Avoiding 3 b A) (u x : Fin N) :
    ((univ.filter (fun w => A u w = 1 ∧ A x w = 1)).card : ℤ) = cX A u x := by
  classical
  have pt : ∀ w, A u w * A x w = if (A u w = 1 ∧ A x w = 1) then 1 else 0 := by
    intro w
    rcases h.binary u w with a | a <;> rcases h.binary x w with c | c <;> simp [a, c]
  rw [cX, sum_congr rfl (fun w _ => pt w), sum_boole]

/-- The three pages of a red edge `ux` with `c_ux = 3`. -/
theorem pages3 (h : Avoiding 3 b A) {u x : Fin N} (hq : cX A u x = 3) :
    ∃ p1 p2 p3, A u p1 = 1 ∧ A x p1 = 1 ∧ A u p2 = 1 ∧ A x p2 = 1 ∧ A u p3 = 1 ∧ A x p3 = 1 ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧ ∀ w, A u w = 1 → A x w = 1 → w = p1 ∨ w = p2 ∨ w = p3 := by
  classical
  have hc : (univ.filter (fun w => A u w = 1 ∧ A x w = 1)).card = 3 := by
    have := pages_filter h u x; rw [hq] at this; exact_mod_cast this
  obtain ⟨p1, p2, p3, n12, n13, n23, hs⟩ := card_eq_three.mp hc
  have mem : ∀ w, (A u w = 1 ∧ A x w = 1) ↔ (w = p1 ∨ w = p2 ∨ w = p3) := by
    intro w; have := Finset.ext_iff.mp hs w; simpa using this
  obtain ⟨a1, c1⟩ := (mem p1).mpr (Or.inl rfl)
  obtain ⟨a2, c2⟩ := (mem p2).mpr (Or.inr (Or.inl rfl))
  obtain ⟨a3, c3⟩ := (mem p3).mpr (Or.inr (Or.inr rfl))
  exact ⟨p1, p2, p3, a1, c1, a2, c2, a3, c3, n12, n13, n23, fun w hu hx => (mem w).mp ⟨hu, hx⟩⟩

/-- The two pages of a red edge `ux` with `c_ux = 2`. -/
theorem pages2 (h : Avoiding 3 b A) {u x : Fin N} (hq : cX A u x = 2) :
    ∃ p1 p2, A u p1 = 1 ∧ A x p1 = 1 ∧ A u p2 = 1 ∧ A x p2 = 1 ∧ p1 ≠ p2 := by
  classical
  have hc : (univ.filter (fun w => A u w = 1 ∧ A x w = 1)).card = 2 := by
    have := pages_filter h u x; rw [hq] at this; exact_mod_cast this
  obtain ⟨p1, p2, n12, hs⟩ := card_eq_two.mp hc
  have mem : ∀ w, (A u w = 1 ∧ A x w = 1) ↔ (w = p1 ∨ w = p2) := by
    intro w; have := Finset.ext_iff.mp hs w; simpa using this
  obtain ⟨a1, c1⟩ := (mem p1).mpr (Or.inl rfl)
  obtain ⟨a2, c2⟩ := (mem p2).mpr (Or.inr rfl)
  exact ⟨p1, p2, a1, c1, a2, c2, n12⟩

/-- The handshake in `H`: the sum of the local degrees is even. -/
theorem local_even (h : Avoiding 3 b A) (u : Fin N) : Even (∑ v, A u v * cX A u v) := by
  have e : ∑ v, A u v * cX A u v = ∑ v, ∑ w, A u v * A u w * A v w := by
    apply sum_congr rfl; intro v _; rw [cX, mul_sum]; apply sum_congr rfl; intro w _; ring
  have pt : ∀ v w, A u v * A u w * A v w =
      (if v < w then A u v * A u w * A v w else 0) + (if w < v then A u w * A u v * A w v else 0) := by
    intro v w
    rcases lt_trichotomy v w with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · subst heq; simp [h.loopless]
    · simp only [not_lt.mpr hgt.le, hgt, ↓reduceIte, h.symm v w]; ring
  have two : ∑ v, ∑ w, A u v * A u w * A v w =
      2 * ∑ v, ∑ w, (if v < w then A u v * A u w * A v w else 0) := by
    rw [sum_congr rfl (fun v _ => sum_congr rfl (fun w _ => pt v w))]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun v w => if w < v then A u w * A u v * A w v else 0)]
    ring
  exact ⟨∑ v, ∑ w, (if v < w then A u v * A u w * A v w else 0), by rw [e, two]; ring⟩

end LeapsInBounds.Proofs.BookRamseyRow4
