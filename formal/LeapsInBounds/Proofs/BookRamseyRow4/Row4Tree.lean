module

public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Cycles

@[expose] public section

/-!
# The row `m = 4`: Tree

The double tree of an edge of `H`; lists of distinct vertices of `H`; exact neighbourhoods; exclusion bounds. Notation: a root `u` of maximum degree `k`, `H` the red graph on `N(u)`, `q_x = c_ux`, `a_x = k - d_x`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {b : ℤ} {n : ℤ}

/-- The two other `H`-neighbours of a cubic vertex `x` with a known `H`-neighbour `y`. -/
theorem nbrs3 (h : Avoiding 3 b A) {u x y : Fin N} (hq : cX A u x = 3) (huy : A u y = 1) (hxy : A x y = 1) :
    ∃ a1 a2, A u a1 = 1 ∧ A x a1 = 1 ∧ A u a2 = 1 ∧ A x a2 = 1 ∧ a1 ≠ a2 ∧ y ≠ a1 ∧ y ≠ a2 := by
  classical
  have pt : ∀ w, A u w * A x w = if (A u w = 1 ∧ A x w = 1) then 1 else 0 := by
    intro w
    rcases h.binary u w with a | a <;> rcases h.binary x w with c | c <;> simp [a, c]
  have hc : ((univ.filter (fun w => A u w = 1 ∧ A x w = 1)).card : ℤ) = 3 := by
    rw [← hq, cX, sum_congr rfl (fun w _ => pt w), sum_boole]
  have hy : y ∈ univ.filter (fun w => A u w = 1 ∧ A x w = 1) := by simp [huy, hxy]
  have h2 : ((univ.filter (fun w => A u w = 1 ∧ A x w = 1)).erase y).card = 2 := by
    rw [card_erase_of_mem hy]; omega
  obtain ⟨a1, a2, ne, hs⟩ := card_eq_two.mp h2
  have m1 : a1 ∈ (univ.filter (fun w => A u w = 1 ∧ A x w = 1)).erase y := by rw [hs]; simp
  have m2 : a2 ∈ (univ.filter (fun w => A u w = 1 ∧ A x w = 1)).erase y := by rw [hs]; simp
  simp only [mem_erase, mem_filter, mem_univ, true_and] at m1 m2
  exact ⟨a1, a2, m1.2.1, m1.2.2, m2.2.1, m2.2.2, ne, fun e => m1.1 e.symm, fun e => m2.1 e.symm⟩

/-- The double tree: let `xy` be an edge of `H`, the `H`-neighbourhoods of `x` and `y`
independent, `x`, `y` and their `H`-neighbours cubic in `H`, and `H` without induced `4`- and `5`-cycles. Then the
depth-two trees on the two sides of `xy` have `2 + 4 + 8 = 14` distinct vertices, all in `H`: the vertices
`x, y`, the other neighbours `a₁, a₂` of `x` and `b₁, b₂` of `y`, and the leaves `l_ij` (of `a_i`) and `m_ij`
(of `b_i`). -/
theorem double_tree (h : Avoiding 3 (n - 1) A) {u x y : Fin N} (hux : A u x = 1) (huy : A u y = 1)
    (hxy : A x y = 1) (hqx : cX A u x = 3) (hqy : cX A u y = 3)
    (cubx : ∀ v, A u v = 1 → A x v = 1 → cX A u v = 3) (cuby : ∀ v, A u v = 1 → A y v = 1 → cX A u v = 3)
    (tx : ∀ p q, A u p = 1 → A u q = 1 → A x p = 1 → A x q = 1 → A p q = 0)
    (ty : ∀ p q, A u p = 1 → A u q = 1 → A y p = 1 → A y q = 1 → A p q = 0)
    (hn4 : ∀ D, cycB n N (deg A u) 4 D 1 < 0) (hn5 : ∀ D, cycB n N (deg A u) 5 D 2 < 0) :
    ∃ a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 : Fin N,
      A x a1 = 1 ∧ A x a2 = 1 ∧ A y b1 = 1 ∧ A y b2 = 1 ∧
      A a1 l11 = 1 ∧ A a1 l12 = 1 ∧ A a2 l21 = 1 ∧ A a2 l22 = 1 ∧
      A b1 m11 = 1 ∧ A b1 m12 = 1 ∧ A b2 m21 = 1 ∧ A b2 m22 = 1 ∧
      (∀ v ∈ [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22], A u v = 1) ∧ [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22].Nodup := by
  have hyx : A y x = 1 := by rw [h.symm]; exact hxy
  obtain ⟨a1, a2, hua1, hxa1, hua2, hxa2, a12, ya1, ya2⟩ := nbrs3 h hqx huy hxy
  obtain ⟨b1, b2, hub1, hyb1, hub2, hyb2, b12, xb1, xb2⟩ := nbrs3 h hqy hux hyx
  obtain ⟨l11, l12, hul11, ha1l11, hul12, ha1l12, l11l12, xl11, xl12⟩ := nbrs3 h (cubx a1 hua1 hxa1) hux (by rw [h.symm]; exact hxa1)
  obtain ⟨l21, l22, hul21, ha2l21, hul22, ha2l22, l21l22, xl21, xl22⟩ := nbrs3 h (cubx a2 hua2 hxa2) hux (by rw [h.symm]; exact hxa2)
  obtain ⟨m11, m12, hum11, hb1m11, hum12, hb1m12, m11m12, ym11, ym12⟩ := nbrs3 h (cuby b1 hub1 hyb1) huy (by rw [h.symm]; exact hyb1)
  obtain ⟨m21, m22, hum21, hb2m21, hum22, hb2m22, m21m22, ym21, ym22⟩ := nbrs3 h (cuby b2 hub2 hyb2) huy (by rw [h.symm]; exact hyb2)
  have nyaa1 : A a1 y = 0 := tx a1 y hua1 huy hxa1 hxy
  have nyaa2 : A a2 y = 0 := tx a2 y hua2 huy hxa2 hxy
  have nxbb1 : A x b1 = 0 := ty x b1 hux hub1 hyx hyb1
  have nxbb2 : A x b2 = 0 := ty x b2 hux hub2 hyx hyb2
  have na12 : A a1 a2 = 0 := tx a1 a2 hua1 hua2 hxa1 hxa2
  have nb12 : A b1 b2 = 0 := ty b1 b2 hub1 hub2 hyb1 hyb2
  have nxl11 : A x l11 = 0 := by
    rcases h.binary x l11 with e | e
    · exact e
    · have := tx a1 l11 hua1 hul11 hxa1 e; rw [this] at ha1l11; norm_num at ha1l11
  have nxl12 : A x l12 = 0 := by
    rcases h.binary x l12 with e | e
    · exact e
    · have := tx a1 l12 hua1 hul12 hxa1 e; rw [this] at ha1l12; norm_num at ha1l12
  have nxl21 : A x l21 = 0 := by
    rcases h.binary x l21 with e | e
    · exact e
    · have := tx a2 l21 hua2 hul21 hxa2 e; rw [this] at ha2l21; norm_num at ha2l21
  have nxl22 : A x l22 = 0 := by
    rcases h.binary x l22 with e | e
    · exact e
    · have := tx a2 l22 hua2 hul22 hxa2 e; rw [this] at ha2l22; norm_num at ha2l22
  have nym11 : A y m11 = 0 := by
    rcases h.binary y m11 with e | e
    · exact e
    · have := ty b1 m11 hub1 hum11 hyb1 e; rw [this] at hb1m11; norm_num at hb1m11
  have nym12 : A y m12 = 0 := by
    rcases h.binary y m12 with e | e
    · exact e
    · have := ty b1 m12 hub1 hum12 hyb1 e; rw [this] at hb1m12; norm_num at hb1m12
  have nym21 : A y m21 = 0 := by
    rcases h.binary y m21 with e | e
    · exact e
    · have := ty b2 m21 hub2 hum21 hyb2 e; rw [this] at hb2m21; norm_num at hb2m21
  have nym22 : A y m22 = 0 := by
    rcases h.binary y m22 with e | e
    · exact e
    · have := ty b2 m22 hub2 hum22 hyb2 e; rw [this] at hb2m22; norm_num at hb2m22
  have naba1b1 : A a1 b1 = 0 := by
    rcases h.binary a1 b1 with e | e
    · exact e
    · exact (no_c4 h hn4 hux hua1 hub1 huy hxa1 e (by rw [h.symm]; exact hyb1) hyx nxbb1 nyaa1 xb1 (Ne.symm ya1)).elim
  have naba1b2 : A a1 b2 = 0 := by
    rcases h.binary a1 b2 with e | e
    · exact e
    · exact (no_c4 h hn4 hux hua1 hub2 huy hxa1 e (by rw [h.symm]; exact hyb2) hyx nxbb2 nyaa1 xb2 (Ne.symm ya1)).elim
  have naba2b1 : A a2 b1 = 0 := by
    rcases h.binary a2 b1 with e | e
    · exact e
    · exact (no_c4 h hn4 hux hua2 hub1 huy hxa2 e (by rw [h.symm]; exact hyb1) hyx nxbb1 nyaa2 xb1 (Ne.symm ya2)).elim
  have naba2b2 : A a2 b2 = 0 := by
    rcases h.binary a2 b2 with e | e
    · exact e
    · exact (no_c4 h hn4 hux hua2 hub2 huy hxa2 e (by rw [h.symm]; exact hyb2) hyx nxbb2 nyaa2 xb2 (Ne.symm ya2)).elim
  have D_x_y : x ≠ y := red_ne h hxy
  have D_x_a1 : x ≠ a1 := red_ne h hxa1
  have D_x_a2 : x ≠ a2 := red_ne h hxa2
  have D_x_b1 : x ≠ b1 := xb1
  have D_x_b2 : x ≠ b2 := xb2
  have D_y_a1 : y ≠ a1 := ya1
  have D_y_a2 : y ≠ a2 := ya2
  have D_y_b1 : y ≠ b1 := red_ne h hyb1
  have D_y_b2 : y ≠ b2 := red_ne h hyb2
  have D_a1_a2 : a1 ≠ a2 := a12
  have D_a1_b1 : a1 ≠ b1 := fun e => by have s := h.symm a1 y; rw [e] at s nyaa1; linarith [hyb1]
  have D_a1_b2 : a1 ≠ b2 := fun e => by have s := h.symm a1 y; rw [e] at s nyaa1; linarith [hyb2]
  have D_a2_b1 : a2 ≠ b1 := fun e => by have s := h.symm a2 y; rw [e] at s nyaa2; linarith [hyb1]
  have D_a2_b2 : a2 ≠ b2 := fun e => by have s := h.symm a2 y; rw [e] at s nyaa2; linarith [hyb2]
  have D_b1_b2 : b1 ≠ b2 := b12
  have D_x_l11 : x ≠ l11 := xl11
  have D_x_l12 : x ≠ l12 := xl12
  have D_x_l21 : x ≠ l21 := xl21
  have D_x_l22 : x ≠ l22 := xl22
  have D_x_m11 : x ≠ m11 := fun e => by have s := h.symm x b1; rw [e] at s nxbb1; linarith [hb1m11]
  have D_x_m12 : x ≠ m12 := fun e => by have s := h.symm x b1; rw [e] at s nxbb1; linarith [hb1m12]
  have D_x_m21 : x ≠ m21 := fun e => by have s := h.symm x b2; rw [e] at s nxbb2; linarith [hb2m21]
  have D_x_m22 : x ≠ m22 := fun e => by have s := h.symm x b2; rw [e] at s nxbb2; linarith [hb2m22]
  have D_y_l11 : y ≠ l11 := fun e => by have s := h.symm a1 y; rw [e] at s nyaa1; linarith [ha1l11]
  have D_y_l12 : y ≠ l12 := fun e => by have s := h.symm a1 y; rw [e] at s nyaa1; linarith [ha1l12]
  have D_y_l21 : y ≠ l21 := fun e => by have s := h.symm a2 y; rw [e] at s nyaa2; linarith [ha2l21]
  have D_y_l22 : y ≠ l22 := fun e => by have s := h.symm a2 y; rw [e] at s nyaa2; linarith [ha2l22]
  have D_y_m11 : y ≠ m11 := ym11
  have D_y_m12 : y ≠ m12 := ym12
  have D_y_m21 : y ≠ m21 := ym21
  have D_y_m22 : y ≠ m22 := ym22
  have D_a1_l11 : a1 ≠ l11 := red_ne h ha1l11
  have D_a1_l12 : a1 ≠ l12 := red_ne h ha1l12
  have D_a1_l21 : a1 ≠ l21 := fun e => by have s := h.symm a1 a2; rw [e] at s na12; linarith [ha2l21]
  have D_a1_l22 : a1 ≠ l22 := fun e => by have s := h.symm a1 a2; rw [e] at s na12; linarith [ha2l22]
  have D_a1_m11 : a1 ≠ m11 := fun e => by have s := h.symm a1 b1; rw [e] at s naba1b1; linarith [hb1m11]
  have D_a1_m12 : a1 ≠ m12 := fun e => by have s := h.symm a1 b1; rw [e] at s naba1b1; linarith [hb1m12]
  have D_a1_m21 : a1 ≠ m21 := fun e => by have s := h.symm a1 b2; rw [e] at s naba1b2; linarith [hb2m21]
  have D_a1_m22 : a1 ≠ m22 := fun e => by have s := h.symm a1 b2; rw [e] at s naba1b2; linarith [hb2m22]
  have D_a2_l11 : a2 ≠ l11 := fun e => by have s := h.symm a1 a2; rw [e] at s na12; linarith [ha1l11]
  have D_a2_l12 : a2 ≠ l12 := fun e => by have s := h.symm a1 a2; rw [e] at s na12; linarith [ha1l12]
  have D_a2_l21 : a2 ≠ l21 := red_ne h ha2l21
  have D_a2_l22 : a2 ≠ l22 := red_ne h ha2l22
  have D_a2_m11 : a2 ≠ m11 := fun e => by have s := h.symm a2 b1; rw [e] at s naba2b1; linarith [hb1m11]
  have D_a2_m12 : a2 ≠ m12 := fun e => by have s := h.symm a2 b1; rw [e] at s naba2b1; linarith [hb1m12]
  have D_a2_m21 : a2 ≠ m21 := fun e => by have s := h.symm a2 b2; rw [e] at s naba2b2; linarith [hb2m21]
  have D_a2_m22 : a2 ≠ m22 := fun e => by have s := h.symm a2 b2; rw [e] at s naba2b2; linarith [hb2m22]
  have D_b1_l11 : b1 ≠ l11 := fun e => by have s := h.symm a1 b1; rw [e] at s naba1b1; linarith [ha1l11]
  have D_b1_l12 : b1 ≠ l12 := fun e => by have s := h.symm a1 b1; rw [e] at s naba1b1; linarith [ha1l12]
  have D_b1_l21 : b1 ≠ l21 := fun e => by have s := h.symm a2 b1; rw [e] at s naba2b1; linarith [ha2l21]
  have D_b1_l22 : b1 ≠ l22 := fun e => by have s := h.symm a2 b1; rw [e] at s naba2b1; linarith [ha2l22]
  have D_b1_m11 : b1 ≠ m11 := red_ne h hb1m11
  have D_b1_m12 : b1 ≠ m12 := red_ne h hb1m12
  have D_b1_m21 : b1 ≠ m21 := fun e => by have s := h.symm b1 b2; rw [e] at s nb12; linarith [hb2m21]
  have D_b1_m22 : b1 ≠ m22 := fun e => by have s := h.symm b1 b2; rw [e] at s nb12; linarith [hb2m22]
  have D_b2_l11 : b2 ≠ l11 := fun e => by have s := h.symm a1 b2; rw [e] at s naba1b2; linarith [ha1l11]
  have D_b2_l12 : b2 ≠ l12 := fun e => by have s := h.symm a1 b2; rw [e] at s naba1b2; linarith [ha1l12]
  have D_b2_l21 : b2 ≠ l21 := fun e => by have s := h.symm a2 b2; rw [e] at s naba2b2; linarith [ha2l21]
  have D_b2_l22 : b2 ≠ l22 := fun e => by have s := h.symm a2 b2; rw [e] at s naba2b2; linarith [ha2l22]
  have D_b2_m11 : b2 ≠ m11 := fun e => by have s := h.symm b1 b2; rw [e] at s nb12; linarith [hb1m11]
  have D_b2_m12 : b2 ≠ m12 := fun e => by have s := h.symm b1 b2; rw [e] at s nb12; linarith [hb1m12]
  have D_b2_m21 : b2 ≠ m21 := red_ne h hb2m21
  have D_b2_m22 : b2 ≠ m22 := red_ne h hb2m22
  have D_l11_l12 : l11 ≠ l12 := l11l12
  have D_l11_l21 : l11 ≠ l21 := fun e => by
      subst e
      exact no_c4 h hn4 hux hua1 hul11 hua2 hxa1 ha1l11 (by rw [h.symm]; exact ha2l21) (by rw [h.symm]; exact hxa2) nxl11 na12 D_x_l11 D_a1_a2
  have D_l11_l22 : l11 ≠ l22 := fun e => by
      subst e
      exact no_c4 h hn4 hux hua1 hul11 hua2 hxa1 ha1l11 (by rw [h.symm]; exact ha2l22) (by rw [h.symm]; exact hxa2) nxl11 na12 D_x_l11 D_a1_a2
  have D_l11_m11 : l11 ≠ m11 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua1 hul11 hub1 huy hxa1 ha1l11 (by rw [h.symm]; exact hb1m11) (by rw [h.symm]; exact hyb1) (by rw [h.symm]; exact hxy) nxl11 nxbb1 naba1b1 nyaa1 (by rw [h.symm]; exact nym11) D_x_l11 D_x_b1 D_a1_b1 (Ne.symm D_y_a1) (Ne.symm D_y_l11)
  have D_l11_m12 : l11 ≠ m12 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua1 hul11 hub1 huy hxa1 ha1l11 (by rw [h.symm]; exact hb1m12) (by rw [h.symm]; exact hyb1) (by rw [h.symm]; exact hxy) nxl11 nxbb1 naba1b1 nyaa1 (by rw [h.symm]; exact nym12) D_x_l11 D_x_b1 D_a1_b1 (Ne.symm D_y_a1) (Ne.symm D_y_l11)
  have D_l11_m21 : l11 ≠ m21 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua1 hul11 hub2 huy hxa1 ha1l11 (by rw [h.symm]; exact hb2m21) (by rw [h.symm]; exact hyb2) (by rw [h.symm]; exact hxy) nxl11 nxbb2 naba1b2 nyaa1 (by rw [h.symm]; exact nym21) D_x_l11 D_x_b2 D_a1_b2 (Ne.symm D_y_a1) (Ne.symm D_y_l11)
  have D_l11_m22 : l11 ≠ m22 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua1 hul11 hub2 huy hxa1 ha1l11 (by rw [h.symm]; exact hb2m22) (by rw [h.symm]; exact hyb2) (by rw [h.symm]; exact hxy) nxl11 nxbb2 naba1b2 nyaa1 (by rw [h.symm]; exact nym22) D_x_l11 D_x_b2 D_a1_b2 (Ne.symm D_y_a1) (Ne.symm D_y_l11)
  have D_l12_l21 : l12 ≠ l21 := fun e => by
      subst e
      exact no_c4 h hn4 hux hua1 hul12 hua2 hxa1 ha1l12 (by rw [h.symm]; exact ha2l21) (by rw [h.symm]; exact hxa2) nxl12 na12 D_x_l12 D_a1_a2
  have D_l12_l22 : l12 ≠ l22 := fun e => by
      subst e
      exact no_c4 h hn4 hux hua1 hul12 hua2 hxa1 ha1l12 (by rw [h.symm]; exact ha2l22) (by rw [h.symm]; exact hxa2) nxl12 na12 D_x_l12 D_a1_a2
  have D_l12_m11 : l12 ≠ m11 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua1 hul12 hub1 huy hxa1 ha1l12 (by rw [h.symm]; exact hb1m11) (by rw [h.symm]; exact hyb1) (by rw [h.symm]; exact hxy) nxl12 nxbb1 naba1b1 nyaa1 (by rw [h.symm]; exact nym11) D_x_l12 D_x_b1 D_a1_b1 (Ne.symm D_y_a1) (Ne.symm D_y_l12)
  have D_l12_m12 : l12 ≠ m12 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua1 hul12 hub1 huy hxa1 ha1l12 (by rw [h.symm]; exact hb1m12) (by rw [h.symm]; exact hyb1) (by rw [h.symm]; exact hxy) nxl12 nxbb1 naba1b1 nyaa1 (by rw [h.symm]; exact nym12) D_x_l12 D_x_b1 D_a1_b1 (Ne.symm D_y_a1) (Ne.symm D_y_l12)
  have D_l12_m21 : l12 ≠ m21 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua1 hul12 hub2 huy hxa1 ha1l12 (by rw [h.symm]; exact hb2m21) (by rw [h.symm]; exact hyb2) (by rw [h.symm]; exact hxy) nxl12 nxbb2 naba1b2 nyaa1 (by rw [h.symm]; exact nym21) D_x_l12 D_x_b2 D_a1_b2 (Ne.symm D_y_a1) (Ne.symm D_y_l12)
  have D_l12_m22 : l12 ≠ m22 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua1 hul12 hub2 huy hxa1 ha1l12 (by rw [h.symm]; exact hb2m22) (by rw [h.symm]; exact hyb2) (by rw [h.symm]; exact hxy) nxl12 nxbb2 naba1b2 nyaa1 (by rw [h.symm]; exact nym22) D_x_l12 D_x_b2 D_a1_b2 (Ne.symm D_y_a1) (Ne.symm D_y_l12)
  have D_l21_l22 : l21 ≠ l22 := l21l22
  have D_l21_m11 : l21 ≠ m11 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua2 hul21 hub1 huy hxa2 ha2l21 (by rw [h.symm]; exact hb1m11) (by rw [h.symm]; exact hyb1) (by rw [h.symm]; exact hxy) nxl21 nxbb1 naba2b1 nyaa2 (by rw [h.symm]; exact nym11) D_x_l21 D_x_b1 D_a2_b1 (Ne.symm D_y_a2) (Ne.symm D_y_l21)
  have D_l21_m12 : l21 ≠ m12 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua2 hul21 hub1 huy hxa2 ha2l21 (by rw [h.symm]; exact hb1m12) (by rw [h.symm]; exact hyb1) (by rw [h.symm]; exact hxy) nxl21 nxbb1 naba2b1 nyaa2 (by rw [h.symm]; exact nym12) D_x_l21 D_x_b1 D_a2_b1 (Ne.symm D_y_a2) (Ne.symm D_y_l21)
  have D_l21_m21 : l21 ≠ m21 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua2 hul21 hub2 huy hxa2 ha2l21 (by rw [h.symm]; exact hb2m21) (by rw [h.symm]; exact hyb2) (by rw [h.symm]; exact hxy) nxl21 nxbb2 naba2b2 nyaa2 (by rw [h.symm]; exact nym21) D_x_l21 D_x_b2 D_a2_b2 (Ne.symm D_y_a2) (Ne.symm D_y_l21)
  have D_l21_m22 : l21 ≠ m22 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua2 hul21 hub2 huy hxa2 ha2l21 (by rw [h.symm]; exact hb2m22) (by rw [h.symm]; exact hyb2) (by rw [h.symm]; exact hxy) nxl21 nxbb2 naba2b2 nyaa2 (by rw [h.symm]; exact nym22) D_x_l21 D_x_b2 D_a2_b2 (Ne.symm D_y_a2) (Ne.symm D_y_l21)
  have D_l22_m11 : l22 ≠ m11 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua2 hul22 hub1 huy hxa2 ha2l22 (by rw [h.symm]; exact hb1m11) (by rw [h.symm]; exact hyb1) (by rw [h.symm]; exact hxy) nxl22 nxbb1 naba2b1 nyaa2 (by rw [h.symm]; exact nym11) D_x_l22 D_x_b1 D_a2_b1 (Ne.symm D_y_a2) (Ne.symm D_y_l22)
  have D_l22_m12 : l22 ≠ m12 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua2 hul22 hub1 huy hxa2 ha2l22 (by rw [h.symm]; exact hb1m12) (by rw [h.symm]; exact hyb1) (by rw [h.symm]; exact hxy) nxl22 nxbb1 naba2b1 nyaa2 (by rw [h.symm]; exact nym12) D_x_l22 D_x_b1 D_a2_b1 (Ne.symm D_y_a2) (Ne.symm D_y_l22)
  have D_l22_m21 : l22 ≠ m21 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua2 hul22 hub2 huy hxa2 ha2l22 (by rw [h.symm]; exact hb2m21) (by rw [h.symm]; exact hyb2) (by rw [h.symm]; exact hxy) nxl22 nxbb2 naba2b2 nyaa2 (by rw [h.symm]; exact nym21) D_x_l22 D_x_b2 D_a2_b2 (Ne.symm D_y_a2) (Ne.symm D_y_l22)
  have D_l22_m22 : l22 ≠ m22 := fun e => by
      subst e
      exact no_c5 h hn5 hux hua2 hul22 hub2 huy hxa2 ha2l22 (by rw [h.symm]; exact hb2m22) (by rw [h.symm]; exact hyb2) (by rw [h.symm]; exact hxy) nxl22 nxbb2 naba2b2 nyaa2 (by rw [h.symm]; exact nym22) D_x_l22 D_x_b2 D_a2_b2 (Ne.symm D_y_a2) (Ne.symm D_y_l22)
  have D_m11_m12 : m11 ≠ m12 := m11m12
  have D_m11_m21 : m11 ≠ m21 := fun e => by
      subst e
      exact no_c4 h hn4 huy hub1 hum11 hub2 hyb1 hb1m11 (by rw [h.symm]; exact hb2m21) (by rw [h.symm]; exact hyb2) nym11 nb12 D_y_m11 D_b1_b2
  have D_m11_m22 : m11 ≠ m22 := fun e => by
      subst e
      exact no_c4 h hn4 huy hub1 hum11 hub2 hyb1 hb1m11 (by rw [h.symm]; exact hb2m22) (by rw [h.symm]; exact hyb2) nym11 nb12 D_y_m11 D_b1_b2
  have D_m12_m21 : m12 ≠ m21 := fun e => by
      subst e
      exact no_c4 h hn4 huy hub1 hum12 hub2 hyb1 hb1m12 (by rw [h.symm]; exact hb2m21) (by rw [h.symm]; exact hyb2) nym12 nb12 D_y_m12 D_b1_b2
  have D_m12_m22 : m12 ≠ m22 := fun e => by
      subst e
      exact no_c4 h hn4 huy hub1 hum12 hub2 hyb1 hb1m12 (by rw [h.symm]; exact hb2m22) (by rw [h.symm]; exact hyb2) nym12 nb12 D_y_m12 D_b1_b2
  have D_m21_m22 : m21 ≠ m22 := m21m22

  refine ⟨a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22, hxa1, hxa2, hyb1, hyb2, ha1l11, ha1l12, ha2l21,
    ha2l22, hb1m11, hb1m12, hb2m21, hb2m22, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨D_x_y, D_x_a1, D_x_a2, D_x_b1, D_x_b2, D_x_l11, D_x_l12, D_x_l21, D_x_l22, D_x_m11, D_x_m12, D_x_m21, D_x_m22⟩, ⟨D_y_a1, D_y_a2, D_y_b1, D_y_b2, D_y_l11, D_y_l12, D_y_l21, D_y_l22, D_y_m11, D_y_m12, D_y_m21, D_y_m22⟩, ⟨D_a1_a2, D_a1_b1, D_a1_b2, D_a1_l11, D_a1_l12, D_a1_l21, D_a1_l22, D_a1_m11, D_a1_m12, D_a1_m21, D_a1_m22⟩, ⟨D_a2_b1, D_a2_b2, D_a2_l11, D_a2_l12, D_a2_l21, D_a2_l22, D_a2_m11, D_a2_m12, D_a2_m21, D_a2_m22⟩, ⟨D_b1_b2, D_b1_l11, D_b1_l12, D_b1_l21, D_b1_l22, D_b1_m11, D_b1_m12, D_b1_m21, D_b1_m22⟩, ⟨D_b2_l11, D_b2_l12, D_b2_l21, D_b2_l22, D_b2_m11, D_b2_m12, D_b2_m21, D_b2_m22⟩, ⟨D_l11_l12, D_l11_l21, D_l11_l22, D_l11_m11, D_l11_m12, D_l11_m21, D_l11_m22⟩, ⟨D_l12_l21, D_l12_l22, D_l12_m11, D_l12_m12, D_l12_m21, D_l12_m22⟩, ⟨D_l21_l22, D_l21_m11, D_l21_m12, D_l21_m21, D_l21_m22⟩, ⟨D_l22_m11, D_l22_m12, D_l22_m21, D_l22_m22⟩, ⟨D_m11_m12, D_m11_m21, D_m11_m22⟩, ⟨D_m12_m21, D_m12_m22⟩, D_m21_m22⟩

/-- The double tree has 14 vertices in `H`, so `d_u ≥ 14`. -/
theorem double_tree_card (h : Avoiding 3 (n - 1) A) {u x y : Fin N} (hux : A u x = 1) (huy : A u y = 1)
    (hxy : A x y = 1) (hqx : cX A u x = 3) (hqy : cX A u y = 3)
    (cubx : ∀ v, A u v = 1 → A x v = 1 → cX A u v = 3) (cuby : ∀ v, A u v = 1 → A y v = 1 → cX A u v = 3)
    (tx : ∀ p q, A u p = 1 → A u q = 1 → A x p = 1 → A x q = 1 → A p q = 0)
    (ty : ∀ p q, A u p = 1 → A u q = 1 → A y p = 1 → A y q = 1 → A p q = 0)
    (hn4 : ∀ D, cycB n N (deg A u) 4 D 1 < 0) (hn5 : ∀ D, cycB n N (deg A u) 5 D 2 < 0) :
    14 ≤ deg A u := by
  classical
  obtain ⟨a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22, -, -, -, -, -, -, -, -, -, -, -, -, hin, hnd⟩ :=
    double_tree h hux huy hxy hqx hqy cubx cuby tx ty hn4 hn5
  set l := [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22] with hl
  have hc : l.toFinset.card = 14 := by rw [List.toFinset_card_of_nodup hnd]; rfl
  have s1 : ∑ w ∈ l.toFinset, A u w = ∑ w ∈ l.toFinset, (1 : ℤ) :=
    sum_congr rfl (fun w hw => hin w (List.mem_toFinset.mp hw))
  have s2 : ∑ w ∈ l.toFinset, A u w ≤ ∑ w, A u w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => A_nonneg h u w)
  rw [s1, sum_const, hc] at s2
  simpa [deg] using s2

/-- A list of distinct vertices of `H` has at most `d_u` elements. -/
theorem card_le_deg (h : Avoiding 3 b A) {u : Fin N} {l : List (Fin N)} (hnd : l.Nodup)
    (hin : ∀ v ∈ l, A u v = 1) : (l.length : ℤ) ≤ deg A u := by
  classical
  have s1 : ∑ w ∈ l.toFinset, A u w = ∑ w ∈ l.toFinset, (1 : ℤ) :=
    sum_congr rfl (fun w hw => hin w (List.mem_toFinset.mp hw))
  have s2 : ∑ w ∈ l.toFinset, A u w ≤ ∑ w, A u w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => A_nonneg h u w)
  rw [s1, sum_const, List.toFinset_card_of_nodup hnd] at s2
  simpa [deg] using s2

/-- A list of `d_u` distinct vertices of `H` is all of `H`. -/
theorem mem_of_full (h : Avoiding 3 b A) {u : Fin N} {l : List (Fin N)} (hnd : l.Nodup)
    (hin : ∀ v ∈ l, A u v = 1) (hl : (l.length : ℤ) = deg A u) : ∀ v, A u v = 1 → v ∈ l := by
  intro v hv
  by_contra hn
  have := card_le_deg h (l := v :: l) (List.nodup_cons.mpr ⟨hn, hnd⟩)
    (fun w hw => by
      rcases List.mem_cons.mp hw with e | hw
      · rw [e]; exact hv
      · exact hin w hw)
  simp only [List.length_cons] at this
  push_cast at this
  linarith

/-- A cubic vertex `v` of `H` with three known distinct `H`-neighbours has no other. -/
theorem exact3 (h : Avoiding 3 b A) {u v p q r : Fin N} (hq : cX A u v = 3) (up : A u p = 1) (uq : A u q = 1)
    (ur : A u r = 1) (vp : A v p = 1) (vq : A v q = 1) (vr : A v r = 1) (npq : p ≠ q) (npr : p ≠ r)
    (nqr : q ≠ r) : ∀ w, A u w = 1 → A v w = 1 → w = p ∨ w = q ∨ w = r := by
  intro w uw vw
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨wp, wq, wr⟩ := hc
  have sub : ({p, q, r, w} : Finset (Fin N)) ⊆ univ := subset_univ _
  have s := sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => mul_nonneg (A_nonneg h u z) (A_nonneg h v z))
  rw [sum_insert (by simp [npq, npr, Ne.symm wp]), sum_insert (by simp [nqr, Ne.symm wq]),
    sum_insert (by simp [Ne.symm wr]), sum_singleton, up, vp, uq, vq, ur, vr, uw, vw] at s
  have : cX A u v = ∑ z, A u z * A v z := rfl
  linarith

/-- A sum over `H` is the sum over a list of its vertices. -/
theorem sum_H_list (h : Avoiding 3 b A) {u : Fin N} {l : List (Fin N)} (hnd : l.Nodup)
    (hin : ∀ v ∈ l, A u v = 1) (hall : ∀ v, A u v = 1 → v ∈ l) (f : Fin N → ℤ) :
    ∑ w, A u w * f w = (l.map f).sum := by
  classical
  rw [← List.sum_toFinset f hnd]
  have z : ∀ w ∈ (univ : Finset (Fin N)), w ∉ l.toFinset → A u w * f w = 0 := by
    intro w _ hw
    have : A u w ≠ 1 := fun e => hw (List.mem_toFinset.mpr (hall w e))
    rcases h.binary u w with e | e
    · rw [e, zero_mul]
    · exact absurd e this
  rw [← sum_subset (subset_univ l.toFinset) z]
  exact sum_congr rfl (fun w hw => by rw [hin w (List.mem_toFinset.mp hw), one_mul])

/-- Entries are at most `1`. -/
theorem A_le_one (h : Avoiding 3 b A) (x y : Fin N) : A x y ≤ 1 := by
  rcases h.binary x y with e | e <;> simp [e]

/-- Two red facts that exclude each other. -/
theorem le_one_of (h : Avoiding 3 b A) {p q r s : Fin N} (H : A p q = 1 → A r s = 1 → False) :
    A p q + A r s ≤ 1 := by
  by_contra hc
  have := A_le_one h p q; have := A_le_one h r s
  exact H (by linarith) (by linarith)

/-- Four red facts that exclude each other. -/
theorem le_three_of (h : Avoiding 3 b A) {p q r s t v y z : Fin N}
    (H : A p q = 1 → A r s = 1 → A t v = 1 → A y z = 1 → False) : A p q + A r s + A t v + A y z ≤ 3 := by
  by_contra hc
  have := A_le_one h p q; have := A_le_one h r s; have := A_le_one h t v; have := A_le_one h y z
  exact H (by linarith) (by linarith) (by linarith) (by linarith)

/-- A vertex of `H` outside the three `H`-neighbours of `v` is not adjacent to `v`. -/
theorem zero_of_exact3 (h : Avoiding 3 b A) {u v p q r l : Fin N}
    (ex : ∀ w, A u w = 1 → A v w = 1 → w = p ∨ w = q ∨ w = r) (hl : A u l = 1) (lp : l ≠ p) (lq : l ≠ q)
    (lr : l ≠ r) : A l v = 0 := by
  rcases h.binary l v with e | e
  · exact e
  · rcases ex l hl (by rw [h.symm]; exact e) with e' | e' | e' <;> contradiction

end LeapsInBounds.Proofs.BookRamseyRow4
