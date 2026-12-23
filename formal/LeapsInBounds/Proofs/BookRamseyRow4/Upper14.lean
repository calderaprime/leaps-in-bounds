module

public import LeapsInBounds.Proofs.BookRamseyRow4.Tables
public import LeapsInBounds.Proofs.BookRamseyRow4.Heawood
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Cost
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Tree

@[expose] public section

/-!
# `R(B_4, B_14) ≤ 36`

In a colouring of `K_36` with no red `B_4` and no blue `B_14`, the Goodman budget and the maximum-degree screen leave
a vertex `u` of maximum red degree `14` (`retained14`). That degree is excluded by the local lemmas at `u` (`no_k14_14`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

/-- Good at `(4, 14)@36`, `k = 14`: cubic in `H` and of degree `14`. -/
def gd14 (A : Fin 36 → Fin 36 → ℤ) (u v : Fin 36) : ℤ := if cX A u v = 3 ∧ deg A v = 14 then 1 else 0

/-- The cost `C_6(q, a) = (3 - q)(6 - q) + 2(7 - q)a` of a vertex of `H` at `(4, 14)@36`, `k = 14`. -/
def cost14 (A : Fin 36 → Fin 36 → ℤ) (u v : Fin 36) : ℤ :=
  A u v * ((3 - cX A u v) * (6 - cX A u v) + 2 * (7 - cX A u v) * (14 - deg A v))

/-- The mask count at `(4, 14)@36`, `k = 14`, with the pages of `v` pairwise blue by the absence of triangles. -/
theorem mc14 {A : Fin 36 → Fin 36 → ℤ} (h : Avoiding 3 (14 - 1) A) {u v p q r : Fin 36} (hk : deg A u = 14)
    (triF : ∀ x, A u x = 1 → ∀ p q, A u p = 1 → A u q = 1 → A x p = 1 → A x q = 1 → A p q = 0)
    (hv : A u v = 1) (hp : A u p = 1) (hq : A u q = 1) (hr : A u r = 1) (ep : A v p = 1) (eq : A v q = 1)
    (er : A v r = 1) (dpq : p ≠ q) (dpr : p ≠ r) (dqr : q ≠ r) (hc : cX A u v = 3) :
    ∑ w, Iu A u w * (pairT A v p q w + pairT A v p r w + pairT A v q r w) ≤ 3 * (14 - deg A v) := by
  have m := mask_count h hv hp hq hr ep eq er (triF v hv p q hp hq ep eq) (triF v hv p r hp hr ep er)
    (triF v hv q r hq hr eq er) dpq dpr dqr hc
  rw [hk] at m
  have e : ∀ w, (if w = u then 0 else (1 - A u w) * (pairT A v p q w + pairT A v p r w + pairT A v q r w)) =
      Iu A u w * (pairT A v p q w + pairT A v p r w + pairT A v q r w) := by
    intro w; unfold Iu; split_ifs <;> ring
  rw [sum_congr rfl (fun w _ => e w)] at m
  linarith

/-- The last step, for a canonically labelled `H` (the Heawood graph): the masks of the
vertices outside `N[u]` have at most `7` vertices (the blue-pair bound), the mask count gives
`∑_w J(M_w) ≤ 3X`, and the Heawood mask bound gives `∑_w J(M_w) ≥ (3/2)(7 + X)`; so `X ≥ 7`, against `X ≤ 5`. -/
theorem k14_final {A : Fin 36 → Fin 36 → ℤ} (h : Avoiding 3 (14 - 1) A) (u : Fin 36) (hk : deg A u = 14)
    (hd : ∀ x, deg A x ≤ 14) (hX : 8 * ∑ x, A u x * (14 - deg A x) ≤ 42)
    (triF : ∀ x, A u x = 1 → ∀ p q, A u p = 1 → A u q = 1 → A x p = 1 → A x q = 1 → A p q = 0)
    (hcub : ∀ v, A u v = 1 → cX A u v = 3) {x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 : Fin 36}
    (hux : A u x = 1) (huy : A u y = 1) (hua1 : A u a1 = 1) (hua2 : A u a2 = 1) (hub1 : A u b1 = 1) (hub2 : A u b2 = 1) (hul11 : A u l11 = 1) (hul12 : A u l12 = 1) (hul21 : A u l21 = 1) (hul22 : A u l22 = 1) (hum11 : A u m11 = 1) (hum12 : A u m12 = 1) (hum21 : A u m21 = 1) (hum22 : A u m22 = 1)
    (e_x_y : A x y = 1) (e_x_a1 : A x a1 = 1) (e_x_a2 : A x a2 = 1) (e_y_b1 : A y b1 = 1) (e_y_b2 : A y b2 = 1) (e_a1_l11 : A a1 l11 = 1) (e_a1_l12 : A a1 l12 = 1) (e_a2_l21 : A a2 l21 = 1) (e_a2_l22 : A a2 l22 = 1) (e_b1_m11 : A b1 m11 = 1) (e_b1_m12 : A b1 m12 = 1) (e_b2_m21 : A b2 m21 = 1) (e_b2_m22 : A b2 m22 = 1) (e_l11_m11 : A l11 m11 = 1) (e_l11_m21 : A l11 m21 = 1) (e_l12_m12 : A l12 m12 = 1) (e_l12_m22 : A l12 m22 = 1) (e_l21_m11 : A l21 m11 = 1) (e_l21_m22 : A l21 m22 = 1) (e_l22_m12 : A l22 m12 = 1) (e_l22_m21 : A l22 m21 = 1)
    (hnd : [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22].Nodup) (hall : ∀ v, A u v = 1 → v ∈ [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22]) : False := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd'
  obtain ⟨⟨D_x_y, D_x_a1, D_x_a2, D_x_b1, D_x_b2, D_x_l11, D_x_l12, D_x_l21, D_x_l22, D_x_m11, D_x_m12, D_x_m21, D_x_m22⟩, ⟨D_y_a1, D_y_a2, D_y_b1, D_y_b2, D_y_l11, D_y_l12, D_y_l21, D_y_l22, D_y_m11, D_y_m12, D_y_m21, D_y_m22⟩, ⟨D_a1_a2, D_a1_b1, D_a1_b2, D_a1_l11, D_a1_l12, D_a1_l21, D_a1_l22, D_a1_m11, D_a1_m12, D_a1_m21, D_a1_m22⟩, ⟨D_a2_b1, D_a2_b2, D_a2_l11, D_a2_l12, D_a2_l21, D_a2_l22, D_a2_m11, D_a2_m12, D_a2_m21, D_a2_m22⟩, ⟨D_b1_b2, D_b1_l11, D_b1_l12, D_b1_l21, D_b1_l22, D_b1_m11, D_b1_m12, D_b1_m21, D_b1_m22⟩, ⟨D_b2_l11, D_b2_l12, D_b2_l21, D_b2_l22, D_b2_m11, D_b2_m12, D_b2_m21, D_b2_m22⟩, ⟨D_l11_l12, D_l11_l21, D_l11_l22, D_l11_m11, D_l11_m12, D_l11_m21, D_l11_m22⟩, ⟨D_l12_l21, D_l12_l22, D_l12_m11, D_l12_m12, D_l12_m21, D_l12_m22⟩, ⟨D_l21_l22, D_l21_m11, D_l21_m12, D_l21_m21, D_l21_m22⟩, ⟨D_l22_m11, D_l22_m12, D_l22_m21, D_l22_m22⟩, ⟨D_m11_m12, D_m11_m21, D_m11_m22⟩, ⟨D_m12_m21, D_m12_m22⟩, D_m21_m22⟩ := hnd'
  have hin : ∀ v ∈ [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22], A u v = 1 := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have f_x_y : A y x = 1 := by rw [h.symm]; exact e_x_y
  have f_x_a1 : A a1 x = 1 := by rw [h.symm]; exact e_x_a1
  have f_x_a2 : A a2 x = 1 := by rw [h.symm]; exact e_x_a2
  have f_y_b1 : A b1 y = 1 := by rw [h.symm]; exact e_y_b1
  have f_y_b2 : A b2 y = 1 := by rw [h.symm]; exact e_y_b2
  have f_a1_l11 : A l11 a1 = 1 := by rw [h.symm]; exact e_a1_l11
  have f_a1_l12 : A l12 a1 = 1 := by rw [h.symm]; exact e_a1_l12
  have f_a2_l21 : A l21 a2 = 1 := by rw [h.symm]; exact e_a2_l21
  have f_a2_l22 : A l22 a2 = 1 := by rw [h.symm]; exact e_a2_l22
  have f_b1_m11 : A m11 b1 = 1 := by rw [h.symm]; exact e_b1_m11
  have f_b1_m12 : A m12 b1 = 1 := by rw [h.symm]; exact e_b1_m12
  have f_b2_m21 : A m21 b2 = 1 := by rw [h.symm]; exact e_b2_m21
  have f_b2_m22 : A m22 b2 = 1 := by rw [h.symm]; exact e_b2_m22
  have f_l11_m11 : A m11 l11 = 1 := by rw [h.symm]; exact e_l11_m11
  have f_l11_m21 : A m21 l11 = 1 := by rw [h.symm]; exact e_l11_m21
  have f_l12_m12 : A m12 l12 = 1 := by rw [h.symm]; exact e_l12_m12
  have f_l12_m22 : A m22 l12 = 1 := by rw [h.symm]; exact e_l12_m22
  have f_l21_m11 : A m11 l21 = 1 := by rw [h.symm]; exact e_l21_m11
  have f_l21_m22 : A m22 l21 = 1 := by rw [h.symm]; exact e_l21_m22
  have f_l22_m12 : A m12 l22 = 1 := by rw [h.symm]; exact e_l22_m12
  have f_l22_m21 : A m21 l22 = 1 := by rw [h.symm]; exact e_l22_m21
  have M_x := mc14 h hk triF hux huy hua1 hua2 e_x_y e_x_a1 e_x_a2 D_y_a1 D_y_a2 D_a1_a2 (hcub x hux)
  have M_y := mc14 h hk triF huy hux hub1 hub2 f_x_y e_y_b1 e_y_b2 D_x_b1 D_x_b2 D_b1_b2 (hcub y huy)
  have M_a1 := mc14 h hk triF hua1 hux hul11 hul12 f_x_a1 e_a1_l11 e_a1_l12 D_x_l11 D_x_l12 D_l11_l12 (hcub a1 hua1)
  have M_a2 := mc14 h hk triF hua2 hux hul21 hul22 f_x_a2 e_a2_l21 e_a2_l22 D_x_l21 D_x_l22 D_l21_l22 (hcub a2 hua2)
  have M_b1 := mc14 h hk triF hub1 huy hum11 hum12 f_y_b1 e_b1_m11 e_b1_m12 D_y_m11 D_y_m12 D_m11_m12 (hcub b1 hub1)
  have M_b2 := mc14 h hk triF hub2 huy hum21 hum22 f_y_b2 e_b2_m21 e_b2_m22 D_y_m21 D_y_m22 D_m21_m22 (hcub b2 hub2)
  have M_l11 := mc14 h hk triF hul11 hua1 hum11 hum21 f_a1_l11 e_l11_m11 e_l11_m21 D_a1_m11 D_a1_m21 D_m11_m21 (hcub l11 hul11)
  have M_l12 := mc14 h hk triF hul12 hua1 hum12 hum22 f_a1_l12 e_l12_m12 e_l12_m22 D_a1_m12 D_a1_m22 D_m12_m22 (hcub l12 hul12)
  have M_l21 := mc14 h hk triF hul21 hua2 hum11 hum22 f_a2_l21 e_l21_m11 e_l21_m22 D_a2_m11 D_a2_m22 D_m11_m22 (hcub l21 hul21)
  have M_l22 := mc14 h hk triF hul22 hua2 hum12 hum21 f_a2_l22 e_l22_m12 e_l22_m21 D_a2_m12 D_a2_m21 D_m12_m21 (hcub l22 hul22)
  have M_m11 := mc14 h hk triF hum11 hub1 hul11 hul21 f_b1_m11 f_l11_m11 f_l21_m11 D_b1_l11 D_b1_l21 D_l11_l21 (hcub m11 hum11)
  have M_m12 := mc14 h hk triF hum12 hub1 hul12 hul22 f_b1_m12 f_l12_m12 f_l22_m12 D_b1_l12 D_b1_l22 D_l12_l22 (hcub m12 hum12)
  have M_m21 := mc14 h hk triF hum21 hub2 hul11 hul22 f_b2_m21 f_l11_m21 f_l22_m21 D_b2_l11 D_b2_l22 D_l11_l22 (hcub m21 hum21)
  have M_m22 := mc14 h hk triF hum22 hub2 hul12 hul21 f_b2_m22 f_l12_m22 f_l21_m22 D_b2_l12 D_b2_l21 D_l12_l21 (hcub m22 hum22)
  have hXl := sum_H_list h hnd hin hall (fun v => 14 - deg A v)
  simp only [List.map, List.sum_cons, List.sum_nil] at hXl
  have pw : ∀ w, 21 * Iu A u w - 3 * (Iu A u w * A x w + Iu A u w * A y w + Iu A u w * A a1 w + Iu A u w * A a2 w + Iu A u w * A b1 w + Iu A u w * A b2 w + Iu A u w * A l11 w + Iu A u w * A l12 w + Iu A u w * A l21 w + Iu A u w * A l22 w + Iu A u w * A m11 w + Iu A u w * A m12 w + Iu A u w * A m21 w + Iu A u w * A m22 w) ≤ 2 * (Iu A u w * (pairT A x y a1 w + pairT A x y a2 w + pairT A x a1 a2 w) + Iu A u w * (pairT A y x b1 w + pairT A y x b2 w + pairT A y b1 b2 w) + Iu A u w * (pairT A a1 x l11 w + pairT A a1 x l12 w + pairT A a1 l11 l12 w) + Iu A u w * (pairT A a2 x l21 w + pairT A a2 x l22 w + pairT A a2 l21 l22 w) + Iu A u w * (pairT A b1 y m11 w + pairT A b1 y m12 w + pairT A b1 m11 m12 w) + Iu A u w * (pairT A b2 y m21 w + pairT A b2 y m22 w + pairT A b2 m21 m22 w) + Iu A u w * (pairT A l11 a1 m11 w + pairT A l11 a1 m21 w + pairT A l11 m11 m21 w) + Iu A u w * (pairT A l12 a1 m12 w + pairT A l12 a1 m22 w + pairT A l12 m12 m22 w) + Iu A u w * (pairT A l21 a2 m11 w + pairT A l21 a2 m22 w + pairT A l21 m11 m22 w) + Iu A u w * (pairT A l22 a2 m12 w + pairT A l22 a2 m21 w + pairT A l22 m12 m21 w) + Iu A u w * (pairT A m11 b1 l11 w + pairT A m11 b1 l21 w + pairT A m11 l11 l21 w) + Iu A u w * (pairT A m12 b1 l12 w + pairT A m12 b1 l22 w + pairT A m12 l12 l22 w) + Iu A u w * (pairT A m21 b2 l11 w + pairT A m21 b2 l22 w + pairT A m21 l11 l22 w) + Iu A u w * (pairT A m22 b2 l12 w + pairT A m22 b2 l21 w + pairT A m22 l12 l21 w)) := by
    intro w
    by_cases wu : w = u
    · simp [Iu, wu]
    rcases h.binary u w with e | e
    · rw [Iu_out wu e]
      simp only [one_mul]
      have bl := cap_blue 14 h (Ne.symm wu) e
      rw [common_eq_cX h, hk] at bl
      push_cast at bl
      have cs := sum_H_list h hnd hin hall (fun v => A w v)
      simp only [List.map, List.sum_cons, List.sum_nil] at cs
      have ecs : cX A u w = ∑ z, A u z * A w z := rfl
      have tw : A x w + A y w + A a1 w + A a2 w + A b1 w + A b2 w + A l11 w + A l12 w + A l21 w + A l22 w + A m11 w + A m12 w + A m21 w + A m22 w ≤ 7 := by
        linarith [hd w, h.symm w x, h.symm w y, h.symm w a1, h.symm w a2, h.symm w b1, h.symm w b2, h.symm w l11, h.symm w l12, h.symm w l21, h.symm w l22, h.symm w m11, h.symm w m12, h.symm w m21, h.symm w m22]
      have hm := heawood_masks h x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 w tw
      linarith
    · have : Iu A u w = 0 := by simp [Iu, wu, e]
      rw [this]; simp
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pw w)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at s
  have sI := sumI h u
  rw [hk] at sI
  have a_x := sumIA h u x
  rw [show A x u = 1 by rw [h.symm]; exact hux, hcub x hux] at a_x
  have a_y := sumIA h u y
  rw [show A y u = 1 by rw [h.symm]; exact huy, hcub y huy] at a_y
  have a_a1 := sumIA h u a1
  rw [show A a1 u = 1 by rw [h.symm]; exact hua1, hcub a1 hua1] at a_a1
  have a_a2 := sumIA h u a2
  rw [show A a2 u = 1 by rw [h.symm]; exact hua2, hcub a2 hua2] at a_a2
  have a_b1 := sumIA h u b1
  rw [show A b1 u = 1 by rw [h.symm]; exact hub1, hcub b1 hub1] at a_b1
  have a_b2 := sumIA h u b2
  rw [show A b2 u = 1 by rw [h.symm]; exact hub2, hcub b2 hub2] at a_b2
  have a_l11 := sumIA h u l11
  rw [show A l11 u = 1 by rw [h.symm]; exact hul11, hcub l11 hul11] at a_l11
  have a_l12 := sumIA h u l12
  rw [show A l12 u = 1 by rw [h.symm]; exact hul12, hcub l12 hul12] at a_l12
  have a_l21 := sumIA h u l21
  rw [show A l21 u = 1 by rw [h.symm]; exact hul21, hcub l21 hul21] at a_l21
  have a_l22 := sumIA h u l22
  rw [show A l22 u = 1 by rw [h.symm]; exact hul22, hcub l22 hul22] at a_l22
  have a_m11 := sumIA h u m11
  rw [show A m11 u = 1 by rw [h.symm]; exact hum11, hcub m11 hum11] at a_m11
  have a_m12 := sumIA h u m12
  rw [show A m12 u = 1 by rw [h.symm]; exact hum12, hcub m12 hum12] at a_m12
  have a_m21 := sumIA h u m21
  rw [show A m21 u = 1 by rw [h.symm]; exact hum21, hcub m21 hum21] at a_m21
  have a_m22 := sumIA h u m22
  rw [show A m22 u = 1 by rw [h.symm]; exact hum22, hcub m22 hum22] at a_m22
  push_cast at sI
  linarith


/-- The cross edges: by the C4 exclusions every leaf has one cross neighbour in each opposite sibling pair; after
sibling swaps (`wlog`) `l₁₁m₁₁, l₁₁m₂₁, l₂₁m₁₁` are edges, the rest of the pattern follows, and it is the
canonical one (`k14_final`). -/
theorem k14_cross {A : Fin 36 → Fin 36 → ℤ} (h : Avoiding 3 (14 - 1) A) (u : Fin 36) (hk : deg A u = 14)
    (hd : ∀ x, deg A x ≤ 14) (hX : 8 * ∑ x, A u x * (14 - deg A x) ≤ 42)
    (triF : ∀ x, A u x = 1 → ∀ p q, A u p = 1 → A u q = 1 → A x p = 1 → A x q = 1 → A p q = 0)
    (hn4 : ∀ D, cycB 14 ((36 : ℕ) : ℤ) (deg A u) 4 D 1 < 0)
    (hcub : ∀ v, A u v = 1 → cX A u v = 3) {x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 : Fin 36}
    (ux : A u x = 1) (uy : A u y = 1) (hua1 : A u a1 = 1) (hua2 : A u a2 = 1) (hub1 : A u b1 = 1) (hub2 : A u b2 = 1) (hul11 : A u l11 = 1) (hul12 : A u l12 = 1) (hul21 : A u l21 = 1) (hul22 : A u l22 = 1) (hum11 : A u m11 = 1) (hum12 : A u m12 = 1) (hum21 : A u m21 = 1) (hum22 : A u m22 = 1)
    (hxy : A x y = 1) (hxa1 : A x a1 = 1) (hxa2 : A x a2 = 1) (hyb1 : A y b1 = 1) (hyb2 : A y b2 = 1) (ha1l11 : A a1 l11 = 1) (ha1l12 : A a1 l12 = 1) (ha2l21 : A a2 l21 = 1) (ha2l22 : A a2 l22 = 1) (hb1m11 : A b1 m11 = 1) (hb1m12 : A b1 m12 = 1) (hb2m21 : A b2 m21 = 1) (hb2m22 : A b2 m22 = 1)
    (hnd : [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22].Nodup) (hall : ∀ v, A u v = 1 → v ∈ [x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22])
    (Z_l11_b1 : A l11 b1 = 0) (Z_l11_b2 : A l11 b2 = 0) (Z_l11_l12 : A l11 l12 = 0) (Z_l11_l21 : A l11 l21 = 0) (Z_l11_l22 : A l11 l22 = 0)
    (Z_l21_b1 : A l21 b1 = 0)
    (Z_l22_b1 : A l22 b1 = 0) (Z_m11_a1 : A m11 a1 = 0)
    (Z_m11_m12 : A m11 m12 = 0) (Z_m11_m21 : A m11 m21 = 0) (Z_m11_m22 : A m11 m22 = 0) (Z_m12_a1 : A m12 a1 = 0)
    (Z_m12_m21 : A m12 m21 = 0) (Z_m12_m22 : A m12 m22 = 0) (Z_m21_a1 : A m21 a1 = 0)
    (Z_m21_m22 : A m21 m22 = 0) (Z_m22_a1 : A m22 a1 = 0)
    (R_l11 : A l11 m11 + A l11 m12 + A l11 m21 + A l11 m22 = 2) (R_l12 : A l12 m11 + A l12 m12 + A l12 m21 + A l12 m22 = 2) (R_l21 : A l21 m11 + A l21 m12 + A l21 m21 + A l21 m22 = 2) (R_l22 : A l22 m11 + A l22 m12 + A l22 m21 + A l22 m22 = 2)
    (R_m11 : A l11 m11 + A l12 m11 + A l21 m11 + A l22 m11 = 2) (R_m12 : A l11 m12 + A l12 m12 + A l21 m12 + A l22 m12 = 2) (R_m21 : A l11 m21 + A l12 m21 + A l21 m21 + A l22 m21 = 2) (R_m22 : A l11 m22 + A l12 m22 + A l21 m22 + A l22 m22 = 2) : False := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd'
  obtain ⟨⟨D_x_y, D_x_a1, D_x_a2, D_x_b1, D_x_b2, D_x_l11, D_x_l12, D_x_l21, D_x_l22, D_x_m11, D_x_m12, D_x_m21, D_x_m22⟩, ⟨D_y_a1, D_y_a2, D_y_b1, D_y_b2, D_y_l11, D_y_l12, D_y_l21, D_y_l22, D_y_m11, D_y_m12, D_y_m21, D_y_m22⟩, ⟨D_a1_a2, D_a1_b1, D_a1_b2, D_a1_l11, D_a1_l12, D_a1_l21, D_a1_l22, D_a1_m11, D_a1_m12, D_a1_m21, D_a1_m22⟩, ⟨D_a2_b1, D_a2_b2, D_a2_l11, D_a2_l12, D_a2_l21, D_a2_l22, D_a2_m11, D_a2_m12, D_a2_m21, D_a2_m22⟩, ⟨D_b1_b2, D_b1_l11, D_b1_l12, D_b1_l21, D_b1_l22, D_b1_m11, D_b1_m12, D_b1_m21, D_b1_m22⟩, ⟨D_b2_l11, D_b2_l12, D_b2_l21, D_b2_l22, D_b2_m11, D_b2_m12, D_b2_m21, D_b2_m22⟩, ⟨D_l11_l12, D_l11_l21, D_l11_l22, D_l11_m11, D_l11_m12, D_l11_m21, D_l11_m22⟩, ⟨D_l12_l21, D_l12_l22, D_l12_m11, D_l12_m12, D_l12_m21, D_l12_m22⟩, ⟨D_l21_l22, D_l21_m11, D_l21_m12, D_l21_m21, D_l21_m22⟩, ⟨D_l22_m11, D_l22_m12, D_l22_m21, D_l22_m22⟩, ⟨D_m11_m12, D_m11_m21, D_m11_m22⟩, ⟨D_m12_m21, D_m12_m22⟩, D_m21_m22⟩ := hnd'
  wlog k1 : A l11 m11 = 1 generalizing m11 m12 with H
  · have c : A l11 m21 + A l11 m22 ≤ 1 := le_one_of h fun e1 e2 => no_c4 h hn4 hul11 hum21 hub2 hum22 e1 (by rw [h.symm]; exact hb2m21) hb2m22 (by rw [h.symm]; exact e2) Z_l11_b2 Z_m21_m22 (Ne.symm D_b2_l11) D_m21_m22
    have z : A l11 m11 = 0 := by rcases h.binary l11 m11 with e | e; exacts [e, (k1 e).elim]
    have k : A l11 m12 = 1 := by linarith only [R_l11, c, z, A_le_one h l11 m12]
    apply @H m12 m11 <;> first | assumption | exact Ne.symm (by assumption) | rwa [h.symm] | linarith only [R_l11, R_l12, R_l21, R_l22, R_m11, R_m12, R_m21, R_m22] |
      exact (List.Perm.nodup_iff (by simp only [List.perm_cons]; exact List.Perm.swap _ _ _)).mp hnd |
      exact fun v hv => (List.Perm.mem_iff (by simp only [List.perm_cons]; exact List.Perm.swap _ _ _)).mp (hall v hv)
  wlog k2 : A l11 m21 = 1 generalizing m21 m22 with H
  · have c : A l11 m11 + A l11 m12 ≤ 1 := le_one_of h fun e1 e2 => no_c4 h hn4 hul11 hum11 hub1 hum12 e1 (by rw [h.symm]; exact hb1m11) hb1m12 (by rw [h.symm]; exact e2) Z_l11_b1 Z_m11_m12 (Ne.symm D_b1_l11) D_m11_m12
    have z : A l11 m21 = 0 := by rcases h.binary l11 m21 with e | e; exacts [e, (k2 e).elim]
    have k : A l11 m22 = 1 := by linarith only [R_l11, c, z, A_le_one h l11 m22]
    apply @H m22 m21 <;> first | assumption | exact Ne.symm (by assumption) | rwa [h.symm] | linarith only [R_l11, R_l12, R_l21, R_l22, R_m11, R_m12, R_m21, R_m22] |
      exact (List.Perm.nodup_iff (by simp only [List.perm_cons]; exact List.Perm.swap _ _ _)).mp hnd |
      exact fun v hv => (List.Perm.mem_iff (by simp only [List.perm_cons]; exact List.Perm.swap _ _ _)).mp (hall v hv)
  wlog k3 : A l21 m11 = 1 generalizing l21 l22 with H
  · have c : A l11 m11 + A l12 m11 ≤ 1 := le_one_of h fun e1 e2 => no_c4 h hn4 hul11 hua1 hul12 hum11 (by rw [h.symm]; exact ha1l11) ha1l12 e2 (by rw [h.symm]; exact e1) Z_l11_l12 (by rw [h.symm]; exact Z_m11_a1) D_l11_l12 D_a1_m11
    have z : A l21 m11 = 0 := by rcases h.binary l21 m11 with e | e; exacts [e, (k3 e).elim]
    have k : A l22 m11 = 1 := by linarith only [R_m11, c, z, k1, A_le_one h l22 m11, A_nonneg h l12 m11]
    apply @H l22 l21 <;> first | assumption | exact Ne.symm (by assumption) | rwa [h.symm] | linarith only [R_l11, R_l12, R_l21, R_l22, R_m11, R_m12, R_m21, R_m22] |
      exact (List.Perm.nodup_iff (by simp only [List.perm_cons]; exact List.Perm.swap _ _ _)).mp hnd |
      exact fun v hv => (List.Perm.mem_iff (by simp only [List.perm_cons]; exact List.Perm.swap _ _ _)).mp (hall v hv)
  have c_l21_m11 : A l21 m11 + A l21 m12 ≤ 1 :=
    le_one_of h fun e1 e2 => no_c4 h hn4 hul21 hum11 hub1 hum12 e1 (by rw [h.symm]; exact hb1m11) hb1m12 (by rw [h.symm]; exact e2) Z_l21_b1 Z_m11_m12 (Ne.symm D_b1_l21) D_m11_m12
  have c_l11_m21' : A l11 m21 + A l12 m21 ≤ 1 :=
    le_one_of h fun e1 e2 => no_c4 h hn4 hul11 hua1 hul12 hum21 (by rw [h.symm]; exact ha1l11) ha1l12 e2 (by rw [h.symm]; exact e1) Z_l11_l12 (by rw [h.symm]; exact Z_m21_a1) D_l11_l12 D_a1_m21
  have c_l11_l21_m11_m21 : A l11 m11 + A l21 m11 + A l11 m21 + A l21 m21 ≤ 3 :=
    le_three_of h fun e1 e2 e3 e4 => no_c4 h hn4 hul11 hum11 hul21 hum21 e1 (by rw [h.symm]; exact e2) e4 (by rw [h.symm]; exact e3) Z_l11_l21 Z_m11_m21 D_l11_l21 D_m11_m21
  have f_l11_m12 : A l11 m12 = 0 := by linarith only [R_l11, k1, k2, (A_nonneg h l11 m12), (A_nonneg h l11 m22)]
  have f_l11_m22 : A l11 m22 = 0 := by linarith only [R_l11, k1, f_l11_m12, k2]
  have f_l12_m11 : A l12 m11 = 0 := by linarith only [R_m11, k1, k3, (A_nonneg h l12 m11), (A_nonneg h l22 m11)]
  have f_l22_m11 : A l22 m11 = 0 := by linarith only [R_m11, k1, f_l12_m11, k3]
  have f_l21_m12 : A l21 m12 = 0 := by linarith only [c_l21_m11, k3, (A_nonneg h l21 m12)]
  have f_l12_m12 : A l12 m12 = 1 := by linarith only [R_m12, f_l11_m12, f_l21_m12, (A_le_one h l12 m12), (A_le_one h l22 m12)]
  have f_l22_m12 : A l22 m12 = 1 := by linarith only [R_m12, f_l11_m12, f_l12_m12, f_l21_m12]
  have f_l12_m21 : A l12 m21 = 0 := by linarith only [c_l11_m21', k2, (A_nonneg h l12 m21)]
  have f_l12_m22 : A l12 m22 = 1 := by linarith only [R_l12, f_l12_m11, f_l12_m12, f_l12_m21]
  have f_l21_m21 : A l21 m21 = 0 := by linarith only [c_l11_l21_m11_m21, k1, k3, k2, (A_nonneg h l21 m21)]
  have f_l21_m22 : A l21 m22 = 1 := by linarith only [R_l21, k3, f_l21_m12, f_l21_m21]
  have f_l22_m21 : A l22 m21 = 1 := by linarith only [R_m21, k2, f_l12_m21, f_l21_m21]
  have f_l22_m22 : A l22 m22 = 0 := by linarith only [R_l22, f_l22_m11, f_l22_m12, f_l22_m21]
  exact k14_final h u hk hd hX triF hcub ux uy hua1 hua2 hub1 hub2 hul11 hul12 hul21 hul22 hum11 hum12 hum21 hum22
    hxy hxa1 hxa2 hyb1 hyb2 ha1l11 ha1l12 ha2l21 ha2l22 hb1m11 hb1m12 hb2m21 hb2m22 k1 k2 f_l12_m12 f_l12_m22 k3 f_l21_m22 f_l22_m12 f_l22_m21 hnd hall

/-- The retained degree `k = 14` is impossible. -/
theorem no_k14_14 {A : Fin 36 → Fin 36 → ℤ} (h : Avoiding 3 (14 - 1) A) (u : Fin 36) (hmax : ∀ v, deg A v ≤ deg A u)
    (hk : deg A u = 14) : False := by
  classical
  have hq3 : ∀ x, A u x = 1 → cX A u x ≤ 3 := fun x hx => by
    have := h.red_cap u x hx; rwa [common_eq_cX h] at this
  have hq0 : ∀ x, 0 ≤ cX A u x := fun x => sum_nonneg (fun w _ => mul_nonneg (A_nonneg h u w) (A_nonneg h x w))
  have hd : ∀ x, deg A x ≤ 14 := fun x => hk ▸ hmax x
  have hu01 : ∀ x, A u x = 0 ∨ A u x = 1 := h.binary u
  have hdu : ∑ x, A u x = 14 := hk
  -- the cost row at `t = 6`: cost `(3 - q)(6 - q) + 2(7 - q)a`, budget `42`
  have cr : ∑ x, A u x * ((3 - cX A u x) * (6 - cX A u x) + 2 * (7 - cX A u x) * (14 - deg A x)) ≤ 42 := by
    have c0 := cost_row 14 h u 6 (by omega)
    rw [hk] at c0
    have e : ∀ x, A u x * costC 14 ((36 : ℕ) : ℤ) 14 6 (common A u x) (14 - deg A x) =
        A u x * ((3 - cX A u x) * (6 - cX A u x) + 2 * (7 - cX A u x) * (14 - deg A x)) := by
      intro x; rw [common_eq_cX h]; unfold costC; push_cast; ring
    have w : W 14 ((36 : ℕ) : ℤ) 14 6 3 14 = 42 := by unfold W; norm_num
    rw [sum_congr rfl (fun x _ => e x), w] at c0
    exact c0
  have hX : 8 * ∑ x, A u x * (14 - deg A x) ≤ 42 := by
    have pt : ∀ x, 8 * (A u x * (14 - deg A x)) ≤
        A u x * ((3 - cX A u x) * (6 - cX A u x) + 2 * (7 - cX A u x) * (14 - deg A x)) := by
      intro x
      rcases hu01 x with e | e
      · rw [e]; simp
      · rw [e]
        have q3 := hq3 x e; have q0 := hq0 x; have d := hd x
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 3 - cX A u x) (by linarith : (0 : ℤ) ≤ 6 - cX A u x),
          mul_nonneg (by linarith : (0 : ℤ) ≤ 3 - cX A u x) (by linarith : (0 : ℤ) ≤ 14 - deg A x)]
    have := sum_le_sum (fun x (_ : x ∈ univ) => pt x)
    rw [← mul_sum] at this
    linarith
  have aN : ∀ v, 0 ≤ A u v * (14 - deg A v) := fun v => mul_nonneg (A_nonneg h u v) (by linarith [hd v])
  -- step 1: no triangle in `H` (a triangle needs loss `≥ 6`)
  have noTri : ∀ x y z, A u x = 1 → A u y = 1 → A u z = 1 → A x y = 1 → A x z = 1 → A y z = 1 → False := by
    intro x y z ux uy uz exy exz eyz
    have k4 := k4_sum h ux uy uz exy exz eyz
    rw [hk] at k4; push_cast at k4
    have sub : ({x, y, z} : Finset (Fin 36)) ⊆ univ := subset_univ _
    have s := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => aN v)
    rw [sum_insert (by simp [red_ne h exy, red_ne h exz]), sum_insert (by simp [red_ne h eyz]), sum_singleton,
      ux, uy, uz] at s
    linarith
  have triF : ∀ x, A u x = 1 → ∀ p q, A u p = 1 → A u q = 1 → A x p = 1 → A x q = 1 → A p q = 0 := by
    intro x ux p q up uq xp xq
    rcases h.binary p q with e | e
    · exact e
    · exact (noTri x p q ux up uq xp xq e).elim
  -- step 2: girth `≥ 6` (`B_4 = -6`, `B_5 = -4`)
  have hn4 : ∀ D, cycB 14 ((36 : ℕ) : ℤ) (deg A u) 4 D 1 < 0 := by
    intro D; rw [hk]; unfold cycB; push_cast; linarith
  have hn5 : ∀ D, cycB 14 ((36 : ℕ) : ℤ) (deg A u) 5 D 2 < 0 := by
    intro D; rw [hk]; unfold cycB; push_cast; linarith
  -- good vertices are tight (`n + 14 = 2k`): their pages are cubic
  have goodCub : ∀ x, A u x = 1 → cX A u x = 3 → deg A x = 14 → ∀ v, A u v = 1 → A x v = 1 → cX A u v = 3 := by
    intro x hux hq hdx v uv xv
    obtain ⟨p1, p2, p3, u1, x1, u2, x2, u3, x3, n12, n13, n23, hall⟩ := pages3 h hq
    have ht : deg A u + deg A x = 14 + 14 := by rw [hk, hdx]
    have ind := triF x hux
    obtain ⟨c1, c2, -⟩ := tight_pair h hux u1 u2 x1 x2 (ind p1 p2 u1 u2 x1 x2) n12 hq ht
    obtain ⟨-, c3, -⟩ := tight_pair h hux u1 u3 x1 x3 (ind p1 p3 u1 u3 x1 x3) n13 hq ht
    rcases hall v uv xv with hv | hv | hv <;> rw [hv] <;> assumption
  -- step 3: a vertex of local degree 2 has loss `≥ 1` (the two-page bound); every vertex that is not good costs `≥ 8`
  have deg2low : ∀ x, A u x = 1 → cX A u x = 2 → deg A x ≤ 13 := by
    intro x ux qx
    obtain ⟨y, z, uy, xy, uz, xz, yz⟩ := pages2 h qx
    have tb := two_page_bound 14 h ux uy uz xy xz (triF x ux y z uy uz xy xz) yz
    rw [common_eq_cX h, common_eq_cX h, common_eq_cX h, qx, hk] at tb
    linarith [hq3 y uy, hq3 z uz]
  have g01 : ∀ v, 0 ≤ gd14 A u v ∧ gd14 A u v ≤ 1 := fun v => by unfold gd14; split_ifs <;> norm_num
  have cng : ∀ v, 8 * (A u v - A u v * gd14 A u v) ≤
      A u v * ((3 - cX A u v) * (6 - cX A u v) + 2 * (7 - cX A u v) * (14 - deg A v)) := by
    intro v
    rcases hu01 v with e | e
    · rw [e]; simp
    rw [e]
    have q3 := hq3 v e; have q0 := hq0 v; have d := hd v
    have : cX A u v = 0 ∨ cX A u v = 1 ∨ cX A u v = 2 ∨ cX A u v = 3 := by omega
    rcases this with c | c | c | c
    · simp only [gd14, c]; norm_num; linarith
    · simp only [gd14, c]; norm_num; linarith
    · have := deg2low v e c; simp only [gd14, c]; norm_num; linarith
    · simp only [gd14, c]; norm_num; split_ifs with dd
      · linarith
      · have : deg A v ≤ 13 := by omega
        linarith
  have hG : 9 ≤ ∑ v, A u v * gd14 A u v := by
    have := sum_le_sum (fun v (_ : v ∈ univ) => cng v)
    simp only [← mul_sum, sum_sub_distrib] at this
    rw [hdu] at this
    linarith
  -- every vertex costs `≥ 0`; a non-cubic leaf and its parent cost `≥ 22` (the two-page bound)
  have cnn : ∀ v, 0 ≤ cost14 A u v := by
    intro v; unfold cost14
    rcases hu01 v with e | e
    · rw [e]; simp
    · rw [e]
      have q3 := hq3 v e; have q0 := hq0 v; have d := hd v
      rw [one_mul]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
  have cr' : ∑ v, cost14 A u v ≤ 42 := cr
  have pairCost : ∀ p l s, A u p = 1 → A u l = 1 → A u s = 1 → A p l = 1 → A p s = 1 → l ≠ s →
      cX A u p = 3 → cX A u l < 3 → 22 ≤ cost14 A u p + cost14 A u l := by
    intro p l s up ul us pl ps ls qp ql
    have q1 : 1 ≤ cX A u l := by
      have := single_le_sum (f := fun w => A u w * A l w)
        (fun w _ => mul_nonneg (A_nonneg h u w) (A_nonneg h l w)) (mem_univ p)
      rw [up, h.symm l p, pl] at this
      have e : cX A u l = ∑ w, A u w * A l w := rfl
      linarith
    have tb := two_page_bound 14 h up ul us pl ps (triF p up l s ul us pl ps) ls
    rw [common_eq_cX h, common_eq_cX h, common_eq_cX h, qp, hk] at tb
    have qs := hq3 s us
    have dl := hd l; have dp := hd p
    unfold cost14; rw [up, ul, qp]
    have : cX A u l = 1 ∨ cX A u l = 2 := by omega
    rcases this with c | c
    · rw [c] at tb ⊢; linarith
    · have := deg2low l ul c; rw [c] at tb ⊢; linarith
  have four : ∀ p1 p2 p3 p4, p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      cost14 A u p1 + cost14 A u p2 + cost14 A u p3 + cost14 A u p4 ≤ 42 := by
    intro p1 p2 p3 p4 n12 n13 n14 n23 n24 n34
    have sub : ({p1, p2, p3, p4} : Finset (Fin 36)) ⊆ univ := subset_univ _
    have s := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => cnn v)
    rw [sum_insert (by simp [n12, n13, n14]), sum_insert (by simp [n23, n24]), sum_insert (by simp [n34]),
      sum_singleton] at s
    linarith
  -- step 4: two adjacent good vertices (otherwise `27 ≤ 3 · 5`)
  have gg : ∃ x y, A u x = 1 ∧ cX A u x = 3 ∧ deg A x = 14 ∧ A u y = 1 ∧ cX A u y = 3 ∧ deg A y = 14 ∧
      A x y = 1 := by
    by_contra hno
    push Not at hno
    have S1 : ∀ v, A u v * gd14 A u v * (∑ w, A u w * A v w * (1 - gd14 A u w)) = 3 * (A u v * gd14 A u v) := by
      intro v
      rcases hu01 v with e | e
      · rw [e]; ring
      by_cases g : cX A u v = 3 ∧ deg A v = 14
      · have g1 : gd14 A u v = 1 := by simp [gd14, g]
        have : ∑ w, A u w * A v w * (1 - gd14 A u w) = ∑ w, A u w * A v w := sum_congr rfl (fun w _ => by
          rcases hu01 w with a | a
          · rw [a]; ring
          rcases h.binary v w with c | c
          · rw [c]; ring
          have : gd14 A u w = 0 := by
            by_contra hne
            have gw : cX A u w = 3 ∧ deg A w = 14 := by
              by_contra c'; exact hne (by simp [gd14, c'])
            exact hno v w e g.1 g.2 a gw.1 gw.2 c
          rw [a, c, this]; ring)
        rw [this, g1, e]
        have : ∑ w, A u w * A v w = 3 := g.1
        rw [this]; ring
      · have g0 : gd14 A u v = 0 := by simp [gd14, g]
        rw [g0]; ring
    have S2 : ∀ w, A u w * (1 - gd14 A u w) * (∑ v, A u v * gd14 A u v * A v w) ≤ 3 * (A u w * (1 - gd14 A u w)) := by
      intro w
      rcases hu01 w with e | e
      · rw [e]; simp
      rw [e]
      have b1 : ∑ v, A u v * gd14 A u v * A v w ≤ ∑ v, A u v * A w v := sum_le_sum (fun v _ => by
        rw [h.symm v w]
        have := g01 v
        rcases hu01 v with a | a <;> rcases h.binary w v with c | c <;> rw [a, c] <;> nlinarith)
      have : ∑ v, A u v * A w v ≤ 3 := hq3 w e
      have := g01 w
      nlinarith
    have tot : ∑ v, ∑ w, A u v * gd14 A u v * (A u w * A v w * (1 - gd14 A u w)) =
        ∑ w, ∑ v, A u w * (1 - gd14 A u w) * (A u v * gd14 A u v * A v w) := by
      rw [sum_comm]; apply sum_congr rfl; intro w _; apply sum_congr rfl; intro v _; ring
    simp only [← mul_sum] at tot
    rw [sum_congr rfl (fun v _ => S1 v)] at tot
    have := sum_le_sum (fun w (_ : w ∈ univ) => S2 w)
    rw [← tot, ← mul_sum, ← mul_sum] at this
    simp only [mul_sub, mul_one, sum_sub_distrib] at this
    rw [hdu] at this
    linarith
  obtain ⟨x, y, ux, qx, dx, uy, qy, dy, hxy⟩ := gg
  -- step 5: the double tree of `xy` is all of `H`
  obtain ⟨a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22, hxa1, hxa2, hyb1, hyb2, ha1l11, ha1l12, ha2l21,
    ha2l22, hb1m11, hb1m12, hb2m21, hb2m22, hin, hnd⟩ :=
    double_tree h ux uy hxy qx qy (goodCub x ux qx dx) (goodCub y uy qy dy) (triF x ux) (triF y uy) hn4 hn5
  have hall := mem_of_full h hnd hin (by rw [hk]; rfl)
  -- step 5b: `H` is cubic
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd'
  obtain ⟨⟨D_x_y, D_x_a1, D_x_a2, D_x_b1, D_x_b2, D_x_l11, D_x_l12, D_x_l21, D_x_l22, D_x_m11, D_x_m12, D_x_m21, D_x_m22⟩, ⟨D_y_a1, D_y_a2, D_y_b1, D_y_b2, D_y_l11, D_y_l12, D_y_l21, D_y_l22, D_y_m11, D_y_m12, D_y_m21, D_y_m22⟩, ⟨D_a1_a2, D_a1_b1, D_a1_b2, D_a1_l11, D_a1_l12, D_a1_l21, D_a1_l22, D_a1_m11, D_a1_m12, D_a1_m21, D_a1_m22⟩, ⟨D_a2_b1, D_a2_b2, D_a2_l11, D_a2_l12, D_a2_l21, D_a2_l22, D_a2_m11, D_a2_m12, D_a2_m21, D_a2_m22⟩, ⟨D_b1_b2, D_b1_l11, D_b1_l12, D_b1_l21, D_b1_l22, D_b1_m11, D_b1_m12, D_b1_m21, D_b1_m22⟩, ⟨D_b2_l11, D_b2_l12, D_b2_l21, D_b2_l22, D_b2_m11, D_b2_m12, D_b2_m21, D_b2_m22⟩, ⟨D_l11_l12, D_l11_l21, D_l11_l22, D_l11_m11, D_l11_m12, D_l11_m21, D_l11_m22⟩, ⟨D_l12_l21, D_l12_l22, D_l12_m11, D_l12_m12, D_l12_m21, D_l12_m22⟩, ⟨D_l21_l22, D_l21_m11, D_l21_m12, D_l21_m21, D_l21_m22⟩, ⟨D_l22_m11, D_l22_m12, D_l22_m21, D_l22_m22⟩, ⟨D_m11_m12, D_m11_m21, D_m11_m22⟩, ⟨D_m12_m21, D_m12_m22⟩, D_m21_m22⟩ := hnd'
  have hua1 : A u a1 = 1 := hin a1 (by simp)
  have hua2 : A u a2 = 1 := hin a2 (by simp)
  have hub1 : A u b1 = 1 := hin b1 (by simp)
  have hub2 : A u b2 = 1 := hin b2 (by simp)
  have hul11 : A u l11 = 1 := hin l11 (by simp)
  have hul12 : A u l12 = 1 := hin l12 (by simp)
  have hul21 : A u l21 = 1 := hin l21 (by simp)
  have hul22 : A u l22 = 1 := hin l22 (by simp)
  have hum11 : A u m11 = 1 := hin m11 (by simp)
  have hum12 : A u m12 = 1 := hin m12 (by simp)
  have hum21 : A u m21 = 1 := hin m21 (by simp)
  have hum22 : A u m22 = 1 := hin m22 (by simp)
  have qa1 := goodCub x ux qx dx a1 hua1 hxa1
  have qa2 := goodCub x ux qx dx a2 hua2 hxa2
  have qb1 := goodCub y uy qy dy b1 hub1 hyb1
  have qb2 := goodCub y uy qy dy b2 hub2 hyb2
  have hux' := ux
  have huy' := uy
  have ex_x := exact3 h qx uy hua1 hua2 hxy hxa1 hxa2 D_y_a1 D_y_a2 D_a1_a2
  have ex_y := exact3 h qy ux hub1 hub2 (by rw [h.symm]; exact hxy) hyb1 hyb2 D_x_b1 D_x_b2 D_b1_b2
  have ex_a1 := exact3 h qa1 ux hul11 hul12 (by rw [h.symm]; exact hxa1) ha1l11 ha1l12 D_x_l11 D_x_l12 D_l11_l12
  have ex_a2 := exact3 h qa2 ux hul21 hul22 (by rw [h.symm]; exact hxa2) ha2l21 ha2l22 D_x_l21 D_x_l22 D_l21_l22
  have ex_b1 := exact3 h qb1 uy hum11 hum12 (by rw [h.symm]; exact hyb1) hb1m11 hb1m12 D_y_m11 D_y_m12 D_m11_m12
  have ex_b2 := exact3 h qb2 uy hum21 hum22 (by rw [h.symm]; exact hyb2) hb2m21 hb2m22 D_y_m21 D_y_m22 D_m21_m22
  have Z_l11_x : A l11 x = 0 := zero_of_exact3 h ex_x hul11 (Ne.symm D_y_l11) (Ne.symm D_a1_l11) (Ne.symm D_a2_l11)
  have Z_l11_y : A l11 y = 0 := zero_of_exact3 h ex_y hul11 (Ne.symm D_x_l11) (Ne.symm D_b1_l11) (Ne.symm D_b2_l11)
  have Z_l11_a2 : A l11 a2 = 0 := zero_of_exact3 h ex_a2 hul11 (Ne.symm D_x_l11) D_l11_l21 D_l11_l22
  have Z_l11_b1 : A l11 b1 = 0 := zero_of_exact3 h ex_b1 hul11 (Ne.symm D_y_l11) D_l11_m11 D_l11_m12
  have Z_l11_b2 : A l11 b2 = 0 := zero_of_exact3 h ex_b2 hul11 (Ne.symm D_y_l11) D_l11_m21 D_l11_m22
  have Z_l12_x : A l12 x = 0 := zero_of_exact3 h ex_x hul12 (Ne.symm D_y_l12) (Ne.symm D_a1_l12) (Ne.symm D_a2_l12)
  have Z_l12_y : A l12 y = 0 := zero_of_exact3 h ex_y hul12 (Ne.symm D_x_l12) (Ne.symm D_b1_l12) (Ne.symm D_b2_l12)
  have Z_l12_a2 : A l12 a2 = 0 := zero_of_exact3 h ex_a2 hul12 (Ne.symm D_x_l12) D_l12_l21 D_l12_l22
  have Z_l12_b1 : A l12 b1 = 0 := zero_of_exact3 h ex_b1 hul12 (Ne.symm D_y_l12) D_l12_m11 D_l12_m12
  have Z_l12_b2 : A l12 b2 = 0 := zero_of_exact3 h ex_b2 hul12 (Ne.symm D_y_l12) D_l12_m21 D_l12_m22
  have Z_l21_x : A l21 x = 0 := zero_of_exact3 h ex_x hul21 (Ne.symm D_y_l21) (Ne.symm D_a1_l21) (Ne.symm D_a2_l21)
  have Z_l21_y : A l21 y = 0 := zero_of_exact3 h ex_y hul21 (Ne.symm D_x_l21) (Ne.symm D_b1_l21) (Ne.symm D_b2_l21)
  have Z_l21_a1 : A l21 a1 = 0 := zero_of_exact3 h ex_a1 hul21 (Ne.symm D_x_l21) (Ne.symm D_l11_l21) (Ne.symm D_l12_l21)
  have Z_l21_b1 : A l21 b1 = 0 := zero_of_exact3 h ex_b1 hul21 (Ne.symm D_y_l21) D_l21_m11 D_l21_m12
  have Z_l21_b2 : A l21 b2 = 0 := zero_of_exact3 h ex_b2 hul21 (Ne.symm D_y_l21) D_l21_m21 D_l21_m22
  have Z_l22_x : A l22 x = 0 := zero_of_exact3 h ex_x hul22 (Ne.symm D_y_l22) (Ne.symm D_a1_l22) (Ne.symm D_a2_l22)
  have Z_l22_y : A l22 y = 0 := zero_of_exact3 h ex_y hul22 (Ne.symm D_x_l22) (Ne.symm D_b1_l22) (Ne.symm D_b2_l22)
  have Z_l22_a1 : A l22 a1 = 0 := zero_of_exact3 h ex_a1 hul22 (Ne.symm D_x_l22) (Ne.symm D_l11_l22) (Ne.symm D_l12_l22)
  have Z_l22_b1 : A l22 b1 = 0 := zero_of_exact3 h ex_b1 hul22 (Ne.symm D_y_l22) D_l22_m11 D_l22_m12
  have Z_l22_b2 : A l22 b2 = 0 := zero_of_exact3 h ex_b2 hul22 (Ne.symm D_y_l22) D_l22_m21 D_l22_m22
  have Z_m11_x : A m11 x = 0 := zero_of_exact3 h ex_x hum11 (Ne.symm D_y_m11) (Ne.symm D_a1_m11) (Ne.symm D_a2_m11)
  have Z_m11_y : A m11 y = 0 := zero_of_exact3 h ex_y hum11 (Ne.symm D_x_m11) (Ne.symm D_b1_m11) (Ne.symm D_b2_m11)
  have Z_m11_a1 : A m11 a1 = 0 := zero_of_exact3 h ex_a1 hum11 (Ne.symm D_x_m11) (Ne.symm D_l11_m11) (Ne.symm D_l12_m11)
  have Z_m11_a2 : A m11 a2 = 0 := zero_of_exact3 h ex_a2 hum11 (Ne.symm D_x_m11) (Ne.symm D_l21_m11) (Ne.symm D_l22_m11)
  have Z_m11_b2 : A m11 b2 = 0 := zero_of_exact3 h ex_b2 hum11 (Ne.symm D_y_m11) D_m11_m21 D_m11_m22
  have Z_m12_x : A m12 x = 0 := zero_of_exact3 h ex_x hum12 (Ne.symm D_y_m12) (Ne.symm D_a1_m12) (Ne.symm D_a2_m12)
  have Z_m12_y : A m12 y = 0 := zero_of_exact3 h ex_y hum12 (Ne.symm D_x_m12) (Ne.symm D_b1_m12) (Ne.symm D_b2_m12)
  have Z_m12_a1 : A m12 a1 = 0 := zero_of_exact3 h ex_a1 hum12 (Ne.symm D_x_m12) (Ne.symm D_l11_m12) (Ne.symm D_l12_m12)
  have Z_m12_a2 : A m12 a2 = 0 := zero_of_exact3 h ex_a2 hum12 (Ne.symm D_x_m12) (Ne.symm D_l21_m12) (Ne.symm D_l22_m12)
  have Z_m12_b2 : A m12 b2 = 0 := zero_of_exact3 h ex_b2 hum12 (Ne.symm D_y_m12) D_m12_m21 D_m12_m22
  have Z_m21_x : A m21 x = 0 := zero_of_exact3 h ex_x hum21 (Ne.symm D_y_m21) (Ne.symm D_a1_m21) (Ne.symm D_a2_m21)
  have Z_m21_y : A m21 y = 0 := zero_of_exact3 h ex_y hum21 (Ne.symm D_x_m21) (Ne.symm D_b1_m21) (Ne.symm D_b2_m21)
  have Z_m21_a1 : A m21 a1 = 0 := zero_of_exact3 h ex_a1 hum21 (Ne.symm D_x_m21) (Ne.symm D_l11_m21) (Ne.symm D_l12_m21)
  have Z_m21_a2 : A m21 a2 = 0 := zero_of_exact3 h ex_a2 hum21 (Ne.symm D_x_m21) (Ne.symm D_l21_m21) (Ne.symm D_l22_m21)
  have Z_m21_b1 : A m21 b1 = 0 := zero_of_exact3 h ex_b1 hum21 (Ne.symm D_y_m21) (Ne.symm D_m11_m21) (Ne.symm D_m12_m21)
  have Z_m22_x : A m22 x = 0 := zero_of_exact3 h ex_x hum22 (Ne.symm D_y_m22) (Ne.symm D_a1_m22) (Ne.symm D_a2_m22)
  have Z_m22_y : A m22 y = 0 := zero_of_exact3 h ex_y hum22 (Ne.symm D_x_m22) (Ne.symm D_b1_m22) (Ne.symm D_b2_m22)
  have Z_m22_a1 : A m22 a1 = 0 := zero_of_exact3 h ex_a1 hum22 (Ne.symm D_x_m22) (Ne.symm D_l11_m22) (Ne.symm D_l12_m22)
  have Z_m22_a2 : A m22 a2 = 0 := zero_of_exact3 h ex_a2 hum22 (Ne.symm D_x_m22) (Ne.symm D_l21_m22) (Ne.symm D_l22_m22)
  have Z_m22_b1 : A m22 b1 = 0 := zero_of_exact3 h ex_b1 hum22 (Ne.symm D_y_m22) (Ne.symm D_m11_m22) (Ne.symm D_m12_m22)
  have Z_l11_l12 : A l11 l12 = 0 := triF a1 hua1 l11 l12 hul11 hul12 ha1l11 ha1l12
  have Z_l12_l11 : A l12 l11 = 0 := triF a1 hua1 l12 l11 hul12 hul11 ha1l12 ha1l11
  have Z_l21_l22 : A l21 l22 = 0 := triF a2 hua2 l21 l22 hul21 hul22 ha2l21 ha2l22
  have Z_l22_l21 : A l22 l21 = 0 := triF a2 hua2 l22 l21 hul22 hul21 ha2l22 ha2l21
  have Z_m11_m12 : A m11 m12 = 0 := triF b1 hub1 m11 m12 hum11 hum12 hb1m11 hb1m12
  have Z_m12_m11 : A m12 m11 = 0 := triF b1 hub1 m12 m11 hum12 hum11 hb1m12 hb1m11
  have Z_m21_m22 : A m21 m22 = 0 := triF b2 hub2 m21 m22 hum21 hum22 hb2m21 hb2m22
  have Z_m22_m21 : A m22 m21 = 0 := triF b2 hub2 m22 m21 hum22 hum21 hb2m22 hb2m21
  have Z_a1_a2 : A a1 a2 = 0 := triF x ux a1 a2 hua1 hua2 hxa1 hxa2
  have Z_b1_b2 : A b1 b2 = 0 := triF y uy b1 b2 hub1 hub2 hyb1 hyb2
  have Z_l11_l21 : A l11 l21 = 0 := by
    rcases h.binary l11 l21 with e | e
    · exact e
    · exact (no_c5 h hn5 ux hua1 hul11 hul21 hua2 hxa1 ha1l11 e (by rw [h.symm]; exact ha2l21) (by rw [h.symm]; exact hxa2)
        (by rw [h.symm]; exact Z_l11_x) (by rw [h.symm]; exact Z_l21_x) (by rw [h.symm]; exact Z_l21_a1) Z_a1_a2 Z_l11_a2 D_x_l11 D_x_l21 D_a1_l21 D_a1_a2 (Ne.symm D_a2_l11)).elim
  have Z_l11_l22 : A l11 l22 = 0 := by
    rcases h.binary l11 l22 with e | e
    · exact e
    · exact (no_c5 h hn5 ux hua1 hul11 hul22 hua2 hxa1 ha1l11 e (by rw [h.symm]; exact ha2l22) (by rw [h.symm]; exact hxa2)
        (by rw [h.symm]; exact Z_l11_x) (by rw [h.symm]; exact Z_l22_x) (by rw [h.symm]; exact Z_l22_a1) Z_a1_a2 Z_l11_a2 D_x_l11 D_x_l22 D_a1_l22 D_a1_a2 (Ne.symm D_a2_l11)).elim
  have Z_l12_l21 : A l12 l21 = 0 := by
    rcases h.binary l12 l21 with e | e
    · exact e
    · exact (no_c5 h hn5 ux hua1 hul12 hul21 hua2 hxa1 ha1l12 e (by rw [h.symm]; exact ha2l21) (by rw [h.symm]; exact hxa2)
        (by rw [h.symm]; exact Z_l12_x) (by rw [h.symm]; exact Z_l21_x) (by rw [h.symm]; exact Z_l21_a1) Z_a1_a2 Z_l12_a2 D_x_l12 D_x_l21 D_a1_l21 D_a1_a2 (Ne.symm D_a2_l12)).elim
  have Z_l12_l22 : A l12 l22 = 0 := by
    rcases h.binary l12 l22 with e | e
    · exact e
    · exact (no_c5 h hn5 ux hua1 hul12 hul22 hua2 hxa1 ha1l12 e (by rw [h.symm]; exact ha2l22) (by rw [h.symm]; exact hxa2)
        (by rw [h.symm]; exact Z_l12_x) (by rw [h.symm]; exact Z_l22_x) (by rw [h.symm]; exact Z_l22_a1) Z_a1_a2 Z_l12_a2 D_x_l12 D_x_l22 D_a1_l22 D_a1_a2 (Ne.symm D_a2_l12)).elim
  have Z_l21_l11 : A l21 l11 = 0 := by rw [h.symm]; exact Z_l11_l21
  have Z_l21_l12 : A l21 l12 = 0 := by rw [h.symm]; exact Z_l12_l21
  have Z_l22_l11 : A l22 l11 = 0 := by rw [h.symm]; exact Z_l11_l22
  have Z_l22_l12 : A l22 l12 = 0 := by rw [h.symm]; exact Z_l12_l22
  have Z_m11_m21 : A m11 m21 = 0 := by
    rcases h.binary m11 m21 with e | e
    · exact e
    · exact (no_c5 h hn5 uy hub1 hum11 hum21 hub2 hyb1 hb1m11 e (by rw [h.symm]; exact hb2m21) (by rw [h.symm]; exact hyb2)
        (by rw [h.symm]; exact Z_m11_y) (by rw [h.symm]; exact Z_m21_y) (by rw [h.symm]; exact Z_m21_b1) Z_b1_b2 Z_m11_b2 D_y_m11 D_y_m21 D_b1_m21 D_b1_b2 (Ne.symm D_b2_m11)).elim
  have Z_m11_m22 : A m11 m22 = 0 := by
    rcases h.binary m11 m22 with e | e
    · exact e
    · exact (no_c5 h hn5 uy hub1 hum11 hum22 hub2 hyb1 hb1m11 e (by rw [h.symm]; exact hb2m22) (by rw [h.symm]; exact hyb2)
        (by rw [h.symm]; exact Z_m11_y) (by rw [h.symm]; exact Z_m22_y) (by rw [h.symm]; exact Z_m22_b1) Z_b1_b2 Z_m11_b2 D_y_m11 D_y_m22 D_b1_m22 D_b1_b2 (Ne.symm D_b2_m11)).elim
  have Z_m12_m21 : A m12 m21 = 0 := by
    rcases h.binary m12 m21 with e | e
    · exact e
    · exact (no_c5 h hn5 uy hub1 hum12 hum21 hub2 hyb1 hb1m12 e (by rw [h.symm]; exact hb2m21) (by rw [h.symm]; exact hyb2)
        (by rw [h.symm]; exact Z_m12_y) (by rw [h.symm]; exact Z_m21_y) (by rw [h.symm]; exact Z_m21_b1) Z_b1_b2 Z_m12_b2 D_y_m12 D_y_m21 D_b1_m21 D_b1_b2 (Ne.symm D_b2_m12)).elim
  have Z_m12_m22 : A m12 m22 = 0 := by
    rcases h.binary m12 m22 with e | e
    · exact e
    · exact (no_c5 h hn5 uy hub1 hum12 hum22 hub2 hyb1 hb1m12 e (by rw [h.symm]; exact hb2m22) (by rw [h.symm]; exact hyb2)
        (by rw [h.symm]; exact Z_m12_y) (by rw [h.symm]; exact Z_m22_y) (by rw [h.symm]; exact Z_m22_b1) Z_b1_b2 Z_m12_b2 D_y_m12 D_y_m22 D_b1_m22 D_b1_b2 (Ne.symm D_b2_m12)).elim
  have Z_m21_m11 : A m21 m11 = 0 := by rw [h.symm]; exact Z_m11_m21
  have Z_m21_m12 : A m21 m12 = 0 := by rw [h.symm]; exact Z_m12_m21
  have Z_m22_m11 : A m22 m11 = 0 := by rw [h.symm]; exact Z_m11_m22
  have Z_m22_m12 : A m22 m12 = 0 := by rw [h.symm]; exact Z_m12_m22
  have F_l11 : cX A u l11 = _ := sum_H_list h hnd hin hall (fun v => A l11 v)
  simp only [List.map, List.sum_cons, List.sum_nil] at F_l11
  rw [Z_l11_x, Z_l11_y, (show A l11 a1 = 1 by rw [h.symm]; exact ha1l11), Z_l11_a2, Z_l11_b1, Z_l11_b2, h.loopless l11, Z_l11_l12, Z_l11_l21, Z_l11_l22] at F_l11
  have F_l12 : cX A u l12 = _ := sum_H_list h hnd hin hall (fun v => A l12 v)
  simp only [List.map, List.sum_cons, List.sum_nil] at F_l12
  rw [Z_l12_x, Z_l12_y, (show A l12 a1 = 1 by rw [h.symm]; exact ha1l12), Z_l12_a2, Z_l12_b1, Z_l12_b2, Z_l12_l11, h.loopless l12, Z_l12_l21, Z_l12_l22] at F_l12
  have F_l21 : cX A u l21 = _ := sum_H_list h hnd hin hall (fun v => A l21 v)
  simp only [List.map, List.sum_cons, List.sum_nil] at F_l21
  rw [Z_l21_x, Z_l21_y, Z_l21_a1, (show A l21 a2 = 1 by rw [h.symm]; exact ha2l21), Z_l21_b1, Z_l21_b2, Z_l21_l11, Z_l21_l12, h.loopless l21, Z_l21_l22] at F_l21
  have F_l22 : cX A u l22 = _ := sum_H_list h hnd hin hall (fun v => A l22 v)
  simp only [List.map, List.sum_cons, List.sum_nil] at F_l22
  rw [Z_l22_x, Z_l22_y, Z_l22_a1, (show A l22 a2 = 1 by rw [h.symm]; exact ha2l22), Z_l22_b1, Z_l22_b2, Z_l22_l11, Z_l22_l12, Z_l22_l21, h.loopless l22] at F_l22
  have F_m11 : cX A u m11 = _ := sum_H_list h hnd hin hall (fun v => A m11 v)
  simp only [List.map, List.sum_cons, List.sum_nil] at F_m11
  rw [Z_m11_x, Z_m11_y, Z_m11_a1, Z_m11_a2, (show A m11 b1 = 1 by rw [h.symm]; exact hb1m11), Z_m11_b2, h.loopless m11, Z_m11_m12, Z_m11_m21, Z_m11_m22] at F_m11
  have F_m12 : cX A u m12 = _ := sum_H_list h hnd hin hall (fun v => A m12 v)
  simp only [List.map, List.sum_cons, List.sum_nil] at F_m12
  rw [Z_m12_x, Z_m12_y, Z_m12_a1, Z_m12_a2, (show A m12 b1 = 1 by rw [h.symm]; exact hb1m12), Z_m12_b2, Z_m12_m11, h.loopless m12, Z_m12_m21, Z_m12_m22] at F_m12
  have F_m21 : cX A u m21 = _ := sum_H_list h hnd hin hall (fun v => A m21 v)
  simp only [List.map, List.sum_cons, List.sum_nil] at F_m21
  rw [Z_m21_x, Z_m21_y, Z_m21_a1, Z_m21_a2, Z_m21_b1, (show A m21 b2 = 1 by rw [h.symm]; exact hb2m21), Z_m21_m11, Z_m21_m12, h.loopless m21, Z_m21_m22] at F_m21
  have F_m22 : cX A u m22 = _ := sum_H_list h hnd hin hall (fun v => A m22 v)
  simp only [List.map, List.sum_cons, List.sum_nil] at F_m22
  rw [Z_m22_x, Z_m22_y, Z_m22_a1, Z_m22_a2, Z_m22_b1, (show A m22 b2 = 1 by rw [h.symm]; exact hb2m22), Z_m22_m11, Z_m22_m12, Z_m22_m21, h.loopless m22] at F_m22
  have hdef : (3 - cX A u l11) + (3 - cX A u l12) + (3 - cX A u l21) + (3 - cX A u l22) =
      (3 - cX A u m11) + (3 - cX A u m12) + (3 - cX A u m21) + (3 - cX A u m22) := by
    linarith [h.symm m11 l11, h.symm m11 l12, h.symm m11 l21, h.symm m11 l22, h.symm m12 l11, h.symm m12 l12, h.symm m12 l21, h.symm m12 l22, h.symm m21 l11, h.symm m21 l12, h.symm m21 l21, h.symm m21 l22, h.symm m22 l11, h.symm m22 l12, h.symm m22 l21, h.symm m22 l22]
  have C_l11 : cX A u l11 = 3 := by
    by_contra hc
    have lt : cX A u l11 < 3 := lt_of_le_of_ne (hq3 l11 hul11) hc
    have pa := pairCost a1 l11 l12 hua1 hul11 hul12 ha1l11 ha1l12 D_l11_l12 qa1 lt
    have : cX A u m11 < 3 ∨ cX A u m12 < 3 ∨ cX A u m21 < 3 ∨ cX A u m22 < 3 := by
      by_contra hc'
      simp only [not_or, not_lt] at hc'
      linarith [hq3 l11 hul11, hq3 l12 hul12, hq3 l21 hul21, hq3 l22 hul22, hq3 m11 hum11, hq3 m12 hum12, hq3 m21 hum21, hq3 m22 hum22]
    rcases this with mb | mb | mb | mb
    · have pb := pairCost b1 m11 m12 hub1 hum11 hum12 hb1m11 hb1m12 D_m11_m12 qb1 mb
      have := four a1 l11 b1 m11 D_a1_l11 D_a1_b1 D_a1_m11 (Ne.symm D_b1_l11) D_l11_m11 D_b1_m11
      linarith
    · have pb := pairCost b1 m12 m11 hub1 hum12 hum11 hb1m12 hb1m11 (Ne.symm D_m11_m12) qb1 mb
      have := four a1 l11 b1 m12 D_a1_l11 D_a1_b1 D_a1_m12 (Ne.symm D_b1_l11) D_l11_m12 D_b1_m12
      linarith
    · have pb := pairCost b2 m21 m22 hub2 hum21 hum22 hb2m21 hb2m22 D_m21_m22 qb2 mb
      have := four a1 l11 b2 m21 D_a1_l11 D_a1_b2 D_a1_m21 (Ne.symm D_b2_l11) D_l11_m21 D_b2_m21
      linarith
    · have pb := pairCost b2 m22 m21 hub2 hum22 hum21 hb2m22 hb2m21 (Ne.symm D_m21_m22) qb2 mb
      have := four a1 l11 b2 m22 D_a1_l11 D_a1_b2 D_a1_m22 (Ne.symm D_b2_l11) D_l11_m22 D_b2_m22
      linarith
  have C_l12 : cX A u l12 = 3 := by
    by_contra hc
    have lt : cX A u l12 < 3 := lt_of_le_of_ne (hq3 l12 hul12) hc
    have pa := pairCost a1 l12 l11 hua1 hul12 hul11 ha1l12 ha1l11 (Ne.symm D_l11_l12) qa1 lt
    have : cX A u m11 < 3 ∨ cX A u m12 < 3 ∨ cX A u m21 < 3 ∨ cX A u m22 < 3 := by
      by_contra hc'
      simp only [not_or, not_lt] at hc'
      linarith [hq3 l11 hul11, hq3 l12 hul12, hq3 l21 hul21, hq3 l22 hul22, hq3 m11 hum11, hq3 m12 hum12, hq3 m21 hum21, hq3 m22 hum22]
    rcases this with mb | mb | mb | mb
    · have pb := pairCost b1 m11 m12 hub1 hum11 hum12 hb1m11 hb1m12 D_m11_m12 qb1 mb
      have := four a1 l12 b1 m11 D_a1_l12 D_a1_b1 D_a1_m11 (Ne.symm D_b1_l12) D_l12_m11 D_b1_m11
      linarith
    · have pb := pairCost b1 m12 m11 hub1 hum12 hum11 hb1m12 hb1m11 (Ne.symm D_m11_m12) qb1 mb
      have := four a1 l12 b1 m12 D_a1_l12 D_a1_b1 D_a1_m12 (Ne.symm D_b1_l12) D_l12_m12 D_b1_m12
      linarith
    · have pb := pairCost b2 m21 m22 hub2 hum21 hum22 hb2m21 hb2m22 D_m21_m22 qb2 mb
      have := four a1 l12 b2 m21 D_a1_l12 D_a1_b2 D_a1_m21 (Ne.symm D_b2_l12) D_l12_m21 D_b2_m21
      linarith
    · have pb := pairCost b2 m22 m21 hub2 hum22 hum21 hb2m22 hb2m21 (Ne.symm D_m21_m22) qb2 mb
      have := four a1 l12 b2 m22 D_a1_l12 D_a1_b2 D_a1_m22 (Ne.symm D_b2_l12) D_l12_m22 D_b2_m22
      linarith
  have C_l21 : cX A u l21 = 3 := by
    by_contra hc
    have lt : cX A u l21 < 3 := lt_of_le_of_ne (hq3 l21 hul21) hc
    have pa := pairCost a2 l21 l22 hua2 hul21 hul22 ha2l21 ha2l22 D_l21_l22 qa2 lt
    have : cX A u m11 < 3 ∨ cX A u m12 < 3 ∨ cX A u m21 < 3 ∨ cX A u m22 < 3 := by
      by_contra hc'
      simp only [not_or, not_lt] at hc'
      linarith [hq3 l11 hul11, hq3 l12 hul12, hq3 l21 hul21, hq3 l22 hul22, hq3 m11 hum11, hq3 m12 hum12, hq3 m21 hum21, hq3 m22 hum22]
    rcases this with mb | mb | mb | mb
    · have pb := pairCost b1 m11 m12 hub1 hum11 hum12 hb1m11 hb1m12 D_m11_m12 qb1 mb
      have := four a2 l21 b1 m11 D_a2_l21 D_a2_b1 D_a2_m11 (Ne.symm D_b1_l21) D_l21_m11 D_b1_m11
      linarith
    · have pb := pairCost b1 m12 m11 hub1 hum12 hum11 hb1m12 hb1m11 (Ne.symm D_m11_m12) qb1 mb
      have := four a2 l21 b1 m12 D_a2_l21 D_a2_b1 D_a2_m12 (Ne.symm D_b1_l21) D_l21_m12 D_b1_m12
      linarith
    · have pb := pairCost b2 m21 m22 hub2 hum21 hum22 hb2m21 hb2m22 D_m21_m22 qb2 mb
      have := four a2 l21 b2 m21 D_a2_l21 D_a2_b2 D_a2_m21 (Ne.symm D_b2_l21) D_l21_m21 D_b2_m21
      linarith
    · have pb := pairCost b2 m22 m21 hub2 hum22 hum21 hb2m22 hb2m21 (Ne.symm D_m21_m22) qb2 mb
      have := four a2 l21 b2 m22 D_a2_l21 D_a2_b2 D_a2_m22 (Ne.symm D_b2_l21) D_l21_m22 D_b2_m22
      linarith
  have C_l22 : cX A u l22 = 3 := by
    by_contra hc
    have lt : cX A u l22 < 3 := lt_of_le_of_ne (hq3 l22 hul22) hc
    have pa := pairCost a2 l22 l21 hua2 hul22 hul21 ha2l22 ha2l21 (Ne.symm D_l21_l22) qa2 lt
    have : cX A u m11 < 3 ∨ cX A u m12 < 3 ∨ cX A u m21 < 3 ∨ cX A u m22 < 3 := by
      by_contra hc'
      simp only [not_or, not_lt] at hc'
      linarith [hq3 l11 hul11, hq3 l12 hul12, hq3 l21 hul21, hq3 l22 hul22, hq3 m11 hum11, hq3 m12 hum12, hq3 m21 hum21, hq3 m22 hum22]
    rcases this with mb | mb | mb | mb
    · have pb := pairCost b1 m11 m12 hub1 hum11 hum12 hb1m11 hb1m12 D_m11_m12 qb1 mb
      have := four a2 l22 b1 m11 D_a2_l22 D_a2_b1 D_a2_m11 (Ne.symm D_b1_l22) D_l22_m11 D_b1_m11
      linarith
    · have pb := pairCost b1 m12 m11 hub1 hum12 hum11 hb1m12 hb1m11 (Ne.symm D_m11_m12) qb1 mb
      have := four a2 l22 b1 m12 D_a2_l22 D_a2_b1 D_a2_m12 (Ne.symm D_b1_l22) D_l22_m12 D_b1_m12
      linarith
    · have pb := pairCost b2 m21 m22 hub2 hum21 hum22 hb2m21 hb2m22 D_m21_m22 qb2 mb
      have := four a2 l22 b2 m21 D_a2_l22 D_a2_b2 D_a2_m21 (Ne.symm D_b2_l22) D_l22_m21 D_b2_m21
      linarith
    · have pb := pairCost b2 m22 m21 hub2 hum22 hum21 hb2m22 hb2m21 (Ne.symm D_m21_m22) qb2 mb
      have := four a2 l22 b2 m22 D_a2_l22 D_a2_b2 D_a2_m22 (Ne.symm D_b2_l22) D_l22_m22 D_b2_m22
      linarith
  have C_m11 : cX A u m11 = 3 := le_antisymm (hq3 m11 hum11) (by linarith [C_l11, C_l12, C_l21, C_l22, hq3 l11 hul11, hq3 l12 hul12, hq3 l21 hul21, hq3 l22 hul22, hq3 m11 hum11, hq3 m12 hum12, hq3 m21 hum21, hq3 m22 hum22])
  have C_m12 : cX A u m12 = 3 := le_antisymm (hq3 m12 hum12) (by linarith [C_l11, C_l12, C_l21, C_l22, hq3 l11 hul11, hq3 l12 hul12, hq3 l21 hul21, hq3 l22 hul22, hq3 m11 hum11, hq3 m12 hum12, hq3 m21 hum21, hq3 m22 hum22])
  have C_m21 : cX A u m21 = 3 := le_antisymm (hq3 m21 hum21) (by linarith [C_l11, C_l12, C_l21, C_l22, hq3 l11 hul11, hq3 l12 hul12, hq3 l21 hul21, hq3 l22 hul22, hq3 m11 hum11, hq3 m12 hum12, hq3 m21 hum21, hq3 m22 hum22])
  have C_m22 : cX A u m22 = 3 := le_antisymm (hq3 m22 hum22) (by linarith [C_l11, C_l12, C_l21, C_l22, hq3 l11 hul11, hq3 l12 hul12, hq3 l21 hul21, hq3 l22 hul22, hq3 m11 hum11, hq3 m12 hum12, hq3 m21 hum21, hq3 m22 hum22])
  -- step 5c: the cross patterns (`k14_cross`)
  have R_l11 : A l11 m11 + A l11 m12 + A l11 m21 + A l11 m22 = 2 := by rw [C_l11] at F_l11; linarith only [F_l11]
  have R_l12 : A l12 m11 + A l12 m12 + A l12 m21 + A l12 m22 = 2 := by rw [C_l12] at F_l12; linarith only [F_l12]
  have R_l21 : A l21 m11 + A l21 m12 + A l21 m21 + A l21 m22 = 2 := by rw [C_l21] at F_l21; linarith only [F_l21]
  have R_l22 : A l22 m11 + A l22 m12 + A l22 m21 + A l22 m22 = 2 := by rw [C_l22] at F_l22; linarith only [F_l22]
  have R_m11 : A l11 m11 + A l12 m11 + A l21 m11 + A l22 m11 = 2 := by
    rw [C_m11, h.symm m11 l11, h.symm m11 l12, h.symm m11 l21, h.symm m11 l22] at F_m11; linarith only [F_m11]
  have R_m12 : A l11 m12 + A l12 m12 + A l21 m12 + A l22 m12 = 2 := by
    rw [C_m12, h.symm m12 l11, h.symm m12 l12, h.symm m12 l21, h.symm m12 l22] at F_m12; linarith only [F_m12]
  have R_m21 : A l11 m21 + A l12 m21 + A l21 m21 + A l22 m21 = 2 := by
    rw [C_m21, h.symm m21 l11, h.symm m21 l12, h.symm m21 l21, h.symm m21 l22] at F_m21; linarith only [F_m21]
  have R_m22 : A l11 m22 + A l12 m22 + A l21 m22 + A l22 m22 = 2 := by
    rw [C_m22, h.symm m22 l11, h.symm m22 l12, h.symm m22 l21, h.symm m22 l22] at F_m22; linarith only [F_m22]
  have hcub : ∀ v, A u v = 1 → cX A u v = 3 := by
    intro v hv
    have := hall v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e]
    · exact qx
    · exact qy
    · exact qa1
    · exact qa2
    · exact qb1
    · exact qb2
    · exact C_l11
    · exact C_l12
    · exact C_l21
    · exact C_l22
    · exact C_m11
    · exact C_m12
    · exact C_m21
    · exact C_m22
  exact k14_cross h u hk hd hX triF hn4 hcub ux uy hua1 hua2 hub1 hub2 hul11 hul12 hul21 hul22 hum11 hum12 hum21 hum22
    hxy hxa1 hxa2 hyb1 hyb2 ha1l11 ha1l12 ha2l21 ha2l22 hb1m11 hb1m12 hb2m21 hb2m22 hnd hall
    Z_l11_b1 Z_l11_b2 Z_l11_l12 Z_l11_l21 Z_l11_l22 Z_l21_b1 Z_l22_b1 Z_m11_a1 Z_m11_m12 Z_m11_m21 Z_m11_m22 Z_m12_a1 Z_m12_m21 Z_m12_m22 Z_m21_a1 Z_m21_m22 Z_m22_a1
    R_l11 R_l12 R_l21 R_l22 R_m11 R_m12 R_m21 R_m22

theorem book_ramsey_4_14_upper : LeapsInBounds.BookRamsey.UpperBound 4 14 36 := by
  refine upperBound_of_no_avoiding (r := 3) (b := 13) (by norm_num) (by norm_num) ?_
  intro A h
  have h' : Avoiding 3 (14 - 1) A := by simpa using h
  obtain ⟨u, hmax, hk⟩ := retained14 h'
  exact no_k14_14 h' u hmax hk

end LeapsInBounds.Proofs.BookRamseyRow4
