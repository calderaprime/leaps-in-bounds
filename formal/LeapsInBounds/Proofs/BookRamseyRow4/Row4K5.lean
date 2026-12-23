module

public import LeapsInBounds.Proofs.BookRamseyRow4.Screen

@[expose] public section

/-!
# The row `m = 4`: K5

A red `K_5` has degree sum at most `N + 15` (with page cap 3). Notation: a root `u` of maximum degree `k`, `H` the red graph on `N(u)`, `q_x = c_ux`, `a_x = k - d_x`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {b : ℤ} {n : ℤ}

/-- The pointwise slack of the `K_5` count: `1 + (pairs) - (adjacencies)` at `w`. -/
def k5g (A : Fin N → Fin N → ℤ) (a c d e g w : Fin N) : ℤ :=
  1 + (A a w * A c w + A a w * A d w + A a w * A e w + A a w * A g w + A c w * A d w + A c w * A e w +
    A c w * A g w + A d w * A e w + A d w * A g w + A e w * A g w) -
    (A a w + A c w + A d w + A e w + A g w)

/-- A red `K_5` has degree sum at most `N + 15`. -/
theorem k5_sum (h : Avoiding 3 b A) {a c d e g : Fin N} (hac : A a c = 1) (had : A a d = 1) (hae : A a e = 1)
    (hag : A a g = 1) (hcd : A c d = 1) (hce : A c e = 1) (hcg : A c g = 1) (hde : A d e = 1) (hdg : A d g = 1)
    (heg : A e g = 1) :
    deg A a + deg A c + deg A d + deg A e + deg A g ≤ (N : ℤ) + 15 := by
  have ne : ∀ {u v : Fin N}, A u v = 1 → u ≠ v := fun huv e => by rw [e, h.loopless] at huv; norm_num at huv
  have g0 : ∀ w, 0 ≤ k5g A a c d e g w := by
    intro w
    simp only [k5g]
    rcases h.binary a w with e1 | e1 <;> rcases h.binary c w with e2 | e2 <;>
      rcases h.binary d w with e3 | e3 <;> rcases h.binary e w with e4 | e4 <;>
      rcases h.binary g w with e5 | e5 <;>
      rw [e1, e2, e3, e4, e5] <;> norm_num
  have hca : A c a = 1 := by rw [h.symm]; exact hac
  have hda : A d a = 1 := by rw [h.symm]; exact had
  have hea : A e a = 1 := by rw [h.symm]; exact hae
  have hga : A g a = 1 := by rw [h.symm]; exact hag
  have hdc : A d c = 1 := by rw [h.symm]; exact hcd
  have hec : A e c = 1 := by rw [h.symm]; exact hce
  have hgc : A g c = 1 := by rw [h.symm]; exact hcg
  have hed : A e d = 1 := by rw [h.symm]; exact hde
  have hgd : A g d = 1 := by rw [h.symm]; exact hdg
  have hge : A g e = 1 := by rw [h.symm]; exact heg
  have ga : k5g A a c d e g a = 3 := by simp only [k5g, h.loopless, hca, hda, hea, hga]; norm_num
  have gc : k5g A a c d e g c = 3 := by simp only [k5g, h.loopless, hac, hdc, hec, hgc]; norm_num
  have gd : k5g A a c d e g d = 3 := by simp only [k5g, h.loopless, had, hcd, hed, hgd]; norm_num
  have ge : k5g A a c d e g e = 3 := by simp only [k5g, h.loopless, hae, hce, hde, hge]; norm_num
  have gg : k5g A a c d e g g = 3 := by simp only [k5g, h.loopless, hag, hcg, hdg, heg]; norm_num
  have ac := ne hac; have ad := ne had; have ae := ne hae; have ag := ne hag; have cd := ne hcd
  have ce := ne hce; have cg := ne hcg; have de := ne hde; have dg := ne hdg; have eg := ne heg
  have fifteen : (15 : ℤ) ≤ ∑ w, k5g A a c d e g w := by
    have sub : ({a, c, d, e, g} : Finset (Fin N)) ⊆ univ := subset_univ _
    have := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => g0 w)
    rw [sum_insert (by simp [ac, ad, ae, ag]), sum_insert (by simp [cd, ce, cg]), sum_insert (by simp [de, dg]),
      sum_insert (by simp [eg]), sum_singleton, ga, gc, gd, ge, gg] at this
    linarith
  have expand : ∑ w, k5g A a c d e g w = (N : ℤ) + (cX A a c + cX A a d + cX A a e + cX A a g + cX A c d +
      cX A c e + cX A c g + cX A d e + cX A d g + cX A e g) -
      (deg A a + deg A c + deg A d + deg A e + deg A g) := by
    simp only [k5g, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, cX, deg]
  have c1 := h.red_cap a c hac; have c2 := h.red_cap a d had; have c3 := h.red_cap a e hae
  have c4 := h.red_cap a g hag; have c5 := h.red_cap c d hcd; have c6 := h.red_cap c e hce
  have c7 := h.red_cap c g hcg; have c8 := h.red_cap d e hde; have c9 := h.red_cap d g hdg
  have c10 := h.red_cap e g heg
  rw [common_eq_cX h] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  linarith

end LeapsInBounds.Proofs.BookRamseyRow4
