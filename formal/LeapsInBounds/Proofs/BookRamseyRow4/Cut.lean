module

public import LeapsInBounds.Proofs.BookRamseyWeighted

/-!
# The rooted cut identity and the two-page inequality (copies of `BookRamseyGen.CutRows.cut_ident` and
`BookRamseyGen.PageRows.two_page`, without the histogram machinery)

As in `BookRamseyGen.CutRows` and `BookRamseyGen.PageRows`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyRow4
open Finset

def Fcut (l b i j a c : ℤ) : ℤ := 2 * a * ((i - 1) * j - j * c) + (l + b) * a * c - c * (c - 1)

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V] (X : V → V → ℤ)

def dX (x : V) : ℤ := ∑ w, X x w
def cX (x y : V) : ℤ := ∑ w, X x w * X y w

theorem cut_ident (hsym : ∀ x y, X x y = X y x) (h01 : ∀ x y, X x y * X x y = X x y) (hdiag : ∀ x, X x x = 0)
    (l b : ℤ) (D : V → V → ℤ)
    (hD : ∀ x y, D x y = X x y * (l + b - dX X x - dX X y) + (dX X x + dX X y - b) - cX X x y +
      (if x = y then b - dX X x else 0)) (o : V) :
    ∑ x, ∑ y, X o x * X o y * D x y = -(b + 1) * (dX X o * (dX X o - 1)) +
      ∑ v, (if v = o then 0 else Fcut l b (dX X o) (dX X v) (X o v) (cX X o v)) := by
  have e1 : ∑ x, ∑ y, X o x * X o y * X x y = ∑ x, X o x * cX X o x := by
    apply sum_congr rfl; intro x _
    simp only [cX, mul_sum]
    apply sum_congr rfl; intro y _
    ring
  have e2 : ∑ x, ∑ y, X o x * X o y * X x y * dX X x = ∑ x, X o x * dX X x * cX X o x := by
    apply sum_congr rfl; intro x _
    simp only [cX, mul_sum]
    apply sum_congr rfl; intro y _
    ring
  have e3 : ∑ x, ∑ y, X o x * X o y * X x y * dX X y = ∑ x, X o x * dX X x * cX X o x := by
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    simp only [cX, mul_sum]
    apply sum_congr rfl; intro x _
    rw [hsym x y]
    ring
  have e4 : ∑ x, ∑ y, X o x * X o y * (dX X x + dX X y - b) =
      2 * dX X o * ∑ x, X o x * dX X x - b * dX X o * dX X o := by
    have sp : ∀ x y, X o x * X o y * (dX X x + dX X y - b) =
        (X o x * dX X x) * X o y + X o x * (X o y * dX X y) - b * X o x * X o y := by intros; ring
    simp only [sp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    have d0 : ∑ y, X o y = dX X o := rfl
    rw [d0]
    ring
  have e6 : ∑ x, ∑ y, X o x * X o y * cX X x y = ∑ w, cX X o w * cX X o w := by
    have sp : ∀ x y, X o x * X o y * cX X x y = ∑ w, (X o x * X x w) * (X o y * X y w) := by
      intro x y; simp only [cX, mul_sum]; apply sum_congr rfl; intro w _; ring
    simp only [sp]
    have inner : ∀ x, ∑ y, ∑ w, (X o x * X x w) * (X o y * X y w) = ∑ w, (X o x * X x w) * cX X o w := by
      intro x
      rw [sum_comm]
      apply sum_congr rfl; intro w _
      rw [← mul_sum]
      congr 1
      simp only [cX]
      apply sum_congr rfl; intro y _
      rw [hsym y w]
    simp only [inner]
    rw [sum_comm]
    apply sum_congr rfl; intro w _
    rw [← sum_mul]
    congr 1
    simp only [cX]
    apply sum_congr rfl; intro x _
    rw [hsym x w]
  have e7 : ∑ x, ∑ y, X o x * X o y * (if x = y then b - dX X x else 0) =
      b * dX X o - ∑ x, X o x * dX X x := by
    have sp : ∀ x, ∑ y, X o x * X o y * (if x = y then b - dX X x else 0) = b * X o x - X o x * dX X x := by
      intro x
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [h01 o x]; ring
    rw [sum_congr rfl (fun x _ => sp x), sum_sub_distrib, ← mul_sum]
    rfl
  have lhs : ∑ x, ∑ y, X o x * X o y * D x y =
      (l + b) * ∑ x, X o x * cX X o x - 2 * ∑ x, X o x * dX X x * cX X o x +
        (2 * dX X o * ∑ x, X o x * dX X x - b * dX X o * dX X o) -
        ∑ w, cX X o w * cX X o w + (b * dX X o - ∑ x, X o x * dX X x) := by
    have sp : ∀ x y, X o x * X o y * D x y = (l + b) * (X o x * X o y * X x y) -
        X o x * X o y * X x y * dX X x - X o x * X o y * X x y * dX X y +
        X o x * X o y * (dX X x + dX X y - b) - X o x * X o y * cX X x y +
        X o x * X o y * (if x = y then b - dX X x else 0) := by
      intro x y; rw [hD]; ring
    rw [sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => sp x y))]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [e1, e2, e3, e4, e6, e7]
    ring
  have hco : cX X o o = dX X o := by
    simp only [cX, dX]; exact sum_congr rfl (fun w _ => h01 o w)
  have hsc : ∑ v, cX X o v = ∑ x, X o x * dX X x := by
    simp only [cX, dX]
    rw [sum_comm]
    apply sum_congr rfl; intro w _
    rw [← mul_sum]
    congr 1
    apply sum_congr rfl; intro v _
    rw [hsym v w]
  have rhs : ∑ v, (if v = o then 0 else Fcut l b (dX X o) (dX X v) (X o v) (cX X o v)) =
      ∑ v, Fcut l b (dX X o) (dX X v) (X o v) (cX X o v) + dX X o * (dX X o - 1) := by
    have sp : ∀ v, (if v = o then 0 else Fcut l b (dX X o) (dX X v) (X o v) (cX X o v)) =
        Fcut l b (dX X o) (dX X v) (X o v) (cX X o v) -
          (if v = o then Fcut l b (dX X o) (dX X o) 0 (dX X o) else 0) := by
      intro v
      by_cases e : v = o
      · subst e; simp [hdiag, hco]
      · simp [e]
    rw [sum_congr rfl (fun v _ => sp v), sum_sub_distrib, sum_ite_eq']
    simp only [mem_univ, ite_true, Fcut]
    ring
  have fsum : ∑ v, Fcut l b (dX X o) (dX X v) (X o v) (cX X o v) =
      2 * (dX X o - 1) * ∑ x, X o x * dX X x - 2 * ∑ x, X o x * dX X x * cX X o x +
        (l + b) * ∑ x, X o x * cX X o x - ∑ w, cX X o w * cX X o w + ∑ x, X o x * dX X x := by
    have sp : ∀ v, Fcut l b (dX X o) (dX X v) (X o v) (cX X o v) = 2 * (dX X o - 1) * (X o v * dX X v) -
        2 * (X o v * dX X v * cX X o v) + (l + b) * (X o v * cX X o v) - cX X o v * cX X o v + cX X o v := by
      intro v; simp only [Fcut]; ring
    rw [sum_congr rfl (fun v _ => sp v)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hsc]
  rw [lhs, rhs, fsum]
  ring

omit [DecidableEq V] in
theorem cX_comm (a b : V) : cX X a b = cX X b a := by
  simp only [cX]; apply sum_congr rfl; intro w _; ring

theorem two_page (hsym : ∀ x y, X x y = X y x) (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) (hdiag : ∀ x, X x x = 0)
    {u v x y : V} (huv : X u v = 1) (hux : X u x = 1) (hvx : X v x = 1) (huy : X u y = 1) (hvy : X v y = 1) :
    2 + dX X x + dX X y - cX X x u - cX X x v - cX X y u - cX X y v + 2 * X x y -
      ((Fintype.card V : ℤ) - dX X u - dX X v + cX X u v) ≤ cX X x y := by
  have ne : u ≠ v := by rintro rfl; rw [hdiag] at huv; omega
  have hvu : X v u = 1 := by rw [hsym]; exact huv
  have pt : ∀ w, X x w * (1 - X u w) * (1 - X v w) + X y w * (1 - X u w) * (1 - X v w) -
      (1 - X u w) * (1 - X v w) + ((if w = u then 1 else 0) + (if w = v then 1 else 0)) ≤ X x w * X y w := by
    intro w
    by_cases e1 : w = u
    · subst e1
      have h1 : X x w = 1 := by rw [hsym]; exact hux
      have h2 : X y w = 1 := by rw [hsym]; exact huy
      simp only [hvu, hdiag, h1, h2, ne, ↓reduceIte]; norm_num
    by_cases e2 : w = v
    · subst e2
      have h1 : X x w = 1 := by rw [hsym]; exact hvx
      have h2 : X y w = 1 := by rw [hsym]; exact hvy
      simp only [huv, hdiag, h1, h2, e1, ↓reduceIte]; norm_num
    simp only [e1, e2, ↓reduceIte, add_zero]
    rcases h01 x w with a | a <;> rcases h01 y w with b | b <;> rcases h01 u w with c | c <;>
      rcases h01 v w with d | d <;> rw [a, b, c, d] <;> norm_num
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at s
  have hZ : ∑ w, (1 - X u w) * (1 - X v w) = (Fintype.card V : ℤ) - dX X u - dX X v + cX X u v := by
    have e : ∀ w, (1 - X u w) * (1 - X v w) = 1 - X u w - X v w + X u w * X v w := fun w => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, dX, cX]
  have tri : ∀ a b, X a y = 1 → X b y = 1 →
      X x y ≤ ∑ w, X x w * X a w * X b w := by
    intro a b ha hb
    have nn : ∀ w, 0 ≤ X x w * X a w * X b w := by
      intro w; rcases h01 x w with h | h <;> rcases h01 a w with k | k <;> rcases h01 b w with l | l <;>
        rw [h, k, l] <;> norm_num
    have := single_le_sum (fun w _ => nn w) (mem_univ y)
    rw [ha, hb, mul_one, mul_one] at this
    exact this
  have hX : ∀ z, ∑ w, X z w * (1 - X u w) * (1 - X v w) =
      dX X z - cX X z u - cX X z v + ∑ w, X z w * X u w * X v w := by
    intro z
    have e : ∀ w, X z w * (1 - X u w) * (1 - X v w) =
        X z w - X z w * X u w - X z w * X v w + X z w * X u w * X v w := fun w => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, dX, cX]
  have tx := tri u v huy hvy
  have ty : X x y ≤ ∑ w, X y w * X u w * X v w := by
    have nn : ∀ w, 0 ≤ X y w * X u w * X v w := by
      intro w; rcases h01 y w with h | h <;> rcases h01 u w with k | k <;> rcases h01 v w with l | l <;>
        rw [h, k, l] <;> norm_num
    have hs := single_le_sum (fun w _ => nn w) (mem_univ x)
    rw [hux, hvx, mul_one, mul_one, hsym y x] at hs
    exact hs
  rw [hX x, hX y, hZ] at s
  have hc : cX X x y = ∑ w, X x w * X y w := rfl
  rw [hc]
  linarith


end Generic

end LeapsInBounds.Proofs.BookRamseyRow4
