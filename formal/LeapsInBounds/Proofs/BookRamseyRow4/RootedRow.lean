module

public import LeapsInBounds.Proofs.BookRamseyWeighted
public import LeapsInBounds.Proofs.BookRamseyRow4.Cut
public import LeapsInBounds.Proofs.BookRamseyRow4.Score

@[expose] public section

/-!
# The row `m = 4`: the rooted row at a root

For a colouring with no red `B_4` and no blue `B_n` and any root `o` of degree `k` and any integer `t`,

  `0 ≤ ∑_x A o x * W n N k t (c_ox) (d_x)`  (`rooted_row`),

where `c_ox` is the codegree of `o` and `x`, so for `x ∈ N(o)` it is the degree of `x` in the red graph on `N(o)`.

This is the rooted cut identity `cut_ident` at `o`: the deficit inside `N(o)` is a sum over the
other vertices. A vertex `w` outside `N[o]` contributes `-c (c - 1)` with `c = c_ow`, and `c (c - 1) ≥ 2 t c - t (t + 1)`
for integers. Summing `c_ow` over `w` gives the degrees of the vertices of `N(o)`. Multiplying by `k` gives the form
of `W`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {r b : ℤ}

theorem A_nonneg (h : Avoiding r b A) (x y : Fin N) : 0 ≤ A x y := by
  rcases h.binary x y with e | e <;> simp [e]

theorem A_sq (h : Avoiding r b A) (x y : Fin N) : A x y * A x y = A x y := by
  rcases h.binary x y with e | e <;> rw [e] <;> norm_num

theorem common_eq_cX (h : Avoiding r b A) (x y : Fin N) : common A x y = cX A x y := by
  unfold common cX
  apply sum_congr rfl
  intro w _
  rw [h.symm w y]

theorem deg_eq_dX (x : Fin N) : deg A x = dX A x := rfl

/-- `c (c - 1) ≥ 2 t c - t (t + 1)` for integers. -/
theorem quad_ge (c t : ℤ) : 2 * t * c - t * (t + 1) ≤ c * (c - 1) := by
  rcases le_or_gt (c - t) 0 with hc | hc
  · nlinarith
  · nlinarith

/-- The term of a neighbour `x` of the root in the cut identity (`Fcut` with `a = 1`). -/
def P (n N k d q : ℤ) : ℤ := Fcut 3 (N - 1 - n) k d 1 q

/-- `W` in terms of `P`. -/
theorem W_eq (n N k t q d : ℤ) :
    W n N k t q d = k * (P n N k d q - 2 * t * (d - 1 - q) - ((N - 1 - n) + 1) * (k - 1)) +
      (N - 1 - k) * t * (t + 1) := by
  unfold W P Fcut
  ring

/-- The cut identity at `o` with the outside terms bounded (`τ = t`). -/
theorem cut_bound (n : ℤ) (h : Avoiding 3 (n - 1) A) (o : Fin N) (t : ℤ) :
    0 ≤ -(((N : ℤ) - 1 - n) + 1) * (deg A o * (deg A o - 1)) +
      ∑ v, (if v = o then 0 else
        A o v * P n N (deg A o) (deg A v) (cX A o v) +
          (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v)) := by
  have hD : ∀ x y, deficit 3 (n - 1) A x y =
      A x y * (3 + ((N : ℤ) - 1 - n) - dX A x - dX A y) + (dX A x + dX A y - ((N : ℤ) - 1 - n)) - cX A x y +
        (if x = y then ((N : ℤ) - 1 - n) - dX A x else 0) := by
    intro x y
    unfold deficit
    rw [common_eq_cX h]
    simp only [deg_eq_dX]
    split_ifs <;> ring
  have id := cut_ident A h.symm (A_sq h) h.loopless 3 ((N : ℤ) - 1 - n) (deficit 3 (n - 1) A) hD o
  have lnn : 0 ≤ ∑ x, ∑ y, A o x * A o y * deficit 3 (n - 1) A x y :=
    sum_nonneg (fun x _ => sum_nonneg (fun y _ =>
      mul_nonneg (mul_nonneg (A_nonneg h o x) (A_nonneg h o y)) (deficit_nonnegative h x y)))
  simp only [← deg_eq_dX] at id
  have term : ∀ v, (if v = o then 0 else Fcut 3 ((N : ℤ) - 1 - n) (deg A o) (deg A v) (A o v) (cX A o v)) ≤
      (if v = o then 0 else
        A o v * P n N (deg A o) (deg A v) (cX A o v) + (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v)) := by
    intro v
    split_ifs with hv
    · exact le_refl _
    · rcases h.binary o v with e | e
      · rw [e]
        simp only [Fcut]
        nlinarith [quad_ge (cX A o v) t]
      · rw [e]
        simp only [P]
        exact le_of_eq (by ring)
  have := sum_le_sum (fun v (_ : v ∈ univ) => term v)
  linarith

/-- The rooted row. -/
theorem rooted_row (n : ℤ) (h : Avoiding 3 (n - 1) A) (o : Fin N) (t : ℤ) :
    0 ≤ ∑ x, A o x * W n N (deg A o) t (common A o x) (deg A x) := by
  have cb := cut_bound n h o t
  set k := deg A o with hk
  have hdeg : ∑ x, A o x = k := rfl
  have hco : cX A o o = k := by
    simp only [cX, hk, deg]
    exact sum_congr rfl (fun w _ => A_sq h o w)
  have hsc : ∑ v, cX A o v = ∑ x, A o x * deg A x := by
    simp only [cX, deg]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [← mul_sum]
    congr 1
    apply sum_congr rfl
    intro v _
    rw [h.symm v w]
  have hite : ∀ g : Fin N → ℤ, ∑ v, (if v = o then 0 else g v) = ∑ v, g v - g o := by
    intro g
    have : ∀ v, (if v = o then 0 else g v) = g v - (if v = o then g o else 0) := by
      intro v; by_cases e : v = o
      · subst e; simp
      · simp [e]
    rw [sum_congr rfl (fun v _ => this v), sum_sub_distrib]
    simp
  rw [hite (fun v => A o v * P n N k (deg A v) (cX A o v) + (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v))] at cb
  have hoo : A o o = 0 := h.loopless o
  simp only [hoo, hco, zero_mul, sub_zero, one_mul, zero_add] at cb
  -- expand the sums of the cut bound
  have e1 : ∑ v, (A o v * P n N k (deg A v) (cX A o v) + (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v)) =
      ∑ v, A o v * P n N k (deg A v) (cX A o v) + t * (t + 1) * ((N : ℤ) - k) -
        2 * t * (∑ x, A o x * deg A x - ∑ v, A o v * cX A o v) := by
    have sp : ∀ v, A o v * P n N k (deg A v) (cX A o v) + (1 - A o v) * (t * (t + 1) - 2 * t * cX A o v) =
        A o v * P n N k (deg A v) (cX A o v) + t * (t + 1) - t * (t + 1) * A o v -
          2 * t * cX A o v + 2 * t * (A o v * cX A o v) := by
      intro v; ring
    rw [sum_congr rfl (fun v _ => sp v)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsc, hdeg, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e1] at cb
  -- the rooted row in the same terms
  have e2 : ∑ x, A o x * W n N k t (common A o x) (deg A x) =
      k * (∑ x, A o x * P n N k (deg A x) (cX A o x) -
        2 * t * (∑ x, A o x * deg A x - k - ∑ x, A o x * cX A o x) - (((N : ℤ) - 1 - n) + 1) * (k - 1) * k) +
        ((N : ℤ) - 1 - k) * t * (t + 1) * k := by
    have sp : ∀ x, A o x * W n N k t (common A o x) (deg A x) =
        k * (A o x * P n N k (deg A x) (cX A o x) - 2 * t * (A o x * deg A x - A o x - A o x * cX A o x) -
          (((N : ℤ) - 1 - n) + 1) * (k - 1) * A o x) + ((N : ℤ) - 1 - k) * t * (t + 1) * A o x := by
      intro x; rw [W_eq, common_eq_cX h]; ring
    rw [sum_congr rfl (fun x _ => sp x)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hdeg]
  rw [e2]
  have k0 : 0 ≤ k := deg_nonneg h o
  have inner : 0 ≤ ∑ x, A o x * P n N k (deg A x) (cX A o x) -
      2 * t * (∑ x, A o x * deg A x - k - ∑ x, A o x * cX A o x) - (((N : ℤ) - 1 - n) + 1) * (k - 1) * k +
      ((N : ℤ) - 1 - k) * t * (t + 1) := by
    nlinarith [cb]
  nlinarith [mul_nonneg k0 inner]

end LeapsInBounds.Proofs.BookRamseyRow4
