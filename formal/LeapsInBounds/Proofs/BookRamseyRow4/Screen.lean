module

public import LeapsInBounds.Proofs.BookRamseyRow4.Local

@[expose] public section

/-!
# The row `m = 4`: the maximum-degree screen

`screen_false`: in a colouring of `K_N` with no red `B_4` and no blue `B_n` (`Avoiding 3 (n - 1) A`), let `o` have
maximum red degree `k`. If `screenOK n N k t` holds for some `t`, there is no such colouring.

Write `H` for the red graph on `N(o)`, `q_x = c_ox` (the degree of `x` in `H`), `τ_xy` for the number of common
neighbours of `x, y` in `H`, and `W_x = W t q_x d_x`. With the integer multipliers `ν q = 6 / q` and
`μ q τ = 6 / (q τ)`, every `x ∈ H` satisfies (`id_x`)

  `6 W_x = [q_x = 0] 6 W_x + ∑_{y ∼_H x, τ_xy = 0} ν(q_x) W_x + ∑_{xyz triangle of H} μ(q_x, τ_xy) W_x`.

Summed over `x`, and symmetrised (edges over both orientations, triangles over all six orders),

  `36 ∑ W = 6 ∑_x [isolate] 6 W_x + 3 ∑_{(x,y)} [edge, τ = 0] (ν_x W_x + ν_y W_y) + ∑_{(x,y,z)} [triangle] S_xyz`.

Each piece is at most its score, which is negative (`screenOK`); the pieces are bounded with the two-page bound, `tri_sum`
and the red-`K_4` bound (`Local`). Some piece exists, since `H` is not empty. So `36 ∑ W < 0`, against the rooted row
(`rooted_row`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ}

/-- An ordered edge of the local graph at `o`. -/
def ed (A : Fin N → Fin N → ℤ) (o x y : Fin N) : ℤ := A o x * A o y * A x y
/-- The number of common neighbours of `x, y` in the local graph at `o`. -/
def tau (A : Fin N → Fin N → ℤ) (o x y : Fin N) : ℤ := ∑ z, A o z * A x z * A y z
/-- An ordered triangle of the local graph at `o`. -/
def trg (A : Fin N → Fin N → ℤ) (o x y z : Fin N) : ℤ := A o x * A o y * A o z * A x y * A x z * A y z
/-- The edge multiplier `6 / q`. -/
def nu (q : ℤ) : ℤ := 6 / q
/-- The triangle multiplier `6 / (q τ)`. -/
def mu (q s : ℤ) : ℤ := 6 / (q * s)

theorem nu_split (q s : ℤ) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) (hs0 : 0 ≤ s) (hs : s ≤ q - 1) :
    (if s = 0 then nu q else 0) + s * mu q s = nu q := by
  interval_cases q <;> interval_cases s <;> decide

theorem q_nu (q : ℤ) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) : q * nu q = 6 := by
  interval_cases q <;> decide

theorem type_mem (q s1 s2 : ℤ) (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (h1 : 1 ≤ s1) (h1' : s1 ≤ q - 1) (h2 : 1 ≤ s2)
    (h2' : s2 ≤ q - 1) : (q, mu q s1 + mu q s2) ∈ triTypes := by
  interval_cases q <;> interval_cases s1 <;> interval_cases s2 <;> decide

theorem mu_nonneg (q s : ℤ) (hq : 0 ≤ q) (hs : 0 ≤ s) : 0 ≤ mu q s := by
  unfold mu; exact Int.ediv_nonneg (by norm_num) (mul_nonneg hq hs)

theorem nu_nonneg (q : ℤ) (hq : 0 ≤ q) : 0 ≤ nu q := by
  unfold nu; exact Int.ediv_nonneg (by norm_num) hq

theorem W_aff (n N k t q d : ℤ) : W n N k t q d = W n N k t q 0 + slopeW k t q * d := by
  unfold W slopeW; ring

/-- Three nested sums: swapping the first two variables. -/
theorem sum3_12 (F : Fin N → Fin N → Fin N → ℤ) : ∑ x, ∑ y, ∑ z, F x y z = ∑ x, ∑ y, ∑ z, F y x z := sum_comm

/-- Three nested sums: swapping the last two variables. -/
theorem sum3_23 (F : Fin N → Fin N → Fin N → ℤ) : ∑ x, ∑ y, ∑ z, F x y z = ∑ x, ∑ y, ∑ z, F x z y :=
  sum_congr rfl (fun _ _ => sum_comm)

section Local

set_option linter.unusedSectionVars false

variable {n : ℤ} (h : Avoiding 3 (n - 1) A) (o : Fin N)
include h

theorem q_eq (x : Fin N) : common A o x = ∑ z, A o z * A x z := by
  unfold common; exact sum_congr rfl (fun z _ => by rw [h.symm z x])

theorem q_nonneg (x : Fin N) : 0 ≤ common A o x := by
  rw [q_eq h o x]; exact sum_nonneg (fun z _ => mul_nonneg (A_nonneg h o z) (A_nonneg h x z))

theorem sum_ed (x : Fin N) : ∑ y, ed A o x y = A o x * common A o x := by
  rw [q_eq h o x, mul_sum]; unfold ed; exact sum_congr rfl (fun y _ => by ring)

theorem sum_trg (x y : Fin N) : ∑ z, trg A o x y z = ed A o x y * tau A o x y := by
  unfold trg ed tau; rw [mul_sum]; exact sum_congr rfl (fun z _ => by ring)

theorem ed01 (x y : Fin N) : ed A o x y = 0 ∨ ed A o x y = 1 := by
  unfold ed
  rcases h.binary o x with e1 | e1 <;> rcases h.binary o y with e2 | e2 <;> rcases h.binary x y with e3 | e3 <;>
    simp [e1, e2, e3]

theorem ed_one {x y : Fin N} (he : ed A o x y = 1) : A o x = 1 ∧ A o y = 1 ∧ A x y = 1 := by
  unfold ed at he
  rcases h.binary o x with e1 | e1 <;> rcases h.binary o y with e2 | e2 <;> rcases h.binary x y with e3 | e3 <;>
    simp_all

theorem trg_one {x y z : Fin N} (ht : trg A o x y z = 1) :
    A o x = 1 ∧ A o y = 1 ∧ A o z = 1 ∧ A x y = 1 ∧ A x z = 1 ∧ A y z = 1 := by
  unfold trg at ht
  rcases h.binary o x with e1 | e1 <;> rcases h.binary o y with e2 | e2 <;> rcases h.binary o z with e3 | e3 <;>
    rcases h.binary x y with e4 | e4 <;> rcases h.binary x z with e5 | e5 <;> rcases h.binary y z with e6 | e6 <;>
    simp_all

theorem trg01 (x y z : Fin N) : trg A o x y z = 0 ∨ trg A o x y z = 1 := by
  unfold trg
  rcases h.binary o x with e1 | e1 <;> rcases h.binary o y with e2 | e2 <;> rcases h.binary o z with e3 | e3 <;>
    rcases h.binary x y with e4 | e4 <;> rcases h.binary x z with e5 | e5 <;> rcases h.binary y z with e6 | e6 <;>
    simp [e1, e2, e3, e4, e5, e6]

theorem tau_nonneg (x y : Fin N) : 0 ≤ tau A o x y :=
  sum_nonneg (fun z _ => mul_nonneg (mul_nonneg (A_nonneg h o z) (A_nonneg h x z)) (A_nonneg h y z))

theorem tau_le {x y : Fin N} (he : ed A o x y = 1) : tau A o x y ≤ common A o x - 1 := by
  obtain ⟨_, hoy, hxy⟩ := ed_one h o he
  have pt : ∀ z, A o z * A x z * A y z + (if z = y then A o y * A x y else 0) ≤ A o z * A x z := by
    intro z
    by_cases e : z = y
    · subst e; rw [h.loopless]; simp
    · rw [ite_eq_right e]
      have := A_nonneg h o z; have := A_nonneg h x z
      rcases h.binary y z with e3 | e3 <;> rw [e3] <;> nlinarith
  have := sum_le_sum (fun z (_ : z ∈ univ) => pt z)
  rw [sum_add_distrib, sum_ite_eq'] at this
  simp only [mem_univ, ite_true, hoy, hxy] at this
  unfold tau
  rw [q_eq h o x]
  linarith

theorem ed_symm (x y : Fin N) : ed A o x y = ed A o y x := by unfold ed; rw [h.symm x y]; ring

theorem tau_symm (x y : Fin N) : tau A o x y = tau A o y x := by
  unfold tau; exact sum_congr rfl (fun z _ => by ring)

theorem trg_12 (x y z : Fin N) : trg A o x y z = trg A o y x z := by unfold trg; rw [h.symm x y]; ring

theorem trg_23 (x y z : Fin N) : trg A o x y z = trg A o x z y := by unfold trg; rw [h.symm y z]; ring

/-- The identity at one vertex `x`, for any values `Wv`. -/
theorem id_x (Wv : Fin N → ℤ) (x : Fin N) :
    6 * (A o x * Wv x) = A o x * (if common A o x = 0 then 6 * Wv x else 0) +
      ∑ y, ed A o x y * (if tau A o x y = 0 then nu (common A o x) * Wv x else 0) +
      ∑ y, ∑ z, trg A o x y z * (mu (common A o x) (tau A o x y) * Wv x) := by
  have e3 : ∑ y, ∑ z, trg A o x y z * (mu (common A o x) (tau A o x y) * Wv x) =
      ∑ y, ed A o x y * tau A o x y * (mu (common A o x) (tau A o x y) * Wv x) := by
    apply sum_congr rfl; intro y _; rw [← sum_mul, sum_trg h o x y]
  rw [e3, add_assoc, ← sum_add_distrib]
  have pt : ∀ y, ed A o x y * (if tau A o x y = 0 then nu (common A o x) * Wv x else 0) +
      ed A o x y * tau A o x y * (mu (common A o x) (tau A o x y) * Wv x) =
      ed A o x y * (nu (common A o x) * Wv x) := by
    intro y
    rcases ed01 h o x y with e | e
    · rw [e]; ring
    · have hox := (ed_one h o e).1
      have q1 : 1 ≤ common A o x := by
        have hs := sum_ed h o x
        rw [hox, one_mul] at hs
        have : ed A o x y ≤ ∑ w, ed A o x w :=
          single_le_sum (fun w _ => by rcases ed01 h o x w with e' | e' <;> simp [e']) (mem_univ y)
        linarith
      have q3 : common A o x ≤ 3 := h.red_cap o x hox
      have t0 := tau_nonneg h o x y
      have t1 := tau_le h o e
      have key := nu_split (common A o x) (tau A o x y) q1 q3 t0 t1
      rw [e]
      by_cases ht : tau A o x y = 0
      · rw [ite_eq_left ht]; rw [ite_eq_left ht] at key; rw [ht]; ring
      · rw [ite_eq_right ht]; rw [ite_eq_right ht] at key; rw [← key]; ring
  rw [sum_congr rfl (fun y _ => pt y), ← sum_mul, sum_ed h o x]
  rcases h.binary o x with hx | hx
  · rw [hx]; ring
  · rw [hx]
    by_cases hq : common A o x = 0
    · rw [ite_eq_left hq, hq]; ring
    · rw [ite_eq_right hq]
      have q1 : 1 ≤ common A o x := by have := q_nonneg h o x; omega
      have q3 : common A o x ≤ 3 := h.red_cap o x hx
      have := q_nu (common A o x) q1 q3
      linear_combination (-(Wv x)) * this

end Local

section Pieces

set_option linter.unusedSectionVars false

variable {n : ℤ} (h : Avoiding 3 (n - 1) A) {o : Fin N} (hmax : ∀ v, deg A v ≤ deg A o) {t : ℤ}
  (ht0 : 0 ≤ t) (ht : t ≤ deg A o - 4)
include h hmax ht0 ht

theorem q_pos {x y : Fin N} (he : ed A o x y = 1) : 1 ≤ common A o x := by
  have hs := sum_ed h o x
  rw [(ed_one h o he).1, one_mul] at hs
  have : ed A o x y ≤ ∑ w, ed A o x w :=
    single_le_sum (fun w _ => by rcases ed01 h o x w with e' | e' <;> simp [e']) (mem_univ y)
  linarith

theorem slope_nonneg (q : ℤ) (hq : q ≤ 3) : 0 ≤ slopeW (deg A o) t q := by
  unfold slopeW
  have : 0 ≤ deg A o := deg_nonneg h o
  apply mul_nonneg (by linarith) (by linarith)

/-- The degree bound at an endpoint of a local edge in no local triangle. -/
theorem end_le {x y : Fin N} (he : ed A o x y = 1) (hτ : tau A o x y = 0) :
    deg A x ≤ endBound n (deg A o) (common A o x) (common A o y) := by
  obtain ⟨hox, hoy, hxy⟩ := ed_one h o he
  unfold endBound
  split_ifs with ha
  · exact hmax x
  · refine le_min (hmax x) ?_
    have a1 := q_pos h hmax ht0 ht he
    have a2 : 2 ≤ common A o x := by omega
    -- a second local neighbour `z` of `x`
    obtain ⟨z, hzy, hz⟩ : ∃ z, z ≠ y ∧ ed A o x z = 1 := by
      by_contra hno
      push Not at hno
      have hs := sum_ed h o x
      rw [hox, one_mul] at hs
      have : ∑ w, ed A o x w = ed A o x y := by
        apply sum_eq_single y
        · intro w _ hw
          rcases ed01 h o x w with e' | e'
          · exact e'
          · exact absurd e' (hno w hw)
        · intro hy; exact absurd (mem_univ y) hy
      rw [this, he] at hs
      omega
    obtain ⟨_, hoz, hxz⟩ := ed_one h o hz
    have hyz : A y z = 0 := by
      have hnn : ∀ w ∈ univ, 0 ≤ A o w * A x w * A y w := fun w _ =>
        mul_nonneg (mul_nonneg (A_nonneg h o w) (A_nonneg h x w)) (A_nonneg h y w)
      have := (sum_eq_zero_iff_of_nonneg hnn).mp hτ z (mem_univ z)
      rw [hoz, hxz] at this
      simpa using this
    have tp := two_page_bound n h hox hoy hoz hxy hxz hyz (Ne.symm hzy)
    have qz := h.red_cap o z hoz
    linarith

/-- The piece of a local edge in no local triangle. -/
theorem edge_piece {x y : Fin N} (he : ed A o x y = 1) (hτ : tau A o x y = 0)
    (hle : common A o x ≤ common A o y) :
    nu (common A o x) * W n N (deg A o) t (common A o x) (deg A x) +
      nu (common A o y) * W n N (deg A o) t (common A o y) (deg A y) ≤
      edgeScore n N (deg A o) t (common A o x) (common A o y) := by
  obtain ⟨hox, hoy, hxy⟩ := ed_one h o he
  have he' : ed A o y x = 1 := by rw [ed_symm h o]; exact he
  have hτ' : tau A o y x = 0 := by rw [tau_symm h o]; exact hτ
  have a1 := q_pos h hmax ht0 ht he
  have c1 := q_pos h hmax ht0 ht he'
  have a3 := h.red_cap o x hox
  have c3 := h.red_cap o y hoy
  have dX := end_le h hmax ht0 ht he hτ
  have dY := end_le h hmax ht0 ht he' hτ'
  have c11 := tri_sum h o x y
  have cxy := h.red_cap x y hxy
  have k0 : 0 ≤ deg A o := deg_nonneg h o
  have hC : deg A x + deg A y ≤ (N : ℤ) - deg A o + 3 + common A o x + common A o y := by linarith
  have s2 : 0 ≤ nu (common A o y) * slopeW (deg A o) t (common A o y) :=
    mul_nonneg (nu_nonneg _ (by omega)) (slope_nonneg h hmax ht0 ht _ c3)
  have s12 : nu (common A o y) * slopeW (deg A o) t (common A o y) ≤
      nu (common A o x) * slopeW (deg A o) t (common A o x) := by
    unfold nu slopeW
    have : t + 4 ≤ deg A o := by linarith
    interval_cases (common A o x) <;> interval_cases (common A o y) <;> norm_num <;> nlinarith
  have lp := lp2 s12 s2 dX dY hC
  unfold edgeScore
  simp only
  have w1 := W_aff n N (deg A o) t (common A o x) (deg A x)
  have w2 := W_aff n N (deg A o) t (common A o y) (deg A y)
  have w3 := W_aff n N (deg A o) t (common A o x) (endBound n (deg A o) (common A o x) (common A o y))
  have w4 := W_aff n N (deg A o) t (common A o y)
    (min (endBound n (deg A o) (common A o y) (common A o x))
      ((N : ℤ) - deg A o + 3 + common A o x + common A o y - endBound n (deg A o) (common A o x) (common A o y)))
  rw [w1, w2, w3, w4]
  unfold nu at lp ⊢
  linarith [lp]

/-- The piece of an ordered local triangle. -/
theorem tri_piece {x y z : Fin N} (htr : trg A o x y z = 1) :
    (mu (common A o x) (tau A o x y) + mu (common A o x) (tau A o x z)) *
        W n N (deg A o) t (common A o x) (deg A x) +
      (mu (common A o y) (tau A o y x) + mu (common A o y) (tau A o y z)) *
        W n N (deg A o) t (common A o y) (deg A y) +
      (mu (common A o z) (tau A o z x) + mu (common A o z) (tau A o z y)) *
        W n N (deg A o) t (common A o z) (deg A z) ≤
    triScore n N (deg A o) t
      (common A o x, mu (common A o x) (tau A o x y) + mu (common A o x) (tau A o x z))
      (common A o y, mu (common A o y) (tau A o y x) + mu (common A o y) (tau A o y z))
      (common A o z, mu (common A o z) (tau A o z x) + mu (common A o z) (tau A o z y)) := by
  obtain ⟨hox, hoy, hoz, hxy, hxz, hyz⟩ := trg_one h o htr
  have k4 := k4_sum h hox hoy hoz hxy hxz hyz
  have k0 : 0 ≤ deg A o := deg_nonneg h o
  have wn : ∀ (a b c : Fin N), 0 ≤ mu (common A o a) (tau A o a b) + mu (common A o a) (tau A o a c) :=
    fun a b c => add_nonneg (mu_nonneg _ _ (q_nonneg h o a) (tau_nonneg h o a b))
      (mu_nonneg _ _ (q_nonneg h o a) (tau_nonneg h o a c))
  have sx := slope_nonneg h hmax ht0 ht _ (h.red_cap o x hox)
  have sy := slope_nonneg h hmax ht0 ht _ (h.red_cap o y hoy)
  have sz := slope_nonneg h hmax ht0 ht _ (h.red_cap o z hoz)
  have lp := lp3max (mul_nonneg (wn x y z) sx) (mul_nonneg (wn y x z) sy) (mul_nonneg (wn z x y) sz)
    (deg_nonneg h x) (deg_nonneg h y) (deg_nonneg h z) (hmax x) (hmax y) (hmax z)
    (show deg A x + deg A y + deg A z ≤ (N : ℤ) + 14 - deg A o by linarith)
  unfold triScore
  simp only
  rw [W_aff n N (deg A o) t (common A o x) (deg A x), W_aff n N (deg A o) t (common A o y) (deg A y),
    W_aff n N (deg A o) t (common A o z) (deg A z)]
  nlinarith [lp]

end Pieces

/-- The rooted-row coefficient of a vertex `x` at the root `o`. -/
def Wr (n : ℤ) (N : ℕ) (t : ℤ) (A : Fin N → Fin N → ℤ) (o x : Fin N) : ℤ :=
  W n N (deg A o) t (common A o x) (deg A x)

theorem edge_mem (a c : ℤ) (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ 3) :
    (a, c) ∈ ([(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)] : List (ℤ × ℤ)) := by
  have ha3 : a ≤ 3 := le_trans hac hc
  interval_cases a <;> interval_cases c <;> simp_all

/-- The type of a vertex of an ordered local triangle. -/
theorem tri_type {n : ℤ} (h : Avoiding 3 (n - 1) A) (o : Fin N) {x y z : Fin N} (htr : trg A o x y z = 1) :
    (common A o x, mu (common A o x) (tau A o x y) + mu (common A o x) (tau A o x z)) ∈ triTypes := by
  obtain ⟨hox, hoy, hoz, hxy, hxz, hyz⟩ := trg_one h o htr
  have exy : ed A o x y = 1 := by unfold ed; rw [hox, hoy, hxy]; norm_num
  have exz : ed A o x z = 1 := by unfold ed; rw [hox, hoz, hxz]; norm_num
  have yz : y ≠ z := fun e => by rw [e, h.loopless] at hyz; norm_num at hyz
  have q2 : 2 ≤ common A o x := by
    have hs := sum_ed h o x
    rw [hox, one_mul] at hs
    have := sum_le_sum_of_subset_of_nonneg (f := fun w => ed A o x w) (subset_univ {y, z})
      (fun w _ _ => by rcases ed01 h o x w with e' | e' <;> simp only [e'] <;> norm_num)
    rw [sum_pair yz, exy, exz] at this
    linarith
  have q3 := h.red_cap o x hox
  have nn : ∀ (a b : Fin N), ∀ w ∈ (univ : Finset (Fin N)), 0 ≤ A o w * A a w * A b w := fun a b w _ =>
    mul_nonneg (mul_nonneg (A_nonneg h o w) (A_nonneg h a w)) (A_nonneg h b w)
  have t1 : 1 ≤ tau A o x y := by
    have := single_le_sum (nn x y) (mem_univ z)
    rw [hoz, hxz, hyz] at this
    unfold tau; linarith
  have t2 : 1 ≤ tau A o x z := by
    have := single_le_sum (nn x z) (mem_univ y)
    rw [hoy, hxy, h.symm z y, hyz] at this
    unfold tau; linarith
  exact type_mem _ _ _ q2 q3 t1 (tau_le h o exy) t2 (tau_le h o exz)

/-- The maximum-degree screen. -/
theorem screen_false (n : ℤ) (h : Avoiding 3 (n - 1) A) (u : Fin N) (hmax : ∀ v, deg A v ≤ deg A u) (t : ℤ)
    (hok : screenOK n N (deg A u) t = true) : False := by
  unfold screenOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨ht0, ht⟩, hiso⟩, hedge⟩, htri⟩ := hok
  have k0 : 0 ≤ deg A u := deg_nonneg h u
  -- notation
  let q : Fin N → ℤ := fun x => common A u x
  let I : Fin N → ℤ := fun x => A u x * (if common A u x = 0 then 6 * Wr n N t A u x else 0)
  let E : Fin N → Fin N → ℤ := fun x y =>
    ed A u x y * (if tau A u x y = 0 then nu (common A u x) * Wr n N t A u x else 0)
  let E2 : Fin N → Fin N → ℤ := fun x y =>
    ed A u x y * (if tau A u x y = 0 then nu (common A u y) * Wr n N t A u y else 0)
  let M : Fin N → Fin N → ℤ := fun x y => mu (common A u x) (tau A u x y) * Wr n N t A u x
  have row : 0 ≤ ∑ x, A u x * Wr n N t A u x := rooted_row n h u t
  -- the identity
  have hsum : 6 * ∑ x, A u x * Wr n N t A u x =
      ∑ x, I x + ∑ x, ∑ y, E x y + ∑ x, ∑ y, ∑ z, trg A u x y z * M x y := by
    rw [mul_sum, sum_congr rfl (fun x _ => id_x h u (Wr n N t A u) x), sum_add_distrib, sum_add_distrib]
  have hE : ∑ x, ∑ y, E x y = ∑ x, ∑ y, E2 x y := by
    rw [sum_comm]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    simp only [E, E2]
    rw [ed_symm h u y x, tau_symm h u y x]
  have T1 : ∑ x, ∑ y, ∑ z, trg A u x y z * M x y = ∑ x, ∑ y, ∑ z, trg A u x y z * M x z := by
    rw [sum3_23]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
    rw [trg_23 h u x z y]
  have T2 : ∑ x, ∑ y, ∑ z, trg A u x y z * M x y = ∑ x, ∑ y, ∑ z, trg A u x y z * M y x := by
    rw [sum3_12]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
    rw [trg_12 h u y x z]
  have T3 : ∑ x, ∑ y, ∑ z, trg A u x y z * M x z = ∑ x, ∑ y, ∑ z, trg A u x y z * M y z := by
    rw [sum3_12]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
    rw [trg_12 h u y x z]
  have T4 : ∑ x, ∑ y, ∑ z, trg A u x y z * M y x = ∑ x, ∑ y, ∑ z, trg A u x y z * M z x := by
    rw [sum3_23]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
    rw [trg_23 h u x z y]
  have T5 : ∑ x, ∑ y, ∑ z, trg A u x y z * M z x = ∑ x, ∑ y, ∑ z, trg A u x y z * M z y := by
    rw [sum3_12]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _
    rw [trg_12 h u y x z]
  have h6T : 6 * ∑ x, ∑ y, ∑ z, trg A u x y z * M x y = ∑ x, ∑ y, ∑ z, trg A u x y z *
      (M x y + M x z + M y x + M y z + M z x + M z y) := by
    have e : ∀ x y z, trg A u x y z * (M x y + M x z + M y x + M y z + M z x + M z y) =
        trg A u x y z * M x y + trg A u x y z * M x z + trg A u x y z * M y x + trg A u x y z * M y z +
          trg A u x y z * M z x + trg A u x y z * M z y := fun x y z => by ring
    simp only [e, sum_add_distrib]
    rw [← T1, ← T2, ← T3, ← T1, ← T4, ← T2, ← T5, ← T4, ← T2]
    ring
  -- the pieces
  have bI : ∀ x, I x ≤ -(A u x * (if common A u x = 0 then 1 else 0)) := by
    intro x
    simp only [I]
    rcases h.binary u x with hx | hx
    · rw [hx]; simp
    · rw [hx]
      by_cases hq : common A u x = 0
      · rw [ite_eq_left hq, ite_eq_left hq]
        have w := W_aff n N (deg A u) t 0 (deg A x)
        have w' := W_aff n N (deg A u) t 0 (deg A u)
        have sl := slope_nonneg h hmax ht0 ht 0 (by norm_num)
        have dx := hmax x
        unfold Wr; rw [hq]
        nlinarith [mul_le_mul_of_nonneg_left dx sl]
      · rw [ite_eq_right hq, ite_eq_right hq]; simp
  have bE : ∀ x y, E x y + E2 x y ≤ -(ed A u x y * (if tau A u x y = 0 then 1 else 0)) := by
    intro x y
    simp only [E, E2]
    rcases ed01 h u x y with e | e
    · rw [e]; simp
    · rw [e]
      by_cases hτ : tau A u x y = 0
      · rw [ite_eq_left hτ, ite_eq_left hτ, ite_eq_left hτ]
        have a1 := q_pos h hmax ht0 ht e
        have e' : ed A u y x = 1 := by rw [ed_symm h u]; exact e
        have c1 := q_pos h hmax ht0 ht e'
        have a3 := h.red_cap u x (ed_one h u e).1
        have c3 := h.red_cap u y (ed_one h u e).2.1
        rcases le_total (common A u x) (common A u y) with hle | hle
        · have := edge_piece h hmax ht0 ht e hτ hle
          have neg := hedge (common A u x, common A u y) (edge_mem _ _ a1 hle c3)
          unfold Wr; linarith
        · have hτ' : tau A u y x = 0 := by rw [tau_symm h u]; exact hτ
          have := edge_piece h hmax ht0 ht e' hτ' hle
          have neg := hedge (common A u y, common A u x) (edge_mem _ _ c1 hle a3)
          unfold Wr; linarith
      · rw [ite_eq_right hτ, ite_eq_right hτ, ite_eq_right hτ]; simp
  have bT : ∀ x y z, trg A u x y z * (M x y + M x z + M y x + M y z + M z x + M z y) ≤ -trg A u x y z := by
    intro x y z
    rcases trg01 h u x y z with e | e
    · rw [e]; simp
    · rw [e]
      have p := tri_piece h hmax ht0 ht e
      have e2 : trg A u y x z = 1 := by rw [← trg_12 h u x y z]; exact e
      have e3 : trg A u z x y = 1 := by rw [trg_12 h u z x y, ← trg_23 h u x y z]; exact e
      have neg := htri _ (tri_type h u e) _ (tri_type h u e2) _ (tri_type h u e3)
      have tz : tau A u z y = tau A u z y := rfl
      simp only [M]
      unfold Wr
      have sw : tau A u y z = tau A u y z := rfl
      linarith
  -- sum the bounds
  have sI := sum_le_sum (fun x (_ : x ∈ univ) => bI x)
  have sE := sum_le_sum (fun x (_ : x ∈ univ) => sum_le_sum (fun y (_ : y ∈ univ) => bE x y))
  have sT := sum_le_sum (fun x (_ : x ∈ univ) => sum_le_sum (fun y (_ : y ∈ univ) =>
    sum_le_sum (fun z (_ : z ∈ univ) => bT x y z)))
  simp only [sum_add_distrib, sum_neg_distrib] at sE sT sI
  -- some piece exists
  have nI : ∀ x, 0 ≤ A u x * (if common A u x = 0 then (1 : ℤ) else 0) := fun x =>
    mul_nonneg (A_nonneg h u x) (by split_ifs <;> norm_num)
  have nE : ∀ x y, 0 ≤ ed A u x y * (if tau A u x y = 0 then (1 : ℤ) else 0) := fun x y =>
    mul_nonneg (by rcases ed01 h u x y with e | e <;> simp [e]) (by split_ifs <;> norm_num)
  have nT : ∀ x y z, 0 ≤ trg A u x y z := fun x y z => by rcases trg01 h u x y z with e | e <;> simp [e]
  have pos : 1 ≤ ∑ x, A u x * (if common A u x = 0 then (1 : ℤ) else 0) +
      ∑ x, ∑ y, ed A u x y * (if tau A u x y = 0 then (1 : ℤ) else 0) + ∑ x, ∑ y, ∑ z, trg A u x y z := by
    have s1 := sum_nonneg (fun x (_ : x ∈ univ) => nI x)
    have s2 := sum_nonneg (fun x (_ : x ∈ univ) => sum_nonneg (fun y (_ : y ∈ univ) => nE x y))
    have s3 := sum_nonneg (fun x (_ : x ∈ univ) => sum_nonneg (fun y (_ : y ∈ univ) =>
      sum_nonneg (fun z (_ : z ∈ univ) => nT x y z)))
    obtain ⟨x, hx⟩ : ∃ x, A u x = 1 := by
      by_contra hno
      push Not at hno
      have : deg A u = 0 := by
        unfold deg
        apply sum_eq_zero; intro x _
        rcases h.binary u x with e | e
        · exact e
        · exact absurd e (hno x)
      omega
    by_cases hq : common A u x = 0
    · have := single_le_sum (fun w (_ : w ∈ univ) => nI w) (mem_univ x)
      rw [hx, ite_eq_left hq] at this
      linarith
    · have q1 : 1 ≤ common A u x := by have := q_nonneg h u x; omega
      obtain ⟨y, hy⟩ : ∃ y, ed A u x y = 1 := by
        have hs := sum_ed h u x
        rw [hx, one_mul] at hs
        by_contra hno
        push Not at hno
        have : ∑ w, ed A u x w = 0 := by
          apply sum_eq_zero; intro w _
          rcases ed01 h u x w with e | e
          · exact e
          · exact absurd e (hno w)
        omega
      by_cases hτ : tau A u x y = 0
      · have := le_trans (single_le_sum (fun w (_ : w ∈ univ) => nE x w) (mem_univ y))
          (single_le_sum (fun v (_ : v ∈ univ) => sum_nonneg (fun w (_ : w ∈ univ) => nE v w)) (mem_univ x))
        rw [hy, ite_eq_left hτ] at this
        linarith
      · obtain ⟨z, hz⟩ : ∃ z, A u z * A x z * A y z = 1 := by
          by_contra hno
          push Not at hno
          have : tau A u x y = 0 := by
            unfold tau
            apply sum_eq_zero; intro w _
            have hw := hno w
            rcases h.binary u w with e1 | e1 <;> rcases h.binary x w with e2 | e2 <;>
              rcases h.binary y w with e3 | e3 <;> rw [e1, e2, e3] at hw ⊢ <;> simp at hw ⊢
          exact hτ this
        have ht1 : trg A u x y z = 1 := by
          have : trg A u x y z = ed A u x y * (A u z * A x z * A y z) := by unfold trg ed; ring
          rw [this, hy, hz]; norm_num
        have := le_trans (le_trans (single_le_sum (fun w (_ : w ∈ univ) => nT x y w) (mem_univ z))
          (single_le_sum (fun v (_ : v ∈ univ) => sum_nonneg (fun w (_ : w ∈ univ) => nT x v w)) (mem_univ y)))
          (single_le_sum (fun a (_ : a ∈ univ) => sum_nonneg (fun v (_ : v ∈ univ) =>
            sum_nonneg (fun w (_ : w ∈ univ) => nT a v w))) (mem_univ x))
        rw [ht1] at this
        linarith
  have hEE : ∑ x, ∑ y, E x y + ∑ x, ∑ y, E2 x y = 2 * ∑ x, ∑ y, E x y := by rw [← hE]; ring
  have s1 := sum_nonneg (fun x (_ : x ∈ univ) => nI x)
  have s2 := sum_nonneg (fun x (_ : x ∈ univ) => sum_nonneg (fun y (_ : y ∈ univ) => nE x y))
  have s3 := sum_nonneg (fun x (_ : x ∈ univ) => sum_nonneg (fun y (_ : y ∈ univ) =>
    sum_nonneg (fun z (_ : z ∈ univ) => nT x y z)))
  linarith [hsum, h6T, hEE, sI, sE, sT, pos, row, s1, s2, s3]

end LeapsInBounds.Proofs.BookRamseyRow4
