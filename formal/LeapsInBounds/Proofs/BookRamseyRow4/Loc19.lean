module

public import LeapsInBounds.Proofs.BookRamseyRow4.Base19
public import LeapsInBounds.Proofs.BookRamseyRow4.PageRules
public import LeapsInBounds.Proofs.BookRamseyRow4.RedDeficit

@[expose] public section

/-!
# `(4,19)@45`: the local graphs

For a vertex `u` let `H = G[N(u)]` and `Y = V ∖ N[u]` (`Yi` is its indicator). For any family `p` of vertices of `H`
and any integer `t`, counting the ordered pairs of the family with a common neighbour in `Y` gives the identity
`master`. With `q ≤ 3` on `H`, the red cap 3 and the blue cap 7 it excludes 4-cycles (`t = 1`) and 5-cycles (`t = 2`)
in `H`, and at a 6-cycle it is tight (`c6`): the edges of the cycle are tight and every `w ∈ Y` sees at most three of
its vertices. With no red `K_4` (`tri`) every local graph has girth at least six.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C19

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 45 → Fin 45 → ℤ}

/-- The indicator of `Y = V ∖ N[u]`. -/
def Yi (A : Fin 45 → Fin 45 → ℤ) (u w : Fin 45) : ℤ := 1 - (if w = u then 1 else 0) - A u w

/-- Common neighbours inside `N(u)`. -/
def cH (A : Fin 45 → Fin 45 → ℤ) (u a b : Fin 45) : ℤ := ∑ m, A u m * A a m * A b m

section

variable (h : Avoiding 3 (19 - 1) A)
include h

theorem Dnn19 (x y : Fin 45) : 0 ≤ deficit 3 (19 - 1) A x y := deficit_nonnegative h x y

theorem Dsym19 (x y : Fin 45) : deficit 3 (19 - 1) A x y = deficit 3 (19 - 1) A y x :=
  deficit_symm h (reg19 h) x y

theorem sy {x y : Fin 45} (hxy : A x y = 1) : A y x = 1 := by rw [h.symm]; exact hxy

theorem Ann (x y : Fin 45) : 0 ≤ A x y := by rcases h.binary x y with e | e <;> rw [e] ; norm_num

theorem Yi_nn (u w : Fin 45) : 0 ≤ Yi A u w := by
  unfold Yi
  by_cases e : w = u
  · subst e; rw [h.loopless]; simp
  · rw [ite_eq_right e]; rcases h.binary u w with b | b <;> rw [b] <;> norm_num

theorem Yi_cases (u w : Fin 45) : Yi A u w = 0 ∨ Yi A u w = 1 := by
  unfold Yi
  by_cases e : w = u
  · subst e; rw [h.loopless]; simp
  · rw [ite_eq_right e]; rcases h.binary u w with b | b <;> rw [b] <;> norm_num

theorem sum_Yi (u : Fin 45) : ∑ w, Yi A u w = 28 := by
  unfold Yi
  rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ u)]
  have : ∑ w, A u w = 16 := reg19 h u
  rw [this]; simp

theorem red3 {a b : Fin 45} (hab : A a b = 1) : common A a b ≤ 3 := h.red_cap a b hab

theorem blue7 {a b : Fin 45} (hne : a ≠ b) (hab : A a b = 0) : common A a b ≤ 7 := by
  have e := blue_pair_red_common 3 (19 - 1) a b hne hab
  have d := deficit_nonnegative h a b
  have d1 : deg A a = 16 := reg19 h a
  have d2 : deg A b = 16 := reg19 h b
  rw [d1, d2] at e
  norm_num at e d
  linarith

theorem cH_nn (u a b : Fin 45) : 0 ≤ cH A u a b :=
  sum_nonneg (fun m _ => mul_nonneg (mul_nonneg (Ann h u m) (Ann h a m)) (Ann h b m))

theorem cH_ge1 {u a b m : Fin 45} (hum : A u m = 1) (ham : A a m = 1) (hbm : A b m = 1) : 1 ≤ cH A u a b := by
  have := single_le_sum (fun m (_ : m ∈ univ) => mul_nonneg (mul_nonneg (Ann h u m) (Ann h a m)) (Ann h b m))
    (mem_univ m)
  rw [hum, ham, hbm] at this; unfold cH; linarith

theorem cH_ge2 {u a b m m' : Fin 45} (hne : m ≠ m') (hum : A u m = 1) (ham : A a m = 1) (hbm : A b m = 1)
    (hum' : A u m' = 1) (ham' : A a m' = 1) (hbm' : A b m' = 1) : 2 ≤ cH A u a b := by
  have := sum_le_sum_of_subset_of_nonneg (subset_univ {m, m'})
    (fun m (_ : m ∈ univ) _ => mul_nonneg (mul_nonneg (Ann h u m) (Ann h a m)) (Ann h b m))
  rw [sum_pair hne, hum, ham, hbm, hum', ham', hbm'] at this; unfold cH; linarith

theorem term_red {u a b : Fin 45} (hab : A a b = 1) : common A a b - 1 - cH A u a b ≤ 2 := by
  have := red3 h hab; have := cH_nn h u a b; linarith

theorem term_blue {u a b : Fin 45} (hne : a ≠ b) (hab : A a b = 0) {k : ℤ} (hk : k ≤ cH A u a b) :
    common A a b - 1 - cH A u a b ≤ 6 - k := by
  have := blue7 h hne hab; linarith

/-- Pairs with a common neighbour in `Y`. -/
theorem cY {u a b : Fin 45} (hua : A u a = 1) (hub : A u b = 1) :
    ∑ w, Yi A u w * (A w a * A w b) = common A a b - 1 - cH A u a b := by
  unfold Yi common cH
  simp only [sub_mul, one_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hua, hub]
  have e1 : ∑ w, A w a * A w b = ∑ k, A a k * A k b := by
    apply sum_congr rfl; intro w _; rw [h.symm w a]
  have e2 : ∑ w, A u w * (A w a * A w b) = ∑ m, A u m * A a m * A b m := by
    apply sum_congr rfl; intro w _; rw [h.symm w a, h.symm w b]; ring
  rw [e1, e2]

theorem zY {u x : Fin 45} (hux : A u x = 1) : ∑ w, Yi A u w * A w x = 15 - common A u x := by
  unfold Yi common
  simp only [sub_mul, one_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hux]
  have e1 : ∑ w, A w x = 16 := by
    rw [← reg19 h x]; unfold deg; apply sum_congr rfl; intro w _; rw [h.symm]
  rw [e1]; ring

/-- The counting identity of the cycle rows. -/
theorem master (u : Fin 45) {r : ℕ} (p : Fin r → Fin 45) (hp : ∀ i, A u (p i) = 1) (t : ℤ) :
    ∑ w, Yi A u w * ((∑ i, A w (p i) - t) * (∑ i, A w (p i) - t - 1)) + 2 * t * ∑ i, (15 - common A u (p i)) -
      28 * (t * (t + 1)) =
    ∑ i, ∑ j, (if i = j then 0 else (common A (p i) (p j) - 1 - cH A u (p i) (p j))) := by
  have sq : ∀ w, (∑ i, A w (p i)) * (∑ i, A w (p i)) - ∑ i, A w (p i) =
      ∑ i, ∑ j, (if i = j then 0 else A w (p i) * A w (p j)) := by
    intro w
    rw [sum_mul_sum]
    have : ∀ i, ∑ j, (if i = j then 0 else A w (p i) * A w (p j)) =
        ∑ j, A w (p i) * A w (p j) - A w (p i) := by
      intro i
      have : ∀ j, (if i = j then 0 else A w (p i) * A w (p j)) =
          A w (p i) * A w (p j) - if i = j then A w (p i) * A w (p j) else 0 := by
        intro j; split_ifs <;> ring
      rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ i)]
      rcases h.binary w (p i) with e | e <;> rw [e] <;> ring
    rw [sum_congr rfl (fun i _ => this i), sum_sub_distrib]
  have rhs : ∀ i j, (if i = j then 0 else (common A (p i) (p j) - 1 - cH A u (p i) (p j))) =
      ∑ w, Yi A u w * (if i = j then 0 else A w (p i) * A w (p j)) := by
    intro i j
    split_ifs
    · simp
    · exact (cY h (hp i) (hp j)).symm
  rw [sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => rhs i j))]
  rw [sum_congr rfl (fun i _ => sum_comm), sum_comm]
  simp only [← mul_sum]
  rw [← sum_congr rfl (fun w _ => congrArg (Yi A u w * ·) (sq w))]
  have zs : ∑ i, (15 - common A u (p i)) = ∑ w, Yi A u w * ∑ i, A w (p i) := by
    rw [← sum_congr rfl (fun i _ => zY h (hp i))]
    simp only [mul_sum]; rw [sum_comm]
  rw [zs]
  have y28 := sum_Yi h u
  have : ∀ w, Yi A u w * ((∑ i, A w (p i) - t) * (∑ i, A w (p i) - t - 1)) =
      Yi A u w * ((∑ i, A w (p i)) * (∑ i, A w (p i)) - ∑ i, A w (p i)) - 2 * t * (Yi A u w * ∑ i, A w (p i)) +
        t * (t + 1) * Yi A u w := by intro w; ring
  rw [sum_congr rfl (fun w _ => this w), sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, y28]
  ring

omit h in
theorem prod_nn (z t : ℤ) : 0 ≤ (z - t) * (z - t - 1) := by
  rcases le_or_gt (z - t) 0 with c | c
  · nlinarith
  · nlinarith

theorem lhs_ge (u : Fin 45) {r : ℕ} (p : Fin r → Fin 45) (t : ℤ) :
    0 ≤ ∑ w, Yi A u w * ((∑ i, A w (p i) - t) * (∑ i, A w (p i) - t - 1)) :=
  sum_nonneg (fun w _ => mul_nonneg (Yi_nn h u w) (prod_nn _ _))

theorem q_le {u x : Fin 45} (hux : A u x = 1) : 12 ≤ 15 - common A u x := by have := red3 h hux; linarith

/-- No triangle in a local graph (no red `K_4`). -/
theorem tri {u a b c : Fin 45} (hua : A u a = 1) (hub : A u b = 1) (huc : A u c = 1) (hab : A a b = 1)
    (hbc : A b c = 1) (hca : A c a = 1) : False := by
  have ha : a ∈ pages A u b := (mem_pages h).mpr ⟨hua, sy h hab⟩
  have hc : c ∈ pages A u b := (mem_pages h).mpr ⟨huc, hbc⟩
  have := pages_blue h (reg19 h) (by norm_num) (by norm_num) hub ha hc
  rw [sy h hca] at this; norm_num at this

theorem tri0 {u a b c : Fin 45} (hua : A u a = 1) (hub : A u b = 1) (huc : A u c = 1) (hab : A a b = 1)
    (hbc : A b c = 1) : A a c = 0 := by
  rcases h.binary a c with e | e
  · exact e
  · exact (tri h hua hub huc hab hbc (sy h e)).elim

theorem ne_of_adj {a b : Fin 45} (hab : A a b = 1) : a ≠ b := red_ne h hab

/-- No 4-cycle in a local graph. -/
theorem c4 {u a b c d : Fin 45} (hua : A u a = 1) (hub : A u b = 1) (huc : A u c = 1) (hud : A u d = 1)
    (hab : A a b = 1) (hbc : A b c = 1) (hcd : A c d = 1) (hda : A d a = 1) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have m := master h u ![a, b, c, d] (fun i => by fin_cases i <;> assumption) 1
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at m
  simp only [Fin.reduceEq, ite_true, ite_false, zero_add, add_zero] at m
  have l0 := lhs_ge h u ![a, b, c, d] 1
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at l0
  have bac := tri0 h hua hub huc hab hbc
  have bbd := tri0 h hub huc hud hbc hcd
  have t1 := term_red h (u := u) hab; have t2 := term_red h (u := u) (sy h hab)
  have t3 := term_red h (u := u) hbc; have t4 := term_red h (u := u) (sy h hbc)
  have t5 := term_red h (u := u) hcd; have t6 := term_red h (u := u) (sy h hcd)
  have t7 := term_red h (u := u) hda; have t8 := term_red h (u := u) (sy h hda)
  have t9 := term_blue h (u := u) hac bac (cH_ge2 h hbd hub hab (sy h hbc) hud (sy h hda) hcd)
  have t10 := term_blue h (u := u) (Ne.symm hac) (by rw [h.symm]; exact bac)
    (cH_ge2 h hbd hub (sy h hbc) hab hud hcd (sy h hda))
  have t11 := term_blue h (u := u) hbd bbd (cH_ge2 h hac hua (sy h hab) hda huc hbc (sy h hcd))
  have t12 := term_blue h (u := u) (Ne.symm hbd) (by rw [h.symm]; exact bbd)
    (cH_ge2 h hac hua hda (sy h hab) huc (sy h hcd) hbc)
  have q1 := q_le h hua; have q2 := q_le h hub; have q3 := q_le h huc; have q4 := q_le h hud
  linarith

/-- No 5-cycle in a local graph. -/
theorem c5 {u a b c d e : Fin 45} (hua : A u a = 1) (hub : A u b = 1) (huc : A u c = 1) (hud : A u d = 1)
    (hue : A u e = 1) (hab : A a b = 1) (hbc : A b c = 1) (hcd : A c d = 1) (hde : A d e = 1) (hea : A e a = 1) :
    False := by
  have m := master h u ![a, b, c, d, e] (fun i => by fin_cases i <;> assumption) 2
  have l0 := lhs_ge h u ![a, b, c, d, e] 2
  have nac : a ≠ c := by rintro rfl; exact tri h hua hud hue hcd hde hea
  have bac : A a c = 0 := tri0 h hua hub huc hab hbc
  have bca : A c a = 0 := tri0 h huc hub hua (sy h hbc) (sy h hab)
  have nbd : b ≠ d := by rintro rfl; exact tri h hub hue hua hde hea hab
  have bbd : A b d = 0 := tri0 h hub huc hud hbc hcd
  have bdb : A d b = 0 := tri0 h hud huc hub (sy h hcd) (sy h hbc)
  have nce : c ≠ e := by rintro rfl; exact tri h huc hua hub hea hab hbc
  have bce : A c e = 0 := tri0 h huc hud hue hcd hde
  have bec : A e c = 0 := tri0 h hue hud huc (sy h hde) (sy h hcd)
  have nda : d ≠ a := by rintro rfl; exact tri h hud hub huc hab hbc hcd
  have bda : A d a = 0 := tri0 h hud hue hua hde hea
  have bad : A a d = 0 := tri0 h hua hue hud (sy h hea) (sy h hde)
  have neb : e ≠ b := by rintro rfl; exact tri h hue huc hud hbc hcd hde
  have beb : A e b = 0 := tri0 h hue hua hub hea hab
  have bbe : A b e = 0 := tri0 h hub hua hue (sy h hab) (sy h hea)
  have tab := term_red h (u := u) hab
  have tac := term_blue h (u := u) nac bac (cH_ge1 h hub hab (sy h hbc))
  have tad := term_blue h (u := u) (Ne.symm nda) bad (cH_ge1 h hue (sy h hea) hde)
  have tae := term_red h (u := u) (sy h hea)
  have tba := term_red h (u := u) (sy h hab)
  have tbc := term_red h (u := u) hbc
  have tbd := term_blue h (u := u) nbd bbd (cH_ge1 h huc hbc (sy h hcd))
  have tbe := term_blue h (u := u) (Ne.symm neb) bbe (cH_ge1 h hua (sy h hab) hea)
  have tca := term_blue h (u := u) (Ne.symm nac) bca (cH_ge1 h hub (sy h hbc) hab)
  have tcb := term_red h (u := u) (sy h hbc)
  have tcd := term_red h (u := u) hcd
  have tce := term_blue h (u := u) nce bce (cH_ge1 h hud hcd (sy h hde))
  have tda := term_blue h (u := u) nda bda (cH_ge1 h hue hde (sy h hea))
  have tdb := term_blue h (u := u) (Ne.symm nbd) bdb (cH_ge1 h huc (sy h hcd) hbc)
  have tdc := term_red h (u := u) (sy h hcd)
  have tde := term_red h (u := u) hde
  have tea := term_red h (u := u) hea
  have teb := term_blue h (u := u) neb beb (cH_ge1 h hua hea (sy h hab))
  have tec := term_blue h (u := u) (Ne.symm nce) bec (cH_ge1 h hud (sy h hde) hcd)
  have ted := term_red h (u := u) (sy h hde)
  have qa := q_le h hua
  have qb := q_le h hub
  have qc := q_le h huc
  have qd := q_le h hud
  have qe := q_le h hue

  set L := ∑ w, Yi A u w * ((∑ i, A w (![a, b, c, d, e] i) - 2) * (∑ i, A w (![a, b, c, d, e] i) - 2 - 1)) with hL
  clear_value L
  simp [Fin.sum_univ_succ] at m
  linarith

/-- A 6-cycle in a local graph is tight: its edges are tight and every `w ∈ Y` sees at most three of its vertices. -/
theorem c6 {u a b c d e f : Fin 45} (hua : A u a = 1) (hub : A u b = 1) (huc : A u c = 1) (hud : A u d = 1)
    (hue : A u e = 1) (huf : A u f = 1) (hab : A a b = 1) (hbc : A b c = 1) (hcd : A c d = 1) (hde : A d e = 1)
    (hef : A e f = 1) (hfa : A f a = 1) (nac : a ≠ c) (nbd : b ≠ d) (nce : c ≠ e) (ndf : d ≠ f) (nea : e ≠ a)
    (nfb : f ≠ b) :
    common A a b = 3 ∧ ∀ w, Yi A u w = 1 → A w a + A w b + A w c + A w d + A w e + A w f ≤ 3 := by
  set p : Fin 6 → Fin 45 := ![a, b, c, d, e, f] with hp
  have hpu : ∀ i, A u (p i) = 1 := fun i => by fin_cases i <;> assumption
  have m := master h u p hpu 2
  have l0 := lhs_ge h u p 2
  have bac : A a c = 0 := tri0 h hua hub huc hab hbc
  have bca : A c a = 0 := tri0 h huc hub hua (sy h hbc) (sy h hab)
  have bbd : A b d = 0 := tri0 h hub huc hud hbc hcd
  have bdb : A d b = 0 := tri0 h hud huc hub (sy h hcd) (sy h hbc)
  have bce : A c e = 0 := tri0 h huc hud hue hcd hde
  have bec : A e c = 0 := tri0 h hue hud huc (sy h hde) (sy h hcd)
  have bdf : A d f = 0 := tri0 h hud hue huf hde hef
  have bfd : A f d = 0 := tri0 h huf hue hud (sy h hef) (sy h hde)
  have bea : A e a = 0 := tri0 h hue huf hua hef hfa
  have bae : A a e = 0 := tri0 h hua huf hue (sy h hfa) (sy h hef)
  have bfb : A f b = 0 := tri0 h huf hua hub hfa hab
  have bbf : A b f = 0 := tri0 h hub hua huf (sy h hab) (sy h hfa)
  have nad : a ≠ d := by rintro rfl; exact tri h hua hub huc hab hbc hcd
  have bad : A a d = 0 := by
    rcases h.binary a d with ee | ee
    · exact ee
    · exact (c4 h hua hub huc hud hab hbc hcd (sy h ee) nac nbd).elim
  have bda : A d a = 0 := by rw [h.symm]; exact bad
  have nbe : b ≠ e := by rintro rfl; exact tri h hub huc hud hbc hcd hde
  have bbe : A b e = 0 := by
    rcases h.binary b e with ee | ee
    · exact ee
    · exact (c4 h hub huc hud hue hbc hcd hde (sy h ee) nbd nce).elim
  have beb : A e b = 0 := by rw [h.symm]; exact bbe
  have ncf : c ≠ f := by rintro rfl; exact tri h huc hud hue hcd hde hef
  have bcf : A c f = 0 := by
    rcases h.binary c f with ee | ee
    · exact ee
    · exact (c4 h huc hud hue huf hcd hde hef (sy h ee) nce ndf).elim
  have bfc : A f c = 0 := by rw [h.symm]; exact bcf
  have tab := term_red h (u := u) hab
  have tac := term_blue h (u := u) nac bac (cH_ge1 h hub hab (sy h hbc))
  have tad := term_blue h (u := u) nad bad (cH_nn h u a d)
  have tae := term_blue h (u := u) (Ne.symm nea) bae (cH_ge1 h huf (sy h hfa) hef)
  have taf := term_red h (u := u) (sy h hfa)
  have tba := term_red h (u := u) (sy h hab)
  have tbc := term_red h (u := u) hbc
  have tbd := term_blue h (u := u) nbd bbd (cH_ge1 h huc hbc (sy h hcd))
  have tbe := term_blue h (u := u) nbe bbe (cH_nn h u b e)
  have tbf := term_blue h (u := u) (Ne.symm nfb) bbf (cH_ge1 h hua (sy h hab) hfa)
  have tca := term_blue h (u := u) (Ne.symm nac) bca (cH_ge1 h hub (sy h hbc) hab)
  have tcb := term_red h (u := u) (sy h hbc)
  have tcd := term_red h (u := u) hcd
  have tce := term_blue h (u := u) nce bce (cH_ge1 h hud hcd (sy h hde))
  have tcf := term_blue h (u := u) ncf bcf (cH_nn h u c f)
  have tda := term_blue h (u := u) (Ne.symm nad) bda (cH_nn h u d a)
  have tdb := term_blue h (u := u) (Ne.symm nbd) bdb (cH_ge1 h huc (sy h hcd) hbc)
  have tdc := term_red h (u := u) (sy h hcd)
  have tde := term_red h (u := u) hde
  have tdf := term_blue h (u := u) ndf bdf (cH_ge1 h hue hde (sy h hef))
  have tea := term_blue h (u := u) nea bea (cH_ge1 h huf hef (sy h hfa))
  have teb := term_blue h (u := u) (Ne.symm nbe) beb (cH_nn h u e b)
  have tec := term_blue h (u := u) (Ne.symm nce) bec (cH_ge1 h hud (sy h hde) hcd)
  have ted := term_red h (u := u) (sy h hde)
  have tef := term_red h (u := u) hef
  have tfa := term_red h (u := u) hfa
  have tfb := term_blue h (u := u) nfb bfb (cH_ge1 h hua hfa (sy h hab))
  have tfc := term_blue h (u := u) (Ne.symm ncf) bfc (cH_nn h u f c)
  have tfd := term_blue h (u := u) (Ne.symm ndf) bfd (cH_ge1 h hue (sy h hef) hde)
  have tfe := term_red h (u := u) (sy h hef)
  have qa := q_le h hua
  have qb := q_le h hub
  have qc := q_le h huc
  have qd := q_le h hud
  have qe := q_le h hue
  have qf := q_le h huf

  have Q : 72 ≤ ∑ i, (15 - common A u (p i)) := by
    simp [hp, Fin.sum_univ_succ]; linarith
  have R : ∑ i, ∑ j, (if i = j then (0 : ℤ) else (common A (p i) (p j) - 1 - cH A u (p i) (p j))) ≤
      118 + (common A a b - 1 - cH A u a b) := by
    simp [hp, Fin.sum_univ_succ]; linarith
  have cab := cH_nn h u a b
  have r3 := red3 h hab
  refine ⟨by linarith, fun w hw => ?_⟩
  have L0 : ∑ w, Yi A u w * ((∑ i, A w (p i) - 2) * (∑ i, A w (p i) - 2 - 1)) = 0 := by linarith
  have each := (sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg (Yi_nn h u w) (prod_nn _ _))).mp L0 w (mem_univ w)
  rw [hw, one_mul] at each
  have zs : ∑ i, A w (p i) = A w a + A w b + A w c + A w d + A w e + A w f := by
    simp [hp, Fin.sum_univ_succ]; ring
  rw [zs] at each
  rcases mul_eq_zero.mp each with z | z <;> linarith

end

end LeapsInBounds.Proofs.BookRamseyRow4.C19
