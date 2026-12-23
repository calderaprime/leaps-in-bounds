module

public import LeapsInBounds.Proofs.BookRamsey51235.No1432
public import LeapsInBounds.Proofs.BookRamsey51235.Spec1434

/-!
# R(B_5, B_12) <= 35: the histogram `14^1 15^34`

Let `x` be the vertex of degree `14`, `S = N(x)` and `T = V ∖ N[x]`.

* The row identity at the reference degree `15` (`sigma = -1`) gives `rho_x = 0`, `rho_v = 3` on `S` and `rho_y = 1`
  on `T`. So `x` is tight at the reference degree `14`: `D_xu = 0`, `c_xv = 4` on `S` and `c_xy = 7` on `T`.
* For `y ∈ T`, `Σ_{u ∈ S} D_uy = 8 · 14 - 4 c_xy - Σ_{w ∼ y} c_xw = 112 - 28 - 84 = 0`, so the deficits of `y`
  lie in `T`: they form a perfect matching `p` on `T`.
* This is the data `Data1434`, and `Data1434.false` excludes it.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen Finset Matrix

set_option linter.concreteInstances false

/-- No graph of the cell has the histogram `14^1 15^34`. -/
theorem no_14_1_15_34 : NoHist vals [0, 0, 0, 0, 0, 1, 34, 0, 0, 0, 0, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hd : ∀ u, G.degree u = 14 ∨ G.degree u = 15 := by
    intro u
    have pos : ∀ i < vals.length, G.degree u = vals.getD i 0 →
        0 < [0, 0, 0, 0, 0, 1, 34, 0, 0, 0, 0, 0, 0, 0].getD i 0 := by
      intro i hi e
      rw [← hcount i hi]
      exact card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, e⟩⟩
    have hm := hdeg u
    simp only [vals, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd (pos 0 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 1 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 2 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 3 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 4 (by decide) (by rw [h]; rfl)) (by decide)
    · left; exact h
    · right; exact h
    · exact absurd (pos 7 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 8 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 9 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 10 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 11 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 12 (by decide) (by rw [h]; rfl)) (by decide)
    · exact absurd (pos 13 (by decide) (by rw [h]; rfl)) (by decide)
  have hE : ∑ u, eX G u = 1 := by
    have h5 := hcount 5 (by decide)
    have v5 : vals.getD 5 0 = 14 := rfl
    rw [v5] at h5
    simp only [eX]
    rw [← natCast_card_filter, h5]
    rfl
  have e01 : ∀ u, eX G u = 0 ∨ eX G u = 1 := by
    intro u; unfold eX; split_ifs <;> simp
  -- the vertex of degree 14
  obtain ⟨x, hx⟩ : ∃ x, eX G x = 1 := by
    by_contra hn
    push Not at hn
    have : ∑ u, eX G u = 0 := sum_eq_zero (fun u _ => (e01 u).resolve_right (hn u))
    rw [hE] at this; norm_num at this
  have eu : ∀ u, eX G u = if u = x then 1 else 0 := by
    intro u
    by_cases e : u = x
    · subst e; rw [hx]; simp
    · simp only [e, ite_false]
      rcases e01 u with h0 | h1
      · exact h0
      · exfalso
        have s : eX G u + eX G x ≤ ∑ w, eX G w := by
          rw [← sum_pair e]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun w _ _ => by rcases e01 w with a | a <;> rw [a]; norm_num)
        rw [h1, hx, hE] at s; norm_num at s
  have dR : ∀ u, degR G u = 15 - eX G u := by
    intro u; rw [degree_card]; unfold eX; rcases hd u with h | h <;> simp [h]
  have dlE : ∀ u, dl G 15 u = -eX G u := by
    intro u; rw [dl, dR u]; ring
  have rho : ∀ u, rhoAct G u = 1 - eX G u + 2 * lX G u := by
    intro u
    have h := rho_row G 15 2 4 hc15 hh15 u
    have hs : sgm G 15 = -1 := by simp only [sgm, dlE, sum_neg_distrib, hE]
    have hn : nbS G 15 u = -lX G u := by simp only [nbS, dlE, mul_neg, sum_neg_distrib, lX]
    have e2 : eX G u ^ 2 = eX G u := by rcases e01 u with e | e <;> rw [e] <;> norm_num
    rw [cardN, hs, hn, dlE u, neg_sq, e2] at h
    linarith
  have lXe : ∀ u, lX G u = ar G x u := by
    intro u
    simp only [lX, eu, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact ar_symm G u x
  have axx : ar G x x = 0 := ar_self G x
  have degx : degR G x = 14 := by rw [dR x, hx]; norm_num
  have degu : ∀ u, u ≠ x → degR G u = 15 := by intro u hu; rw [dR u, eu u]; simp [hu]
  have a01 := ar_zero_or_one G
  have tz : Tight G 14 x := by
    unfold Tight
    exact ⟨degx, by rw [rho x, hx, lXe x, axx]; norm_num⟩
  have tx : ∀ u, tdef G x u = 0 := fun u => tz.row G 14 red blue u
  have nex : ∀ u, ar G x u = 1 → u ≠ x := by
    intro u a e; rw [e, axx] at a; norm_num at a
  have cS : ∀ u, ar G x u = 1 → cRR G x u = 4 := by
    intro u a
    have adj : G.Adj x u := by by_contra hn; simp [ar, hn] at a
    have := (counts_red G (Ne.symm (nex u a)) adj).1
    rw [tx u, CR_eq] at this; linarith
  have cT : ∀ u, u ≠ x → ar G x u = 0 → cRR G x u = 7 := by
    intro u hu a
    have nadj : ¬ G.Adj x u := by intro hj; simp [ar, hj] at a
    have c1 := (counts_blue G (Ne.symm hu) nadj).1
    have c2 := (counts_blue G (Ne.symm hu) nadj).2.1
    rw [tx u, CB_eq] at c1
    rw [degx, degu u hu, cardN] at c2
    linarith
  have cRx : ∀ w, cRR G x w = 7 - 3 * ar G x w + 7 * (if w = x then 1 else 0) := by
    intro w
    by_cases e : w = x
    · rw [e, cRR_self, degx, axx]; norm_num
    · simp only [e, ite_false]
      rcases a01 x w with a | a
      · rw [cT w e a, a]; norm_num
      · rw [cS w a, a]; norm_num
  -- the deficit of a pair of degree-15 vertices
  have tdef15 : ∀ u v, u ≠ v → u ≠ x → v ≠ x → tdef G u v = 8 - 4 * ar G u v - cRR G u v := by
    intro u v huv hu hv
    by_cases adj : G.Adj u v
    · have c1 := (counts_red G huv adj).1
      have a1 : ar G u v = 1 := by simp [ar, adj]
      rw [CR_eq] at c1; rw [a1]; linarith
    · have c1 := (counts_blue G huv adj).1
      have c2 := (counts_blue G huv adj).2.1
      have a0 : ar G u v = 0 := by simp [ar, adj]
      rw [CB_eq] at c1
      rw [degu u hu, degu v hv, cardN] at c2
      rw [a0]; linarith
  -- the deficits between S and T vanish
  have tST : ∀ u y, ar G x u = 1 → y ≠ x → ar G x y = 0 → tdef G u y = 0 := by
    intro u y au hy ay
    have e1 : ∀ v, ar G x v * tdef G v y = 8 * ar G x v - 4 * (ar G x v * ar G v y) - ar G x v * cRR G v y := by
      intro v
      rcases a01 x v with a | a
      · rw [a]; ring
      · have hvy : v ≠ y := by intro e; rw [e, ay] at a; norm_num at a
        rw [tdef15 v y hvy (nex v a) hy]; ring
    have s2 : ∑ v, ar G x v * ar G v y = cRR G x y := by
      simp only [cRR]; exact sum_congr rfl (fun v _ => by rw [ar_symm G v y])
    have s3 : ∑ v, ar G x v * cRR G v y = ∑ w, ar G y w * cRR G x w := by
      simp only [cRR, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro w _
      apply sum_congr rfl; intro v _
      rw [ar_symm G v w]; ring
    have s4 : ∑ w, ar G y w * cRR G x w = 84 := by
      have e2 : ∀ w, ar G y w * cRR G x w = 7 * ar G y w - 3 * (ar G y w * ar G x w) +
          7 * (ar G y w * (if w = x then 1 else 0)) := by
        intro w; rw [cRx w]
        rcases a01 y w with a | a <;> rcases a01 x w with b | b <;> rw [a, b] <;> ring
      rw [sum_congr rfl (fun w _ => e2 w), sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      have d1 : ∑ w, ar G y w = 15 := degu y hy
      have d2 : ∑ w, ar G y w * ar G x w = 7 := by
        have := cT y hy ay; rw [cRR] at this; rw [← this]
        exact sum_congr rfl (fun w _ => by ring)
      have d3 : ∑ w, ar G y w * (if w = x then (1 : ℤ) else 0) = 0 := by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
        rw [ar_symm]; exact ay
      rw [d1, d2, d3]; norm_num
    have tot : ∑ v, ar G x v * tdef G v y = 0 := by
      rw [sum_congr rfl (fun v _ => e1 v), sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, s2, s3, s4]
      have : ∑ v, ar G x v = 14 := degx
      rw [this, cT y hy ay]; norm_num
    have hz := (sum_eq_zero_iff_of_nonneg (fun v _ =>
      mul_nonneg (ar_nonneg' G x v) (tdef_nonneg G red blue v y))).mp tot u (mem_univ u)
    rw [au, one_mul] at hz
    exact hz
  -- the deficits of a vertex of T: one partner in T
  have rT : ∀ y, y ≠ x → ar G x y = 0 → rhoAct G y = 1 := by
    intro y hy ay
    rw [rho y, eu y, lXe y, ay]; simp [hy]
  have part : ∀ y, ∃ k, (y ≠ x ∧ ar G x y = 0) →
      (tdef G y k = 1 ∧ ∀ k', k' ≠ k → tdef G y k' = 0) := by
    intro y
    by_cases hT : y ≠ x ∧ ar G x y = 0
    · obtain ⟨hy, ay⟩ := hT
      have hr := rT y hy ay
      have pos : 0 < ∑ k, tdef G y k := by rw [← rhoAct, hr]; norm_num
      obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℤ)) (by simpa using pos)
      refine ⟨k, fun _ => ⟨?_, ?_⟩⟩
      · have le1 : tdef G y k ≤ ∑ j, tdef G y j :=
          single_le_sum (fun j _ => tdef_nonneg G red blue y j) (mem_univ k)
        rw [← rhoAct, hr] at le1
        omega
      · intro k' hk'
        have s : tdef G y k + tdef G y k' ≤ ∑ j, tdef G y j := by
          rw [← sum_pair (Ne.symm hk')]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => tdef_nonneg G red blue y j)
        rw [← rhoAct, hr] at s
        have := tdef_nonneg G red blue y k'
        omega
    · exact ⟨x, fun h => absurd h hT⟩
  choose p hp using part
  -- the matrix data
  let ex : Fin 35 → ℚ := fun u => if u = x then 1 else 0
  let sS : Fin 35 → ℚ := fun u => (ar G x u : ℚ)
  let tT : Fin 35 → ℚ := fun u => 1 - (ar G x u : ℚ) - (if u = x then 1 else 0)
  let f := (Int.castRingHom ℚ).mapMatrix (m := Fin 35)
  let Z : Matrix (Fin 35) (Fin 35) ℚ := f (Mz G 15 2)
  let D : Matrix (Fin 35) (Fin 35) ℚ := f (Matrix.of fun u v => tdef G u v)
  have Zapp : ∀ i k, Z i k = (Mz G 15 2 i k : ℚ) := fun i k => rfl
  have Dapp : ∀ i k, D i k = (tdef G i k : ℚ) := fun i k => rfl
  have inT : ∀ i, tT i = 1 ↔ (i ≠ x ∧ ar G x i = 0) := by
    intro i
    simp only [tT]
    by_cases e : i = x
    · rw [e, axx]; simp
    · rcases a01 x i with a | a <;> simp [a, e]
  have Drow : ∀ i, tT i = 1 → ∀ k, D i k = if k = p i then 1 else 0 := by
    intro i hi k
    have hpi := hp i ((inT i).mp hi)
    rw [Dapp]
    by_cases e : k = p i
    · rw [e, hpi.1]; simp
    · rw [hpi.2 k e]; simp [e]
  have pT : ∀ i, tT i = 1 → tT (p i) = 1 := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := (inT i).mp hi
    have h1 := (hp i ⟨hi1, hi2⟩).1
    rw [inT]
    refine ⟨?_, ?_⟩
    · intro e; rw [e, tdef_symm' G, tx] at h1; norm_num at h1
    · rcases a01 x (p i) with a | a
      · exact a
      · exfalso
        have := tST (p i) i a hi1 hi2
        rw [tdef_symm' G] at this
        rw [this] at h1; norm_num at h1
  have pp : ∀ i, tT i = 1 → p (p i) = i := by
    intro i hi
    have hT := pT i hi
    have h1 := (hp i ((inT i).mp hi)).1
    by_contra hne
    have := (hp (p i) ((inT (p i)).mp hT)).2 i (Ne.symm hne)
    rw [tdef_symm' G] at this
    rw [h1] at this; norm_num at this
  have pne : ∀ i, tT i = 1 → p i ≠ i := by
    intro i hi e
    have h1 := (hp i ((inT i).mp hi)).1
    rw [e] at h1
    simp [tdef, ar_self, ab_self] at h1
  -- integer identities for the matrix data
  have MzE : ∀ v k, Mz G 15 2 v k = ar G v k + (if v = k then 2 - (if v = x then 1 else 0) else 0) := by
    intro v k; simp only [Mz, dlE, eu]; split_ifs <;> ring
  have IZS : ∀ v, ∑ k, Mz G 15 2 v k * ar G x k =
      6 * ar G x v + 7 * (1 - ar G x v - (if v = x then 1 else 0)) + 14 * (if v = x then 1 else 0) := by
    intro v
    have e1 : ∀ k, Mz G 15 2 v k * ar G x k = ar G x k * ar G v k +
        (if v = k then (2 - (if v = x then 1 else 0)) * ar G x v else 0) := by
      intro k; rw [MzE]
      by_cases h1 : v = k
      · subst h1; simp only [ite_true]; ring
      · simp only [h1, ite_false]; ring
    rw [sum_congr rfl (fun k _ => e1 k), sum_add_distrib, sum_ite_eq]
    simp only [mem_univ, ite_true]
    have c : ∑ k, ar G x k * ar G v k = cRR G x v := rfl
    rw [c, cRx v]
    by_cases e : v = x
    · subst e; rw [axx]; simp
    · simp only [e, ite_false]; ring
  have IZT : ∀ v, ∑ k, Mz G 15 2 v k * (1 - ar G x k - (if k = x then 1 else 0)) =
      10 * ar G x v + 10 * (1 - ar G x v - (if v = x then 1 else 0)) := by
    intro v
    have e1 : ∀ k, Mz G 15 2 v k * (1 - ar G x k - (if k = x then 1 else 0)) =
        Mz G 15 2 v k - Mz G 15 2 v k * ar G x k - (if k = x then Mz G 15 2 v k else 0) := by
      intro k; split_ifs <;> ring
    rw [sum_congr rfl (fun k _ => e1 k), sum_sub_distrib, sum_sub_distrib, Mz_row, IZS v, sum_ite_eq']
    simp only [mem_univ, ite_true]
    rw [MzE v x, dlE, eu, ar_symm G v x]
    by_cases e : v = x
    · subst e; rw [axx]; simp
    · simp only [e, ite_false]; ring
  have Ztr : ∑ i, Mz G 15 2 i i = 69 := by
    have e1 : ∀ i, Mz G 15 2 i i = 2 - (if i = x then 1 else 0) := by
      intro i; rw [MzE, ar_self]; simp
    rw [sum_congr rfl (fun i _ => e1 i), sum_sub_distrib, sum_ite_eq']
    simp only [mem_univ, ite_true]
    rw [sum_const, card_univ, Fintype.card_fin]
    have : (Cell.N : ℕ) = 35 := rfl
    rw [this]; norm_num
  have ZZtr : ∑ i, (Mz G 15 2 * Mz G 15 2) i i = 661 := by
    have e1 : ∀ i, (Mz G 15 2 * Mz G 15 2) i i = 19 - 4 * (if i = x then 1 else 0) := by
      intro i
      rw [Mz_sq G 15 2 4 hc15 hh15]
      simp only [ite_true, Ez, wz, dlE, eu, tdef, ar_self, ab_self]
      split_ifs <;> ring
    rw [sum_congr rfl (fun i _ => e1 i), sum_sub_distrib, ← mul_sum, sum_ite_eq']
    simp only [mem_univ, ite_true]
    rw [sum_const, card_univ, Fintype.card_fin]
    have : (Cell.N : ℕ) = 35 := rfl
    rw [this]; norm_num
  have cardQ : ∑ _i : Fin 35, (1 : ℚ) = 35 := by simp
  -- the data
  have data : Data1434 ex sS tT Z D p := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Drow, pT, pp, pne⟩
    · intro i
      simp only [ex, sS, tT]
      by_cases e : i = x
      · subst e; rw [axx]; simp
      · rcases a01 x i with a | a <;> simp [a, e]
    · simp [ex]
    · have : ((∑ u, ar G x u : ℤ) : ℚ) = 14 := by rw [show ∑ u, ar G x u = 14 from degx]; norm_num
      push_cast at this; exact this
    · have h1 : ((∑ u, ar G x u : ℤ) : ℚ) = 14 := by rw [show ∑ u, ar G x u = 14 from degx]; norm_num
      push_cast at h1
      simp only [tT, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, cardQ]
      rw [show (∑ u : Fin 35, ((ar G x u : ℤ) : ℚ)) = 14 from h1]
      norm_num
    · ext i k; rw [transpose_apply, Zapp, Zapp, Mz_symm]
    · funext v
      simp only [mulVec, dotProduct, Zapp, ex, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
        Pi.add_apply, sS]
      rw [MzE, ar_symm G v x]
      by_cases e : v = x
      · subst e; rw [axx]; simp
      · simp [e]
    · funext v
      have := congrArg (Int.cast : ℤ → ℚ) (IZS v)
      push_cast at this
      simp only [mulVec, dotProduct, Zapp, sS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tT, ex]
      exact this
    · funext v
      have := congrArg (Int.cast : ℤ → ℚ) (IZT v)
      push_cast at this
      simp only [mulVec, dotProduct, Zapp, sS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tT]
      exact this
    · have := congrArg (Int.cast : ℤ → ℚ) Ztr
      push_cast at this
      simp only [Matrix.trace, Matrix.diag, Zapp]; exact this
    · have := congrArg (Int.cast : ℤ → ℚ) ZZtr
      push_cast at this
      have hm : Z * Z = f (Mz G 15 2 * Mz G 15 2) := (map_mul f _ _).symm
      rw [hm]
      simp only [Matrix.trace, Matrix.diag]; exact this
    · have hm : Z * Z = f (Mz G 15 2 * Mz G 15 2) := (map_mul f _ _).symm
      rw [hm]
      ext i k
      have e := Mz_sq G 15 2 4 hc15 hh15 i k
      simp only [Ez, wz, dlE, eu] at e
      simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, e, Int.coe_castRingHom, Matrix.add_apply, Matrix.sub_apply,
        diagonal_apply, vecMulVec_apply, Dapp, ex]
      push_cast
      split_ifs <;> ring
    · ext i k; rw [transpose_apply, Dapp, Dapp, tdef_symm' G]
  exact data.false

end LeapsInBounds.Proofs.BookRamsey51235
