module

public import LeapsInBounds.Proofs.BookRamsey51235.CellDefs
public import LeapsInBounds.Proofs.BookRamseyGen.TightBridge

/-!
# R(B_5, B_12) <= 35: the histogram `14^3 15^32`

Let `X` be the three vertices of degree `14`, `e_u = [u ∈ X]` and `l_u = |N(u) ∩ X|`.

* The row identity at the reference degree `15` (`sigma = -3`) gives `rho_u = 2 l_u - 1 - e_u`, so `l_u ≥ 1`.
* Double counting the red edges between `X` and its complement gives `∑_{u ∉ X} l_u = ∑_{x ∈ X} (14 - l_x)`.
* For `w ∉ X`, the page caps (`4` on a red pair, `15 + 14 - 22 = 7` on a blue pair) give
  `∑_{u ~ w} l_u = ∑_{x ∈ X} c_{wx} ≤ 21 - 3 l_w`.
* If some `z ∈ X` has `l_z = 1`, then `z` is tight at the reference degree `14`, and the tight-vertex identity (C)
  gives `l_v ≥ 2` for its `13` neighbours `v ∉ X`. So `∑_{u ∉ X} l_u ≥ 45`, but it is at most `39`.
* Otherwise every `x ∈ X` has `l_x = 2`, so `∑_{u ~ w} l_u ≥ 15 + l_w` for `w ∉ X` and `l_w = 1`. Then
  `∑_{u ∉ X} l_u` is both `32` and `36`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

theorem cardN : (Fintype.card (Fin Cell.N) : ℤ) = 35 := by simp [Cell.N]

theorem hc15 : ((CR : ℕ) : ℤ) + 2 * 2 = 2 * 4 := by decide

theorem hh15 : (2 : ℤ) * 4 = 2 * 15 + (CB : ℕ) + 2 - Fintype.card (Fin Cell.N) := by
  rw [cardN]; decide

theorem hc14 : ((CR : ℕ) : ℤ) + 2 * 1 = 2 * 3 := by decide

theorem hh14 : (2 : ℤ) * 3 = 2 * 14 + (CB : ℕ) + 2 - Fintype.card (Fin Cell.N) := by
  rw [cardN]; decide

theorem CR_eq : ((CR : ℕ) : ℤ) = 4 := by decide

theorem CB_eq : ((CB : ℕ) : ℤ) = 11 := by decide

/-- The indicator of degree `14`. -/
def eX (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (u : Fin Cell.N) : ℤ :=
  if G.degree u = 14 then 1 else 0

/-- The number of red neighbours of degree `14`. -/
def lX (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (u : Fin Cell.N) : ℤ := ∑ w, ar G u w * eX G w

/-- No graph of the cell has the histogram `14^3 15^32`. -/
theorem no_14_3_15_32 : NoHist vals [0, 0, 0, 0, 0, 3, 32, 0, 0, 0, 0, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hd : ∀ u, G.degree u = 14 ∨ G.degree u = 15 := by
    intro u
    have pos : ∀ i < vals.length, G.degree u = vals.getD i 0 →
        0 < [0, 0, 0, 0, 0, 3, 32, 0, 0, 0, 0, 0, 0, 0].getD i 0 := by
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
  have hE : ∑ u, eX G u = 3 := by
    have h5 := hcount 5 (by decide)
    have v5 : vals.getD 5 0 = 14 := rfl
    rw [v5] at h5
    simp only [eX]
    rw [← natCast_card_filter, h5]
    rfl
  have e01 : ∀ u, eX G u = 0 ∨ eX G u = 1 := by
    intro u; unfold eX; split_ifs <;> simp
  have dR : ∀ u, degR G u = 15 - eX G u := by
    intro u; rw [degree_card]; unfold eX; rcases hd u with h | h <;> simp [h]
  have dlE : ∀ u, dl G 15 u = -eX G u := by
    intro u; rw [dl, dR u]; ring
  have rho : ∀ u, rhoAct G u = -1 - eX G u + 2 * lX G u := by
    intro u
    have h := rho_row G 15 2 4 hc15 hh15 u
    have hs : sgm G 15 = -3 := by simp only [sgm, dlE, sum_neg_distrib, hE]
    have hn : nbS G 15 u = -lX G u := by simp only [nbS, dlE, mul_neg, sum_neg_distrib, lX]
    have e2 : eX G u ^ 2 = eX G u := by rcases e01 u with e | e <;> rw [e] <;> norm_num
    rw [cardN, hs, hn, dlE u, neg_sq, e2] at h
    linarith
  have l1 : ∀ u, 1 ≤ lX G u := by
    intro u
    have h := rhoAct_nonneg G red blue u
    rw [rho u] at h
    rcases e01 u with e | e <;> rw [e] at h <;> omega
  -- double counting the red edges between `X` and its complement
  have dc : ∑ u, (1 - eX G u) * lX G u = ∑ w, eX G w * (degR G w - lX G w) := by
    have e1 : ∀ w, eX G w * (degR G w - lX G w) = ∑ u, (1 - eX G u) * (ar G u w * eX G w) := by
      intro w
      simp only [degR, lX, mul_sub, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      rw [ar_symm G w u]
      ring
    rw [sum_congr rfl (fun w _ => e1 w), sum_comm]
    simp only [lX, mul_sum]
  have card0 : ∑ u, (1 - eX G u) = 32 := by
    rw [sum_sub_distrib, hE, sum_const, card_univ, nsmul_eq_mul, mul_one, cardN]
    norm_num
  by_cases hA : ∃ z, eX G z = 1 ∧ lX G z = 1
  · obtain ⟨z, ez, lz⟩ := hA
    have tz : Tight G 14 z := by
      unfold Tight
      exact ⟨by rw [dR z, ez]; norm_num, by rw [rho z, ez, lz]; norm_num⟩
    have l2 : ∀ v, eX G v = 0 → ar G z v = 1 → 2 ≤ lX G v := by
      intro v ev av
      have c := tight_C G 14 1 3 hc14 hh14 z v (tz.row G 14 red blue) tz.1
      have nb := nbD_le G red blue z v
      have dv : dl G 14 v = 1 := by rw [dl, dR v, ev]; norm_num
      rw [cardN, dv, av, rho v, ev] at c
      rw [rho v, ev] at nb
      norm_num at c
      linarith
    have lower : ∑ u, (1 - eX G u) * (1 + ar G z u) ≤ ∑ u, (1 - eX G u) * lX G u := by
      apply sum_le_sum
      intro u _
      rcases e01 u with e | e
      · rw [e]
        rcases ar_zero_or_one G z u with a | a
        · rw [a]; linarith [l1 u]
        · rw [a]; linarith [l2 u e a]
      · rw [e]; simp
    have s45 : ∑ u, (1 - eX G u) * (1 + ar G z u) = 45 := by
      have e : ∀ u, (1 - eX G u) * (1 + ar G z u) = (1 - eX G u) + ar G z u - ar G z u * eX G u := by
        intro u; ring
      rw [sum_congr rfl (fun u _ => e u), sum_sub_distrib, sum_add_distrib, card0]
      change 32 + degR G z - lX G z = 45
      rw [dR z, ez, lz]
      norm_num
    have upper : ∑ w, eX G w * (degR G w - lX G w) ≤ 39 := by
      have t : ∀ w, eX G w * (degR G w - lX G w) ≤ 13 * eX G w := by
        intro w
        rcases e01 w with e | e
        · rw [e]; simp
        · rw [e, dR w, e]; linarith [l1 w]
      calc _ ≤ ∑ w, 13 * eX G w := sum_le_sum (fun w _ => t w)
        _ = 39 := by rw [← mul_sum, hE]; norm_num
    linarith
  · push Not at hA
    have lX2 : ∀ x, eX G x = 1 → lX G x ≤ 2 := by
      intro x ex
      have t : ∀ w, ar G x w * eX G w ≤ eX G w - (if w = x then eX G x else 0) := by
        intro w
        by_cases h : w = x
        · subst h; simp [ar_self]
        · simp only [h, ite_false, sub_zero]
          have := ar_le_one G x w
          have := ar_nonneg' G x w
          rcases e01 w with e | e <;> rw [e] <;> linarith
      have s : lX G x ≤ ∑ w, eX G w - eX G x :=
        calc lX G x = ∑ w, ar G x w * eX G w := rfl
          _ ≤ ∑ w, (eX G w - (if w = x then eX G x else 0)) := sum_le_sum (fun w _ => t w)
          _ = ∑ w, eX G w - eX G x := by simp [sum_sub_distrib]
      rw [hE, ex] at s
      linarith
    have lo : ∀ u, 1 + eX G u ≤ lX G u := by
      intro u
      rcases e01 u with e | e
      · rw [e]; linarith [l1 u]
      · rw [e]; have h1 := l1 u; have h2 := hA u e; omega
    have up : ∀ w, eX G w = 0 → lX G w ≤ 1 := by
      intro w ew
      have sw : ∑ u, ar G w u * lX G u = ∑ x, eX G x * cRR G w x := by
        simp only [lX, cRR, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro u _
        rw [ar_symm G u x]
        ring
      have ub : ∑ x, eX G x * cRR G w x ≤ ∑ x, eX G x * (7 - 3 * ar G w x) := by
        apply sum_le_sum
        intro x _
        rcases e01 x with e | e
        · rw [e]; simp
        · have ne : w ≠ x := fun h => by subst h; linarith
          have tn := tdef_nonneg G red blue w x
          rw [e]
          by_cases adj : G.Adj w x
          · have c1 := (counts_red G ne adj).1
            have a1 : ar G w x = 1 := by simp [ar, adj]
            linarith [CR_eq]
          · have c1 := (counts_blue G ne adj).1
            have c2 := (counts_blue G ne adj).2.1
            have a0 : ar G w x = 0 := by simp [ar, adj]
            have d1 := dR w
            have d2 := dR x
            linarith [CB_eq, cardN]
      have ev : ∑ x, eX G x * (7 - 3 * ar G w x) = 21 - 3 * lX G w := by
        have e : ∀ x, eX G x * (7 - 3 * ar G w x) = 7 * eX G x - 3 * (ar G w x * eX G x) := by
          intro x; ring
        rw [sum_congr rfl (fun x _ => e x), sum_sub_distrib, ← mul_sum, ← mul_sum, hE]
        simp only [lX]
        ring
      have lb : ∑ u, ar G w u * (1 + eX G u) ≤ ∑ u, ar G w u * lX G u :=
        sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (lo u) (ar_nonneg' G w u))
      have lv : ∑ u, ar G w u * (1 + eX G u) = degR G w + lX G w := by
        simp only [mul_add, mul_one, sum_add_distrib, degR, lX]
      rw [dR w, ew] at lv
      linarith
    have eqY : ∀ u, (1 - eX G u) * lX G u = 1 - eX G u := by
      intro u
      rcases e01 u with e | e
      · rw [e]; have := up u e; have := l1 u; linarith
      · rw [e]; ring
    have eqX : ∀ w, eX G w * (degR G w - lX G w) = 12 * eX G w := by
      intro w
      rcases e01 w with e | e
      · rw [e]; ring
      · have h1 := lX2 w e
        have h2 := lo w
        rw [e] at h2
        rw [dR w, e]
        linarith
    rw [sum_congr rfl (fun u _ => eqY u), sum_congr rfl (fun w _ => eqX w), card0, ← mul_sum, hE] at dc
    norm_num at dc

end LeapsInBounds.Proofs.BookRamsey51235
