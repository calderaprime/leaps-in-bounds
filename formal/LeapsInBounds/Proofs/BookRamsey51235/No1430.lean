module

public import LeapsInBounds.Proofs.BookRamsey51235.No1432

/-!
# R(B_5, B_12) <= 35: the histogram `14^5 15^30`

Let `X` be the five vertices of degree `14`, `e_u = [u ∈ X]` and `l_u = |N(u) ∩ X|`.

* The row identity at the reference degree `15` (`sigma = -5`) gives `rho_u = 2 l_u - 3 - e_u`, so `l_u ≥ 2`.
* Double counting the red edges between `X` and its complement gives `∑_{u ∉ X} l_u = ∑_{x ∈ X} (14 - l_x)`. The left
  side is at least `60`.
* If some `z ∈ X` has `l_z = 2`, then `z` is tight at the reference degree `14`, and the tight-vertex identity (C)
  gives `l_v ≥ 3` for its `12` neighbours `v ∉ X`. So the left side is at least `72`, but the right side is at most
  `60`.
* Otherwise every `x ∈ X` has `l_x ≥ 3`, and the right side is at most `55`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

/-- No graph of the cell has the histogram `14^5 15^30`. -/
theorem no_14_5_15_30 : NoHist vals [0, 0, 0, 0, 0, 5, 30, 0, 0, 0, 0, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have hd : ∀ u, G.degree u = 14 ∨ G.degree u = 15 := by
    intro u
    have pos : ∀ i < vals.length, G.degree u = vals.getD i 0 →
        0 < [0, 0, 0, 0, 0, 5, 30, 0, 0, 0, 0, 0, 0, 0].getD i 0 := by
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
  have hE : ∑ u, eX G u = 5 := by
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
  have rho : ∀ u, rhoAct G u = -3 - eX G u + 2 * lX G u := by
    intro u
    have h := rho_row G 15 2 4 hc15 hh15 u
    have hs : sgm G 15 = -5 := by simp only [sgm, dlE, sum_neg_distrib, hE]
    have hn : nbS G 15 u = -lX G u := by simp only [nbS, dlE, mul_neg, sum_neg_distrib, lX]
    have e2 : eX G u ^ 2 = eX G u := by rcases e01 u with e | e <;> rw [e] <;> norm_num
    rw [cardN, hs, hn, dlE u, neg_sq, e2] at h
    linarith
  have l2 : ∀ u, 2 ≤ lX G u := by
    intro u
    have h := rhoAct_nonneg G red blue u
    rw [rho u] at h
    rcases e01 u with e | e <;> rw [e] at h <;> omega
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
  have card0 : ∑ u, (1 - eX G u) = 30 := by
    rw [sum_sub_distrib, hE, sum_const, card_univ, nsmul_eq_mul, mul_one, cardN]
    norm_num
  by_cases hA : ∃ z, eX G z = 1 ∧ lX G z = 2
  · obtain ⟨z, ez, lz⟩ := hA
    have tz : Tight G 14 z := by
      unfold Tight
      exact ⟨by rw [dR z, ez]; norm_num, by rw [rho z, ez, lz]; norm_num⟩
    have l3 : ∀ v, eX G v = 0 → ar G z v = 1 → 3 ≤ lX G v := by
      intro v ev av
      have c := tight_C G 14 1 3 hc14 hh14 z v (tz.row G 14 red blue) tz.1
      have nb := nbD_le G red blue z v
      have dv : dl G 14 v = 1 := by rw [dl, dR v, ev]; norm_num
      rw [cardN, dv, av, rho v, ev] at c
      rw [rho v, ev] at nb
      norm_num at c
      linarith
    have lower : ∑ u, (1 - eX G u) * (2 + ar G z u) ≤ ∑ u, (1 - eX G u) * lX G u := by
      apply sum_le_sum
      intro u _
      rcases e01 u with e | e
      · rw [e]
        rcases ar_zero_or_one G z u with a | a
        · rw [a]; linarith [l2 u]
        · rw [a]; linarith [l3 u e a]
      · rw [e]; simp
    have s72 : ∑ u, (1 - eX G u) * (2 + ar G z u) = 72 := by
      have e : ∀ u, (1 - eX G u) * (2 + ar G z u) = 2 * (1 - eX G u) + ar G z u - ar G z u * eX G u := by
        intro u; ring
      rw [sum_congr rfl (fun u _ => e u), sum_sub_distrib, sum_add_distrib, ← mul_sum, card0]
      change 2 * 30 + degR G z - lX G z = 72
      rw [dR z, ez, lz]
      norm_num
    have upper : ∑ w, eX G w * (degR G w - lX G w) ≤ 60 := by
      have t : ∀ w, eX G w * (degR G w - lX G w) ≤ 12 * eX G w := by
        intro w
        rcases e01 w with e | e
        · rw [e]; simp
        · rw [e, dR w, e]; linarith [l2 w]
      calc _ ≤ ∑ w, 12 * eX G w := sum_le_sum (fun w _ => t w)
        _ = 60 := by rw [← mul_sum, hE]; norm_num
    linarith
  · push Not at hA
    have lower : ∑ u, (1 - eX G u) * 2 ≤ ∑ u, (1 - eX G u) * lX G u := by
      apply sum_le_sum
      intro u _
      rcases e01 u with e | e
      · rw [e]; linarith [l2 u]
      · rw [e]; simp
    have upper : ∑ w, eX G w * (degR G w - lX G w) ≤ 55 := by
      have t : ∀ w, eX G w * (degR G w - lX G w) ≤ 11 * eX G w := by
        intro w
        rcases e01 w with e | e
        · rw [e]; simp
        · have h1 := l2 w
          have h2 := hA w e
          have h3 : 3 ≤ lX G w := by omega
          rw [e, dR w, e]; linarith
      calc _ ≤ ∑ w, 11 * eX G w := sum_le_sum (fun w _ => t w)
        _ = 55 := by rw [← mul_sum, hE]; norm_num
    rw [← sum_mul, card0] at lower
    linarith

end LeapsInBounds.Proofs.BookRamsey51235
