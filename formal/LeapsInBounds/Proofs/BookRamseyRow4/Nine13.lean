module

public import LeapsInBounds.Proofs.BookRamseyRow4.Two13

@[expose] public section

/-!
# `(4,13)@34`: the constraints on `(j, P)`

`j = J2/2` zero-page edges and `P` rows of red deficit 1 satisfy `j ≤ 8`, `P ≥ 15` for `j ≤ 5` and `P ≥ 18` for
`j ≥ 6`: by the marked-edge count for `j ≤ 2`; otherwise the zero-page endpoints lie in one ten-set (`one_set`) or in two
(`two_set`), never in three (`no_three`), and a ten-set holds 2, 4, 6 or 10 of them (`card_E_even`, `not_eight`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C13

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 34 → Fin 34 → ℤ}

section

variable (h : Avoiding 3 (13 - 1) A)
include h

/-- The endpoints of a ten-set: 2, 4, 6 or 10 of them. -/
theorem E_W_cases {a b : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) :
    (Eset A ∩ Ws A a b).card = 2 ∨ (Eset A ∩ Ws A a b).card = 4 ∨ (Eset A ∩ Ws A a b).card = 6 ∨
      (Eset A ∩ Ws A a b).card = 10 := by
  have ev := card_E_even h hab cab
  have n8 := not_eight h hab cab
  have le : (Eset A ∩ Ws A a b).card ≤ 10 := by
    have := card_le_card (inter_subset_right (s₁ := Eset A) (s₂ := Ws A a b)); rw [card_W h hab cab] at this
    exact this
  have pos : 0 < (Eset A ∩ Ws A a b).card := by
    apply card_pos.mpr; refine ⟨a, ?_⟩
    simp only [Eset, mem_inter, mem_filter, mem_univ, true_and]
    exact ⟨⟨b, hab, cab⟩, (mem_W h hab cab).mpr (Or.inl rfl)⟩
  obtain ⟨k, hk⟩ := ev
  omega

/-- The constraints on `(j, P)`. -/
theorem nine : J2 A / 2 ≤ 8 ∧ (J2 A / 2 ≤ 5 → 15 ≤ Pc A) ∧ (6 ≤ J2 A / 2 → 18 ≤ Pc A) := by
  have e8 := eight h
  have p3 := P_dvd h
  have pj := PJ_le h
  have jev := J2_even h
  obtain ⟨q, hq⟩ := p3
  by_cases hJ : J2 A = 0
  · rw [hJ] at e8 ⊢
    refine ⟨by norm_num, fun _ => by omega, fun c => by omega⟩
  -- a first zero-page edge
  obtain ⟨a, ha⟩ : ∃ a, isZPv A a := by
    by_contra hno
    apply hJ; unfold J2
    rw [card_eq_zero, filter_eq_empty_iff]; intro x _ hx; exact hno ⟨x, hx⟩
  obtain ⟨hab, cab⟩ := partner_spec h ha
  set b := partner A a
  by_cases hall1 : ∀ e, isZPv A e → e ∈ Ws A a b
  · -- one ten-set
    have hJ1 : J2 A = (Eset A ∩ Ws A a b).card := by
      have : Eset A ∩ Ws A a b = Eset A := inter_eq_left.mpr (fun e he => hall1 e (by simpa [Eset] using he))
      rw [this]; rfl
    have cs := E_W_cases h hab cab
    rw [← hJ1] at cs
    rcases cs with c | c | c | c
    · rw [c] at e8 ⊢; refine ⟨by norm_num, fun _ => by omega, fun c => by omega⟩
    · rw [c] at e8 ⊢; refine ⟨by norm_num, fun _ => by omega, fun c => by omega⟩
    · have os := one_set h hab cab hall1 6 (by norm_num) (fun w hw hr => by
        have := out_bound h hab cab hall1 hw hr
        rw [← hJ1, c] at this
        obtain ⟨k, hk⟩ := pcS_even h univ w
        push_cast at this; omega)
      rw [c] at os ⊢; push_cast at os
      refine ⟨by norm_num, fun _ => by omega, fun c => by omega⟩
    · have os := one_set h hab cab hall1 4 (by norm_num) (fun w hw hr => by
        have := out_bound h hab cab hall1 hw hr
        rw [← hJ1, c] at this
        obtain ⟨k, hk⟩ := pcS_even h univ w
        push_cast at this; omega)
      rw [c] at os ⊢; push_cast at os
      refine ⟨by norm_num, fun _ => by omega, fun c => by omega⟩
  · -- a second ten-set
    push Not at hall1
    obtain ⟨c, hc, hcW⟩ := hall1
    obtain ⟨hcd, ccd⟩ := partner_spec h hc
    set d := partner A c
    have hdW : d ∉ Ws A a b := by
      intro hd
      exact hcW (straddle h hab cab (by rw [h.symm]; exact hcd) (by rw [common_comm h]; exact ccd) hd)
    have dj : Disjoint (Ws A a b) (Ws A c d) := (outside h hab cab hcd ccd hcW hdW).symm
    have hall : ∀ e, isZPv A e → e ∈ Ws A a b ∨ e ∈ Ws A c d := by
      intro e he
      by_contra hn; push Not at hn
      obtain ⟨hef, cef⟩ := partner_spec h he
      have f1 : partner A e ∉ Ws A a b := fun hf =>
        hn.1 (straddle h hab cab (by rw [h.symm]; exact hef) (by rw [common_comm h]; exact cef) hf)
      have f2 : partner A e ∉ Ws A c d := fun hf =>
        hn.2 (straddle h hcd ccd (by rw [h.symm]; exact hef) (by rw [common_comm h]; exact cef) hf)
      exact no_three h hab cab hcd ccd hef cef dj (outside h hab cab hef cef hn.1 f1).symm
        (outside h hcd ccd hef cef hn.2 f2).symm
    have ts := two_set h hab cab hcd ccd dj hall
    set pR := (((Rs A a b c d).filter (fun x => redDef 13 A x = 1)).card : ℤ)
    -- J2 and P split over the two ten-sets and R
    have hJ2 : J2 A = (Eset A ∩ Ws A a b).card + (Eset A ∩ Ws A c d).card := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right dj)), ← inter_union_distrib_left]
      have : Eset A ∩ (Ws A a b ∪ Ws A c d) = Eset A := by
        apply inter_eq_left.mpr; intro e he
        have := hall e (by simpa [Eset] using he); simpa using this
      rw [this]; rfl
    have hP : (Pc A : ℤ) = ((Ws A a b \ Eset A).card : ℤ) + ((Ws A c d \ Eset A).card : ℤ) + pR := by
      unfold Pc
      rw [← W_P h hab cab, ← W_P h hcd ccd]
      have : univ.filter (fun v => redDef 13 A v = 1) = (Ws A a b).filter (fun w => redDef 13 A w = 1) ∪
          (Ws A c d).filter (fun w => redDef 13 A w = 1) ∪ (Rs A a b c d).filter (fun x => redDef 13 A x = 1) := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_union, Rs, mem_sdiff]; tauto
      rw [this, card_union_of_disjoint, card_union_of_disjoint]
      · push_cast; ring
      · exact disjoint_filter_filter dj
      · rw [disjoint_left]; intro v h1 h2
        simp only [mem_union, mem_filter, Rs, mem_sdiff, mem_univ, true_and] at h1 h2
        rcases h1 with h1 | h1
        · exact h2.1 (Or.inl h1.1)
        · exact h2.1 (Or.inr h1.1)
    have c1 := card_sdiff_add_card_inter (Ws A a b) (Eset A)
    have c2 := card_sdiff_add_card_inter (Ws A c d) (Eset A)
    rw [card_W h hab cab, inter_comm] at c1
    rw [card_W h hcd ccd, inter_comm] at c2
    have k1 := E_W_cases h hab cab
    have k2 := E_W_cases h hcd ccd
    refine ⟨by omega, fun _ => by omega, fun _ => by omega⟩

end

end LeapsInBounds.Proofs.BookRamseyRow4.C13
