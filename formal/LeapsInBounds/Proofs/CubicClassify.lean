module

public import LeapsInBounds.Proofs.CubicP32
import Mathlib.Tactic

/-!
# A vertex on a `(2D-1)`-cycle: the classification ([MPV] type (iii))

`Def4.classify`: if `x` lies on a `(2D-1)`-cycle `C`, the other two units of the budget at `x` are two
`2D`-cycles (two even pairs with different ends), and these four pairs saturate `x`. The other
possibilities are excluded by `no_theta` (a third walk to an end of `C`, or a `Θ'`), `no_odd_theta`
(a `Θ_D`) and `two_odd` (a second odd pair).

Also `oddAt_of_pair` (walks of lengths `D - 1` and `D` with a common end give an `OddAt`) and
`of_mem_nbwLE`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma of_mem_nbwLE {x : V} {D : ℕ} {l : List V} (h : l ∈ nbwLE G x D) :
    ∃ j, j ≤ D ∧ l ∈ nbw G x j := by
  unfold nbwLE at h
  simp only [mem_biUnion, mem_range] at h
  obtain ⟨j, hj, hl⟩ := h
  exact ⟨j, by omega, hl⟩

/-- Walks of lengths `D - 1` and `D` with a common end and different first steps: an odd cycle. -/
theorem oddAt_of_pair {D : ℕ} (hg : Gir G D) {x : V} {P Q : List V} (hP : P ∈ nbw G x (D - 1))
    (hQ : Q ∈ nbw G x D) (he : P.headD x = Q.headD x) (hf : firstStep P ≠ firstStep Q) :
    OddAt G D x P (Q.drop 1) ∧ (Q.drop 1).headD x = pos x Q (D - 1) ∧
      firstStep (Q.drop 1) = firstStep Q := by
  have hD := hg.four_le
  obtain ⟨hQ', eQ'⟩ := prefix_mem_nbw hQ (show D - 1 ≤ D by omega)
  have fQ' : firstStep (Q.drop (D - (D - 1))) = firstStep Q :=
    firstStep_prefix hQ (by omega) (by omega)
  rw [show D - (D - 1) = 1 by omega] at hQ' eQ' fQ'
  refine ⟨⟨hP, hQ', by rw [fQ']; exact hf, ?_⟩, eQ', fQ'⟩
  rw [he, eQ', ← pos_length hQ]
  have := adj_pos hQ (show D - 1 < D by omega)
  rw [show D - 1 + 1 = D by omega] at this
  exact this.symm

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- **Classification at a vertex of an odd cycle.** -/
theorem classify {x : V} {Y Z : List V} (o : OddAt G D x Y Z) :
    ∃ A1 B1 A2 B2, EvenAt G D x A1 B1 ∧ EvenAt G D x A2 B2 ∧ A1.headD x ≠ A2.headD x ∧
      A1.headD x ≠ Y.headD x ∧ A1.headD x ≠ Z.headD x ∧ A2.headD x ≠ Y.headD x ∧
      A2.headD x ≠ Z.headD x ∧
      SatBy G D x [(Y, (Y.headD x) :: Z), ((Z.headD x) :: Y, Z), (A1, B1), (A2, B2)] := by
  classical
  have hg := h.gir
  have hD := h.five_le
  set y := Y.headD x with hy
  set z := Z.headD x with hz
  have fib : ∀ {w l}, l ∈ (nbwLE G x D).filter (fun l => l.headD x = w) →
      ∃ j, j ≤ D ∧ l ∈ nbw G x j ∧ l.headD x = w := by
    intro w l hl
    obtain ⟨hl1, hl2⟩ := mem_filter.mp hl
    obtain ⟨j, hj, hlj⟩ := of_mem_nbwLE hl1
    exact ⟨j, hj, hlj, hl2⟩
  -- the walks of a repeat have lengths `D - 1` or `D`, not both `D - 1`
  have len : ∀ {P Q : List V} {j₁ j₂ : ℕ}, P ∈ nbw G x j₁ → Q ∈ nbw G x j₂ → j₁ ≤ D → j₂ ≤ D →
      P.headD x = Q.headD x → P ≠ Q →
      (j₁ = D - 1 ∨ j₁ = D) ∧ (j₂ = D - 1 ∨ j₂ = D) ∧ ¬ (j₁ = D - 1 ∧ j₂ = D - 1) := by
    intro P Q j₁ j₂ hP hQ h1 h2 he hne
    obtain ⟨-, -, hs⟩ := hg.repeat_lengths x hP hQ h1 h2 he hne
    refine ⟨by omega, by omega, fun ⟨e1, e2⟩ => hne ?_⟩
    rw [e1] at hP; rw [e2] at hQ
    exact hg.unique x (mem_nbwLE hP le_rfl) (mem_nbwLE hQ le_rfl) he
  -- an odd pair with an end other than `y, z` is impossible
  have noodd : ∀ {P Q : List V}, P ∈ nbw G x (D - 1) → Q ∈ nbw G x D → P.headD x = Q.headD x →
      firstStep P ≠ firstStep Q → P.headD x ≠ y → P.headD x ≠ z → False := by
    intro P Q hP hQ he hf hwy hwz
    obtain ⟨o', -, -⟩ := oddAt_of_pair hg hP hQ he hf
    exact h.two_odd o o' (fun hh => hwy (by rw [← hh.1])) (fun hh => hwz (by rw [← hh.2]))
  -- so a repeat away from `y, z` is an even pair
  have even : ∀ {P Q : List V} {j₁ j₂ : ℕ}, P ∈ nbw G x j₁ → Q ∈ nbw G x j₂ → j₁ ≤ D → j₂ ≤ D →
      P.headD x = Q.headD x → P ≠ Q → P.headD x ≠ y → P.headD x ≠ z → EvenAt G D x P Q := by
    intro P Q j₁ j₂ hP hQ h1 h2 he hne hwy hwz
    obtain ⟨l1, l2, l12⟩ := len hP hQ h1 h2 he hne
    have hf := hg.firstStep_ne x hP hQ h1 h2 he hne
    rcases l1 with e1 | e1 <;> rcases l2 with e2 | e2
    · exact absurd ⟨e1, e2⟩ l12
    · rw [e1] at hP; rw [e2] at hQ; exact (noodd hP hQ he hf hwy hwz).elim
    · rw [e1] at hP; rw [e2] at hQ
      exact (noodd hQ hP he.symm (Ne.symm hf) (by rw [← he]; exact hwy)
        (by rw [← he]; exact hwz)).elim
    · rw [e1] at hP; rw [e2] at hQ; exact ⟨hP, hQ, he, hf⟩
  -- no vertex is reached three times
  have notriple : ∀ w, mult (G := G) x D w ≤ 2 := by
    intro w
    by_contra hw
    push Not at hw
    unfold mult at hw
    obtain ⟨P, hP, Q, hQ, R, hR, nPQ, nPR, nQR⟩ := Finset.two_lt_card.mp hw
    obtain ⟨j1, h1, hP1, eP⟩ := fib hP
    obtain ⟨j2, h2, hQ1, eQ⟩ := fib hQ
    obtain ⟨j3, h3, hR1, eR⟩ := fib hR
    have fPQ := hg.firstStep_ne x hP1 hQ1 h1 h2 (eP.trans eQ.symm) nPQ
    have fPR := hg.firstStep_ne x hP1 hR1 h1 h3 (eP.trans eR.symm) nPR
    have fQR := hg.firstStep_ne x hQ1 hR1 h2 h3 (eQ.trans eR.symm) nQR
    obtain ⟨a1, a2, a12⟩ := len hP1 hQ1 h1 h2 (eP.trans eQ.symm) nPQ
    obtain ⟨-, a3, a13⟩ := len hP1 hR1 h1 h3 (eP.trans eR.symm) nPR
    obtain ⟨-, -, a23⟩ := len hQ1 hR1 h2 h3 (eQ.trans eR.symm) nQR
    rcases a1 with e1 | e1 <;> rcases a2 with e2 | e2 <;> rcases a3 with e3 | e3
    · exact a12 ⟨e1, e2⟩
    · exact a12 ⟨e1, e2⟩
    · exact a13 ⟨e1, e3⟩
    · rw [e1] at hP1; rw [e2] at hQ1; rw [e3] at hR1
      exact h.no_theta hP1 hQ1 hR1 eP eQ eR fPQ fPR fQR
    · exact a23 ⟨e2, e3⟩
    · rw [e1] at hP1; rw [e2] at hQ1; rw [e3] at hR1
      exact h.no_theta hQ1 hP1 hR1 eQ eP eR (Ne.symm fPQ) fQR fPR
    · rw [e1] at hP1; rw [e2] at hQ1; rw [e3] at hR1
      exact h.no_theta hR1 hP1 hQ1 eR eP eQ (Ne.symm fPR) (Ne.symm fQR) fPQ
    · rw [e1] at hP1; rw [e2] at hQ1; rw [e3] at hR1
      exact h.no_odd_theta hP1 hQ1 hR1 (eP.trans eQ.symm) (eP.trans eR.symm) fPQ fPR fQR o
  -- at least four vertices are reached twice
  have cnt : (4 : ℤ) ≤ #(univ.filter (fun w => 2 ≤ mult (G := G) x D w)) := by
    rw [← h.budget_eq x, card_filter]
    push_cast
    apply sum_le_sum
    intro w _
    have := notriple w
    split_ifs with hw <;> omega
  have cnt' : 4 ≤ #(univ.filter (fun w => 2 ≤ mult (G := G) x D w)) := by exact_mod_cast cnt
  have e1 := pred_card_le_card_erase (s := univ.filter (fun w => 2 ≤ mult (G := G) x D w)) (a := y)
  have e2 := pred_card_le_card_erase
    (s := (univ.filter (fun w => 2 ≤ mult (G := G) x D w)).erase y) (a := z)
  obtain ⟨w1, hw1, w2, hw2, d12⟩ := one_lt_card.mp (show 1 < #(((univ.filter
    (fun w => 2 ≤ mult (G := G) x D w)).erase y).erase z) by omega)
  simp only [mem_erase, mem_filter, mem_univ, true_and] at hw1 hw2
  -- the two walks to `w1` and to `w2`
  have two : ∀ w, 2 ≤ mult (G := G) x D w → w ≠ y → w ≠ z → ∃ P Q, EvenAt G D x P Q ∧ P.headD x = w := by
    intro w hw hwy hwz
    unfold mult at hw
    obtain ⟨P, hP, Q, hQ, nPQ⟩ := one_lt_card.mp
      (show 1 < #((nbwLE G x D).filter (fun l => l.headD x = w)) by omega)
    obtain ⟨j1, h1, hP1, eP⟩ := fib hP
    obtain ⟨j2, h2, hQ1, eQ⟩ := fib hQ
    exact ⟨P, Q, even hP1 hQ1 h1 h2 (eP.trans eQ.symm) nPQ (by rw [eP]; exact hwy)
      (by rw [eP]; exact hwz), eP⟩
  obtain ⟨P1, Q1, ev1, eP1⟩ := two w1 hw1.2.2 hw1.2.1 hw1.1
  obtain ⟨P2, Q2, ev2, eP2⟩ := two w2 hw2.2.2 hw2.2.1 hw2.1
  have hs := h.satBy_of_2222 x o.adj.ne (show y ≠ w1 from fun e => hw1.2.1 e.symm)
    (show y ≠ w2 from fun e => hw2.2.1 e.symm) (show z ≠ w1 from fun e => hw1.1 e.symm)
    (show z ≠ w2 from fun e => hw2.1 e.symm) d12
    (mem_nbwLE o.hY (by omega)) (mem_nbwLE (o.symm.long hg) le_rfl) rfl rfl
    (ne_of_length_ne o.hY (o.symm.long hg) (by omega))
    (mem_nbwLE (o.long hg) le_rfl) (mem_nbwLE o.hZ (by omega)) rfl rfl
    (ne_of_length_ne (o.long hg) o.hZ (by omega))
    (mem_nbwLE ev1.hA le_rfl) (mem_nbwLE ev1.hB le_rfl) eP1 (ev1.he.symm.trans eP1)
    (fun e => ev1.fne (by rw [e]))
    (mem_nbwLE ev2.hA le_rfl) (mem_nbwLE ev2.hB le_rfl) eP2 (ev2.he.symm.trans eP2)
    (fun e => ev2.fne (by rw [e]))
  exact ⟨P1, Q1, P2, Q2, ev1, ev2, by rw [eP1, eP2]; exact d12, by rw [eP1]; exact hw1.2.1,
    by rw [eP1]; exact hw1.1, by rw [eP2]; exact hw2.2.1, by rw [eP2]; exact hw2.1, hs⟩

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
