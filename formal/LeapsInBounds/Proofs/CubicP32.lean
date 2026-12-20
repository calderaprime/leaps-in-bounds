module

public import LeapsInBounds.Proofs.CubicOdd
import Mathlib.Tactic

/-!
# [MPV] Prop 3.2: no vertex lies on a `(2D-1)`-cycle and is a branch vertex of a `Θ_D`

Our proof: the Intersection Lemma at the vertex `u` where the odd cycle leaves the first path of the
`Θ` (see ROADMAP.md). Tools: `turnX`, `turnY` (walks around two paths of a `Θ`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- From `pos A j`, back along `A` to `x`, then along `B` to `pos B (L - j)`. -/
lemma turnX {x : V} {L j : ℕ} {A B : List V} (hA : A ∈ nbw G x L) (hB : B ∈ nbw G x L)
    (hf : firstStep A ≠ firstStep B) (hj1 : 1 ≤ j) (hj : j ≤ L - 1) :
    ∃ W, W ∈ nbw G (pos x A j) L ∧ W.headD (pos x A j) = pos x B (L - j) ∧
      firstStep W = some (pos x A (j - 1)) ∧
      (∀ i, i ≤ j → pos (pos x A j) W i = pos x A (j - i)) ∧
      (∀ i, i ≤ L - j → pos (pos x A j) W (j + i) = pos x B i) := by
  obtain ⟨hR, eR⟩ := prefix_mem_nbw hA (show j ≤ L by omega)
  obtain ⟨hRr, eRr⟩ := reverse_mem_nbw hR
  rw [eR] at hRr eRr
  obtain ⟨hP, eP⟩ := prefix_mem_nbw hB (show L - j ≤ L by omega)
  have fR : firstStep (A.drop (L - j)) = firstStep A := firstStep_prefix hA hj1 (by omega)
  have fP : firstStep (B.drop (L - (L - j))) = firstStep B := firstStep_prefix hB (by omega) (by omega)
  have lR := length_of_mem_nbw hR
  have lP := length_of_mem_nbw hP
  rw [← eRr] at hP
  obtain ⟨hW, eW, -⟩ := append_mem_nbw hRr hP (by
    intro t ht
    rw [getLast?_dropLast_eq_firstStep (by omega), fP] at ht
    rw [reverse_tail_head? (by omega), fR]
    intro e; apply hf; rw [← e, ht])
  rw [show j + (L - j) = L by omega] at hW
  have fW : firstStep ((B.drop (L - (L - j))).dropLast ++ (A.drop (L - j)).reverse) =
      some (pos x A (j - 1)) := by
    rw [firstStep_append (by rw [List.length_reverse]; omega),
      firstStep_reverse (by omega)]
    have := pred_end (show A.drop (L - j) ∈ nbw G x (j - 1 + 1) by rwa [show j - 1 + 1 = j by omega])
    rw [this, pos_prefix hA (show j ≤ L by omega) (by omega)]
  refine ⟨_, hW, by rw [eW, eRr, eP], fW, fun i hi => ?_, fun i hi => ?_⟩
  · rw [pos_append_left hRr hP hi]
    have := pos_reverse hR hi
    rw [eR] at this
    rw [this, pos_prefix hA (show j ≤ L by omega) (by omega)]
  · rw [pos_append_right hRr hP (by omega) (by omega), show j + i - j = i by omega, eRr,
      pos_prefix hB (show L - j ≤ L by omega) hi]

/-- From `pos A j`, forward along `A` to the common end, then back along `B` to `pos B (L - j)`. -/
lemma turnY {x : V} {L j : ℕ} {A B : List V} (hA : A ∈ nbw G x L) (hB : B ∈ nbw G x L)
    (he : A.headD x = B.headD x) (hp : A.tail.head? ≠ B.tail.head?) (hj1 : 1 ≤ j) (hj : j ≤ L - 1) :
    ∃ W, W ∈ nbw G (pos x A j) L ∧ W.headD (pos x A j) = pos x B (L - j) ∧
      firstStep W = some (pos x A (j + 1)) := by
  obtain ⟨hQ0, eQ0, fQ0⟩ := back hA (show j ≤ L by omega)
  obtain ⟨hQ, eQ⟩ := reverse_mem_nbw hQ0
  rw [eQ0] at hQ eQ
  obtain ⟨hP, eP, fP⟩ := back hB (show L - j ≤ L by omega)
  rw [← he, ← eQ] at hP
  have lQ := length_of_mem_nbw hQ0
  have lP := length_of_mem_nbw hP
  obtain ⟨hW, eW, -⟩ := append_mem_nbw hQ hP (by
    intro t ht
    rw [getLast?_dropLast_eq_firstStep (by omega), fP (by omega)] at ht
    rw [reverse_tail_head? (by omega), fQ0 (by omega)]
    intro e; exact hp (e.symm.trans (Option.mem_def.mp ht).symm))
  rw [show L - j + (L - (L - j)) = L by omega] at hW
  rw [← he] at eP
  refine ⟨_, hW, by rw [eW, eQ]; exact eP, ?_⟩
  rw [firstStep_append (by rw [List.length_reverse]; omega), firstStep_reverse (by omega)]
  have := pred_end (show A.reverse.drop j ∈ nbw G (A.headD x) (L - j - 1 + 1) by
    rwa [show L - j - 1 + 1 = L - j by omega])
  rw [this]
  obtain ⟨hr, -⟩ := reverse_mem_nbw hA
  have h1 := pos_prefix hr (show L - j ≤ L by omega) (show L - j - 1 ≤ L - j by omega)
  rw [show L - (L - j) = j by omega] at h1
  rw [h1, pos_reverse hA (show L - j - 1 ≤ L by omega), show L - (L - j - 1) = j + 1 by omega]

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- **[MPV] Prop 3.2, core.** `x` is a branch vertex of a `Θ` (walks `A1, A2, A3`) and lies on an odd
cycle (arcs `Y` along `A1`'s first step, `Z` along `A3`'s). -/
theorem p32core {x : V} {A1 A2 A3 Y Z : List V} (hA1 : A1 ∈ nbw G x D) (hA2 : A2 ∈ nbw G x D)
    (hA3 : A3 ∈ nbw G x D) (e12 : A1.headD x = A2.headD x) (e13 : A1.headD x = A3.headD x)
    (f12 : firstStep A1 ≠ firstStep A2) (f13 : firstStep A1 ≠ firstStep A3)
    (f23 : firstStep A2 ≠ firstStep A3) (o : OddAt G D x Y Z) (fY : firstStep Y = firstStep A1)
    (fZ : firstStep Z = firstStep A3) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have hcub := h.cubic
  set y := A1.headD x with hy
  have lY := o.long hg
  set Yl := (Z.headD x) :: Y with hYl
  have fYl : firstStep Yl = firstStep A1 := by rw [o.firstStep_long hg, fY]
  have pYl : ∀ i, i ≤ D - 1 → pos x Yl i = pos x Y i := fun i hi => pos_cons o.hY hi
  have hz : Z.headD x ≠ y := by
    intro e
    have := hg.eq_of_firstStep_eq x o.hZ hA3 (by omega) le_rfl (by rw [e, e13]) (by rw [fZ])
    exact ne_of_length_ne o.hZ hA3 (by omega) this
  have hex : ∃ i, i ≤ D ∧ pos x Yl i ≠ pos x A1 i :=
    ⟨D, le_rfl, by rw [pos_length lY, pos_length hA1]; exact hz⟩
  set k := Nat.find hex with hk
  obtain ⟨hkD, hkne⟩ := Nat.find_spec hex
  have hmin : ∀ i, i < k → pos x Yl i = pos x A1 i := by
    intro i hi; have := Nat.find_min hex hi; by_contra hc; exact this ⟨by omega, hc⟩
  have hk2 : 2 ≤ k := by
    by_contra hc
    rcases (show k = 0 ∨ k = 1 by omega) with e | e
    · rw [← hk, e, pos_zero lY, pos_zero hA1] at hkne; exact hkne rfl
    · apply hkne; rw [← hk, e]
      apply Option.some.inj
      rw [← firstStep_pos_one lY (by omega), ← firstStep_pos_one hA1 (by omega), fYl]
  have pa : ∀ (W : List V) (L : ℕ), W ∈ nbw G x L → 1 ≤ L → firstStep W = some (pos x W 1) :=
    fun W L hW hL => firstStep_pos_one hW hL
  have a23 : pos x A2 1 ≠ pos x A3 1 := by
    intro e; apply f23; rw [pa A2 D hA2 (by omega), pa A3 D hA3 (by omega), e]
  have a13 : pos x A1 1 ≠ pos x A3 1 := by
    intro e; apply f13; rw [pa A1 D hA1 (by omega), pa A3 D hA3 (by omega), e]
  have pZ1 : pos x Z 1 = pos x A3 1 := Option.some.inj (by
    rw [← pa Z (D - 1) o.hZ (by omega), ← pa A3 D hA3 (by omega), fZ])
  rcases (show k = D ∨ k ≤ D - 1 by omega) with hkD' | hkD'
  · -- the odd cycle follows `A1` up to `c = pos A1 (D - 1)`: a `Θ'` at `c`
    have hc : Y.headD x = pos x A1 (D - 1) := by
      rw [← pos_length o.hY, ← pYl (D - 1) le_rfl, hmin (D - 1) (by omega)]
    -- `I`: the odd cycle onwards to `a3`
    obtain ⟨hI, eI, fI⟩ := back (o.symm.long hg) (show 1 ≤ D by omega)
    have fI' := fI (by omega)
    rw [List.tail_cons, head?_of_mem_nbw o.hZ] at fI'
    simp only [List.headD_cons] at hI eI
    rw [hc] at hI eI fI'
    rw [pos_cons o.hZ (by omega), pZ1] at eI
    -- `J`: back along `A1` to `x`, then `a3`
    obtain ⟨hJ0, eJ0⟩ := prefix_mem_nbw hA1 (show D - 1 ≤ D by omega)
    obtain ⟨hJr, eJr⟩ := reverse_mem_nbw hJ0
    rw [eJ0] at hJr eJr
    have fJ0 : firstStep (A1.drop (D - (D - 1))) = firstStep A1 := firstStep_prefix hA1 (by omega) (by omega)
    have ax3 : G.Adj x (pos x A3 1) := by
      have := adj_pos hA3 (show 0 < D by omega); rwa [pos_zero hA3] at this
    have hJ : pos x A3 1 :: (A1.drop (D - (D - 1))).reverse ∈ nbw G (pos x A1 (D - 1)) (D - 1 + 1) :=
      step_cons hJr (by rw [eJr]; exact ax3) (by
        rw [reverse_tail_head? (by rw [length_of_mem_nbw hJ0]; omega), fJ0, pa A1 D hA1 (by omega)]
        intro v hv e; rw [Option.mem_def, Option.some.injEq] at hv; exact a13 (by rw [hv, e]))
    rw [show D - 1 + 1 = D by omega] at hJ
    -- `K`: on to `y`, then back along `A3` to `a3`
    obtain ⟨hK0, eK0, fK0⟩ := back hA3 (show 1 ≤ D by omega)
    rw [← e13] at hK0 eK0
    have acy : G.Adj (pos x A1 (D - 1)) y := by
      have := adj_pos hA1 (show D - 1 < D by omega)
      rwa [show D - 1 + 1 = D by omega, pos_length hA1] at this
    have p31 : A3.tail.head? ≠ A1.tail.head? :=
      hg.pred_ne x hA3 hA1 le_rfl le_rfl e13.symm (fun e => f13 (by rw [e]))
    obtain ⟨K, hK, eK, fK, -⟩ := pre acy hK0 (fun _ => by
      rw [fK0 (by omega), ← pred_end (show A1 ∈ nbw G x (D - 1 + 1) by
        rwa [show D - 1 + 1 = D by omega])]; exact p31)
    rw [show D - 1 + 1 = D by omega] at hK
    -- three different first steps
    have fJ : firstStep (pos x A3 1 :: (A1.drop (D - (D - 1))).reverse) = some (pos x A1 (D - 2)) := by
      rw [firstStep_cons hJr (by omega), firstStep_reverse (by rw [length_of_mem_nbw hJ0]; omega),
        pred_end (show A1.drop (D - (D - 1)) ∈ nbw G x (D - 2 + 1) by
          rwa [show D - 2 + 1 = D - 1 by omega]), pos_prefix hA1 (show D - 1 ≤ D by omega) (by omega)]
    have dzb : Z.headD x ≠ pos x A1 (D - 2) := by
      rw [← hmin (D - 2) (by omega), pYl (D - 2) (by omega)]; exact o.symm.end_ne_pred hg
    have dby : pos x A1 (D - 2) ≠ y := by
      have := Gir.pos_pred_ne_succ hA1 (show 1 ≤ D - 1 by omega) (by omega)
      rwa [show D - 1 - 1 = D - 2 by omega, show D - 1 + 1 = D by omega, pos_length hA1] at this
    exact h.no_theta hI hJ hK eI rfl (by rw [eK, eK0])
      (by rw [fI', fJ]; exact fun e => dzb (Option.some.inj e))
      (by rw [fI', fK]; exact fun e => hz (Option.some.inj e))
      (by rw [fJ, fK]; exact fun e => dby (Option.some.inj e))
  -- the main case: the odd cycle leaves `A1` at `u = pos A1 j`, `j = k - 1 ≤ D - 2`
  set j := k - 1 with hj
  have hj1 : 1 ≤ j := by omega
  have hjD : j ≤ D - 2 := by omega
  set u := pos x A1 j with hu
  set u1 := pos x Yl (j + 1) with hu1
  have hYj : pos x Y j = u := by rw [← pYl j (by omega), hmin j (by omega)]
  -- the odd cycle at `u`
  obtain ⟨F, B, oC, pF, fB, pB, pB1⟩ := o.symm.shiftN hg j hj1 (by omega)
  rw [hYj] at oC pF pB pB1
  have fF : firstStep F = some u1 := by
    rw [firstStep_pos_one oC.hY (by omega), pF 1 (by omega), ← pYl (j + 1) (by omega)]
  have pBj1 : pos u B (j + 1) = pos x A3 1 := by rw [pB1 hjD, pZ1]
  -- the two even cycles of the `Θ` at `u`
  have pp12 : A1.tail.head? ≠ A2.tail.head? :=
    hg.pred_ne x hA1 hA2 le_rfl le_rfl e12 (fun e => f12 (by rw [e]))
  have pp13 : A1.tail.head? ≠ A3.tail.head? :=
    hg.pred_ne x hA1 hA3 le_rfl le_rfl e13 (fun e => f13 (by rw [e]))
  obtain ⟨Ab, hAb, eAb, fAb, -, pAb⟩ := turnX hA1 hA2 f12 hj1 (by omega)
  obtain ⟨Af, hAf, eAf, fAf⟩ := turnY hA1 hA2 e12 pp12 hj1 (by omega)
  obtain ⟨Ab3, hAb3, eAb3, fAb3, -, pAb3⟩ := turnX hA1 hA3 f13 hj1 (by omega)
  obtain ⟨Af3, hAf3, eAf3, fAf3⟩ := turnY hA1 hA3 e13 pp13 hj1 (by omega)
  set ub := pos x A1 (j - 1) with hub
  set uf := pos x A1 (j + 1) with huf
  have dbf : ub ≠ uf := Gir.pos_pred_ne_succ hA1 hj1 (by omega)
  have d1f : u1 ≠ uf := by
    have := hkne; rwa [← hk, show k = j + 1 by omega] at this
  have d1b : u1 ≠ ub := by
    rw [hub, ← hmin (j - 1) (by omega)]
    exact fun e => Gir.pos_pred_ne_succ lY hj1 (by omega) e.symm
  have pa2 : pos u Ab (j + 1) = pos x A2 1 := pAb 1 (by omega)
  have pa3 : pos u Ab3 (j + 1) = pos x A3 1 := pAb3 1 (by omega)
  have E2 : EvenAt G D u Ab Af := ⟨hAb, hAf, by rw [eAb, eAf], by
    rw [fAb, fAf]; exact fun e => dbf (Option.some.inj e)⟩
  have E3 : EvenAt G D u Ab3 Af3 := ⟨hAb3, hAf3, by rw [eAb3, eAf3], by
    rw [fAb3, fAf3]; exact fun e => dbf (Option.some.inj e)⟩
  have dvw : pos x A2 (D - j) ≠ pos x A3 (D - j) := by
    intro e
    obtain ⟨h2, e2⟩ := prefix_mem_nbw hA2 (show D - j ≤ D by omega)
    obtain ⟨h3, e3⟩ := prefix_mem_nbw hA3 (show D - j ≤ D by omega)
    have := hg.unique x (mem_nbwLE (D := D - 1) h2 (by omega)) (mem_nbwLE (D := D - 1) h3 (by omega))
      (by rw [e2, e3, e])
    apply f23
    rw [← firstStep_prefix hA2 (show 1 ≤ D - j by omega) (by omega), this,
      firstStep_prefix hA3 (show 1 ≤ D - j by omega) (by omega)]
  -- `u` is saturated
  have lC := oC.long hg
  have lC' := oC.symm.long hg
  have hs := h.satBy_of_2222 u oC.adj.ne (h.even_odd_end E2 oC).symm (h.even_odd_end E3 oC).symm
    (h.even_odd_end E2 oC.symm).symm (h.even_odd_end E3 oC.symm).symm (by rw [eAb, eAb3]; exact dvw)
    (mem_nbwLE oC.hY (by omega)) (mem_nbwLE lC' le_rfl) rfl rfl (ne_of_length_ne oC.hY lC' (by omega))
    (mem_nbwLE lC le_rfl) (mem_nbwLE oC.hZ (by omega)) rfl rfl (ne_of_length_ne lC oC.hZ (by omega))
    (mem_nbwLE hAb le_rfl) (mem_nbwLE hAf le_rfl) rfl E2.he.symm (fun e => E2.fne (by rw [e]))
    (mem_nbwLE hAb3 le_rfl) (mem_nbwLE hAf3 le_rfl) rfl E3.he.symm (fun e => E3.fne (by rw [e]))
  -- the first steps of the known walks
  have fC' : firstStep ((F.headD u) :: B) = some ub := by
    rw [oC.symm.firstStep_long hg, fB, ← pYl (j - 1) (by omega), hmin (j - 1) (by omega)]
  have fB' : firstStep B = some ub := by
    rw [fB, ← pYl (j - 1) (by omega), hmin (j - 1) (by omega)]
  have fC2 : firstStep ((B.headD u) :: F) = some u1 := by rw [oC.firstStep_long hg, fF]
  have pC' : pos u ((F.headD u) :: B) (j + 1) = pos x A3 1 := by rw [pos_cons oC.hZ (by omega), pBj1]
  -- every known pair has a `ub`-walk; the only `ub`-walk with `a2` at position `j + 1` is `Ab`
  have K_ub : ∀ P Q, ((P, Q) ∈ [(F, (F.headD u) :: B), ((B.headD u) :: F, B), (Ab, Af), (Ab3, Af3)] ∨
      (Q, P) ∈ [(F, (F.headD u) :: B), ((B.headD u) :: F, B), (Ab, Af), (Ab3, Af3)]) →
      (firstStep P = some ub ∨ firstStep Q = some ub) ∧
      (firstStep Q = some ub → pos u Q (j + 1) = pos x A2 1 → Q = Ab ∧ P = Af) := by
    intro P Q hK
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;>
      subst a <;> subst b
    · exact ⟨Or.inr fC', fun _ e => absurd (e.symm.trans pC') a23⟩
    · exact ⟨Or.inr fB', fun _ e => absurd (e.symm.trans pBj1) a23⟩
    · exact ⟨Or.inl fAb, fun e => absurd (e.symm.trans fAf) (fun e' => dbf (Option.some.inj e'))⟩
    · exact ⟨Or.inl fAb3, fun e => absurd (e.symm.trans fAf3) (fun e' => dbf (Option.some.inj e'))⟩
    · exact ⟨Or.inl fC', fun e => absurd (e.symm.trans fF) (fun e' => d1b (Option.some.inj e').symm)⟩
    · exact ⟨Or.inl fB', fun e => absurd (e.symm.trans fC2) (fun e' => d1b (Option.some.inj e').symm)⟩
    · exact ⟨Or.inr fAb, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨Or.inr fAb3, fun _ e => absurd (e.symm.trans pa3) a23⟩
  have pairK : ∀ (P Q : List V) (j₁ j₂ : ℕ), P ∈ nbw G u j₁ → Q ∈ nbw G u j₂ → j₁ ≤ D → j₂ ≤ D →
      P.headD u = Q.headD u → firstStep P ≠ firstStep Q →
      ((P, Q) ∈ [(F, (F.headD u) :: B), ((B.headD u) :: F, B), (Ab, Af), (Ab3, Af3)] ∨
      (Q, P) ∈ [(F, (F.headD u) :: B), ((B.headD u) :: F, B), (Ab, Af), (Ab3, Af3)]) :=
    fun P Q j₁ j₂ hP hQ h1 h2 he hf => hs P Q (mem_nbwLE hP h1) (mem_nbwLE hQ h2) he (fun e => hf (by rw [e]))
  have nub1 : some u1 ≠ some ub := fun e => d1b (Option.some.inj e)
  have nubf : some uf ≠ some ub := fun e => dbf (Option.some.inj e).symm
  -- a pair along `u1` and `uf` is not known
  have no1f : ∀ (P Q : List V) (j₁ j₂ : ℕ), P ∈ nbw G u j₁ → Q ∈ nbw G u j₂ → j₁ ≤ D → j₂ ≤ D →
      P.headD u = Q.headD u → firstStep P = some u1 → firstStep Q = some uf → False := by
    intro P Q j₁ j₂ hP hQ h1 h2 he fP fQ
    rcases (K_ub P Q (pairK P Q j₁ j₂ hP hQ h1 h2 he (by
      rw [fP, fQ]; exact fun e => d1f (Option.some.inj e)))).1 with e | e
    · rw [fP] at e; exact nub1 e
    · rw [fQ] at e; exact nubf e
  -- a pair along `u1` whose `ub`-walk has `a2` at position `j + 1` is `(Af, Ab)`
  have onlyAb : ∀ (P Q : List V) (j₁ j₂ : ℕ), P ∈ nbw G u j₁ → Q ∈ nbw G u j₂ → j₁ ≤ D → j₂ ≤ D →
      P.headD u = Q.headD u → firstStep P = some u1 → firstStep Q = some ub →
      pos u Q (j + 1) = pos x A2 1 → Q = Ab ∧ P = Af := by
    intro P Q j₁ j₂ hP hQ h1 h2 he fP fQ pQ
    exact (K_ub P Q (pairK P Q j₁ j₂ hP hQ h1 h2 he (by rw [fP, fQ]; exact nub1))).2 fQ pQ
  have au1 : G.Adj u u1 := by
    have := adj_pos lY (show j < D by omega); rwa [hmin j (by omega)] at this
  have noθ : ∀ j' W, W ∈ nbw G u j' → j' ≤ D → W.headD u = Ab.headD u → firstStep W ≠ some u1 := by
    intro j' W hW hj' eW fW
    obtain ⟨-, hWAf⟩ := onlyAb W Ab j' D hW hAb hj' le_rfl eW fW fAb pa2
    rw [hWAf, fAf] at fW; exact d1f (Option.some.inj fW).symm
  obtain ⟨hAb', eAb'⟩ := prefix_mem_nbw hAb (show D - 1 ≤ D by omega)
  obtain ⟨hAf', eAf'⟩ := prefix_mem_nbw hAf (show D - 1 ≤ D by omega)
  have fAb' : firstStep (Ab.drop (D - (D - 1))) = some ub := by
    rw [firstStep_prefix hAb (by omega) (by omega), fAb]
  have fAf' : firstStep (Af.drop (D - (D - 1))) = some uf := by
    rw [firstStep_prefix hAf (by omega) (by omega), fAf]
  have pAb' : pos u (Ab.drop (D - (D - 1))) (j + 1) = pos x A2 1 := by
    rw [pos_prefix hAb (show D - 1 ≤ D by omega) (by omega), pa2]
  rcases h.frame.intersection hAb hAf rfl E2.he.symm E2.fne au1 (by rw [fAb]; exact nub1.symm)
      (by rw [fAf]; exact fun e => d1f (Option.some.inj e).symm) noθ with
    ⟨W, hW, fW, eW | eW⟩ | ⟨W, hW, fW, ⟨aW, nβ, nW2⟩ | ⟨aW, nβ, nW2⟩⟩ |
      ⟨U, U', hU, hU', eU, fUU, fU, fU'⟩
  · obtain ⟨hQ, -⟩ := onlyAb W _ D (D - 1) hW hAb' le_rfl (by omega) (by rw [eW, eAb']) fW fAb' pAb'
    exact ne_of_length_ne hAb' hAb (by omega) hQ
  · exact no1f W _ D (D - 1) hW hAf' le_rfl (by omega) (by rw [eW, eAf']) fW fAf'
  · have hQ : W.headD u :: Ab.drop (D - (D - 1)) ∈ nbw G u (D - 1 + 1) :=
      step_cons hAb' (by rw [eAb']; exact aW.symm) (by
        rw [pred_prefix hAb (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
        intro v hv e; rw [Option.mem_def, Option.some.injEq] at hv; exact nW2 (by rw [e, hv]))
    rw [show D - 1 + 1 = D by omega] at hQ
    obtain ⟨hQAb, -⟩ := onlyAb W _ D D hW hQ le_rfl le_rfl rfl fW
      (by rw [firstStep_cons hAb' (by omega), fAb'])
      (by rw [pos_cons hAb' (by omega), pAb'])
    apply nβ
    have := congrArg (fun l => List.headD l u) hQAb
    simpa using this
  · have hQ : W.headD u :: Af.drop (D - (D - 1)) ∈ nbw G u (D - 1 + 1) :=
      step_cons hAf' (by rw [eAf']; exact aW.symm) (by
        rw [pred_prefix hAf (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
        intro v hv e; rw [Option.mem_def, Option.some.injEq] at hv; exact nW2 (by rw [e, hv]))
    rw [show D - 1 + 1 = D by omega] at hQ
    exact no1f W _ D D hW hQ le_rfl le_rfl rfl fW (by rw [firstStep_cons hAf' (by omega), fAf'])
  · -- (iii): `u1` would lie on two odd cycles
    obtain ⟨hU'', eU''⟩ := prefix_mem_nbw hU' (show D - 1 ≤ D by omega)
    have fU'' : firstStep (U'.drop (D - (D - 1))) = firstStep U' :=
      firstStep_prefix hU' (by omega) (by omega)
    have On : OddAt G D u1 U (U'.drop (D - (D - 1))) := ⟨hU, hU'', by rw [fU'']; exact fUU, by
      rw [eU, eU'', ← pos_length hU']
      have := adj_pos hU' (show D - 1 < D by omega); rw [show D - 1 + 1 = D by omega] at this
      exact this.symm⟩
    obtain ⟨oC1, -, -, fZc, -, -, -⟩ := oC.symm.shift hg
    have p1 : pos u F 1 = u1 := Option.some.inj (by rw [← firstStep_pos_one oC.hY (by omega), fF])
    rw [p1] at oC1 fZc
    exact h.two_odd On oC1 (fun hh => fU' (by rw [← fU'', hh.2, fZc]))
      (fun hh => fU (by rw [hh.1, fZc]))

/-- **[MPV] Prop 3.2.** No vertex is a branch vertex of a `Θ_D` and lies on a `(2D-1)`-cycle. -/
theorem no_odd_theta {x : V} {A1 A2 A3 Y Z : List V} (hA1 : A1 ∈ nbw G x D) (hA2 : A2 ∈ nbw G x D)
    (hA3 : A3 ∈ nbw G x D) (e12 : A1.headD x = A2.headD x) (e13 : A1.headD x = A3.headD x)
    (f12 : firstStep A1 ≠ firstStep A2) (f13 : firstStep A1 ≠ firstStep A3)
    (f23 : firstStep A2 ≠ firstStep A3) (o : OddAt G D x Y Z) : False := by
  have hg := h.gir
  have hD := h.five_le
  have e23 : A2.headD x = A3.headD x := e12.symm.trans e13
  -- the first steps of the arcs are among those of `A1, A2, A3`
  have dir : ∀ (W : List V), W ∈ nbw G x (D - 1) →
      firstStep W = firstStep A1 ∨ firstStep W = firstStep A2 ∨ firstStep W = firstStep A3 := by
    intro W hW
    obtain ⟨c, fc, hc⟩ := firstStep_adj (show W ∈ nbw G x (D - 2 + 1) by rwa [show D - 2 + 1 = D - 1 by omega])
    obtain ⟨a1, f1, h1⟩ := firstStep_adj (show A1 ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega])
    obtain ⟨a2, f2, h2⟩ := firstStep_adj (show A2 ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega])
    obtain ⟨a3, f3, h3⟩ := firstStep_adj (show A3 ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega])
    rcases hg.eq_of_adj_of_three h1 h2 h3 (fun e => f12 (by rw [f1, f2, e])) (fun e => f13 (by rw [f1, f3, e]))
      (fun e => f23 (by rw [f2, f3, e])) hc with e | e | e
    · exact Or.inl (by rw [fc, f1, e])
    · exact Or.inr (Or.inl (by rw [fc, f2, e]))
    · exact Or.inr (Or.inr (by rw [fc, f3, e]))
  have fne := o.fne
  rcases dir Y o.hY with y1 | y1 | y1 <;> rcases dir Z o.hZ with z1 | z1 | z1
  · exact fne (y1.trans z1.symm)
  · exact h.p32core hA1 hA3 hA2 e13 e12 f13 f12 (Ne.symm f23) o y1 z1
  · exact h.p32core hA1 hA2 hA3 e12 e13 f12 f13 f23 o y1 z1
  · exact h.p32core hA2 hA3 hA1 e23 e12.symm f23 (Ne.symm f12) (Ne.symm f13) o y1 z1
  · exact fne (y1.trans z1.symm)
  · exact h.p32core hA2 hA1 hA3 e12.symm e23 (Ne.symm f12) f23 f13 o y1 z1
  · exact h.p32core hA3 hA2 hA1 e23.symm e13.symm (Ne.symm f23) (Ne.symm f13) (Ne.symm f12) o y1 z1
  · exact h.p32core hA3 hA1 hA2 e13.symm e23.symm (Ne.symm f13) (Ne.symm f23) f12 o y1 z1
  · exact fne (y1.trans z1.symm)

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
