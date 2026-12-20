module

public import LeapsInBounds.Proofs.CubicShift
import Mathlib.Tactic

/-!
# [MPV] Lemma 3.2: two `(2D-1)`-cycles do not share a path of length at most `D - 3`

Configuration `L32 G D x Y Zq E Fr`: `x` lies on two `(2D-1)`-cycles `C1` (arcs `Y` via `u`, `Zq` via
`q`) and `C2` (arcs `E` via `u`, `Fr` via `r`), `q ≠ r`, and the arcs `Y`, `E` along the common
direction `u` differ at position `D - 2` (the common path has length at most `D - 3`).
See ROADMAP.md ("Lemma 3.2, FINAL PLAN") for the proof outline.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The configuration of [MPV] Lemma 3.2 at `x`. -/
structure L32 (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (x : V) (Y Zq E Fr : List V) : Prop where
  o1 : OddAt G D x Y Zq
  o2 : OddAt G D x E Fr
  fu : firstStep Y = firstStep E
  fqr : firstStep Zq ≠ firstStep Fr
  dv : pos x Y (D - 2) ≠ pos x E (D - 2)

/-! ### Generic facts -/

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- An even and an odd cycle through `x` never have a common end (it would be a `Θ'`). -/
theorem even_odd_end {x : V} {A B Y Z : List V} (e : EvenAt G D x A B) (o : OddAt G D x Y Z) :
    A.headD x ≠ Y.headD x := by
  have hg := h.gir
  have hD := h.five_le
  intro he
  have fYA : firstStep Y ≠ firstStep A := fun hf =>
    ne_of_length_ne o.hY e.hA (by omega) (hg.eq_of_firstStep_eq x o.hY e.hA (by omega) le_rfl he.symm hf)
  have fYB : firstStep Y ≠ firstStep B := fun hf =>
    ne_of_length_ne o.hY e.hB (by omega)
      (hg.eq_of_firstStep_eq x o.hY e.hB (by omega) le_rfl (by rw [← he, e.he]) hf)
  exact h.no_theta o.hY e.hA e.hB rfl he (by rw [← e.he, he]) fYA fYB e.fne

/-- Two odd cycles through `x` with a common end (at the ends of `Y` and `Y'`) are the same. -/
theorem odd_pair_unique {x : V} {Y Z Y' Z' : List V} (o : OddAt G D x Y Z) (o' : OddAt G D x Y' Z')
    (he : Y.headD x = Y'.headD x) : Y = Y' ∧ Z = Z' := by
  have hg := h.gir
  have hD := h.five_le
  have hYY := hg.unique x (mem_nbwLE o.hY le_rfl) (mem_nbwLE o'.hY le_rfl) he
  subst hYY
  have l := o.symm.long hg
  have l' := o'.symm.long hg
  by_cases hL : (Y.headD x) :: Z = (Y.headD x) :: Z'
  · exact ⟨rfl, (List.cons.inj hL).2⟩
  · exfalso
    have hf := hg.firstStep_ne x l l' le_rfl le_rfl rfl hL
    rw [o.symm.firstStep_long hg, o'.symm.firstStep_long hg] at hf
    exact h.no_theta o.hY l l' rfl rfl rfl (by rw [o.symm.firstStep_long hg]; exact o.fne)
      (by rw [o'.symm.firstStep_long hg]; exact o'.fne) (by rwa [o.symm.firstStep_long hg,
        o'.symm.firstStep_long hg])

/-- **Case 2 of [MPV] Lemma 3.2, at `x3`.** `x3` is saturated by an odd cycle (arcs `Ys` along `σ'`,
`Zs` along `r`, with `x` at position `2` of `Zs`) and two even cycles (`S1, R1` along `σ, r`; `S2, R2`
along `σ', r`), whose `r`-arcs pass `x4 ≠ x` at position `2` and differ at position `4`. -/
theorem x3_case2 {x3 r σ σ' x x4 : V} {Ys Zs S1 R1 S2 R2 : List V}
    (oC : OddAt G D x3 Ys Zs) (fZs : firstStep Zs = some r) (fYs : firstStep Ys = some σ')
    (pZs2 : pos x3 Zs 2 = x)
    (e1 : EvenAt G D x3 S1 R1) (fS1 : firstStep S1 = some σ) (fR1 : firstStep R1 = some r)
    (e2 : EvenAt G D x3 S2 R2) (fS2 : firstStep S2 = some σ') (fR2 : firstStep R2 = some r)
    (pR1 : pos x3 R1 2 = x4) (pR2 : pos x3 R2 2 = x4) (dx : x ≠ x4)
    (p4 : pos x3 R1 4 ≠ pos x3 R2 4) (dσσ' : σ ≠ σ') (dσr : σ ≠ r) (dσ'r : σ' ≠ r)
    (hs : SatBy G D x3 [(Ys, (Ys.headD x3) :: Zs), ((Zs.headD x3) :: Ys, Zs), (S1, R1), (S2, R2)]) :
    False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have fl := oC.firstStep_long hg
  have fl' := oC.symm.firstStep_long hg
  have lC := oC.long hg
  have lC' := oC.symm.long hg
  -- every known pair has an `r`-walk; the `r`-walks are `ys :: Zs`, `Zs`, `R1`, `R2`
  have known : ∀ P Q, ((P, Q) ∈ [(Ys, (Ys.headD x3) :: Zs), ((Zs.headD x3) :: Ys, Zs), (S1, R1), (S2, R2)] ∨
      (Q, P) ∈ [(Ys, (Ys.headD x3) :: Zs), ((Zs.headD x3) :: Ys, Zs), (S1, R1), (S2, R2)]) →
      (firstStep P = some r ∨ firstStep Q = some r) ∧
      (firstStep Q = some r → Q = (Ys.headD x3) :: Zs ∨ Q = Zs ∨ Q = R1 ∨ Q = R2) := by
    intro P Q hK
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨e1', e2'⟩ | ⟨e1', e2'⟩ | ⟨e1', e2'⟩ | ⟨e1', e2'⟩) |
      (⟨e1', e2'⟩ | ⟨e1', e2'⟩ | ⟨e1', e2'⟩ | ⟨e1', e2'⟩) <;> subst e1' <;> subst e2'
    · exact ⟨Or.inr (by rw [fl', fZs]), fun _ => Or.inl rfl⟩
    · exact ⟨Or.inr fZs, fun _ => Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr fR1, fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨Or.inr fR2, fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨Or.inl (by rw [fl', fZs]), fun e => absurd (e.symm.trans fYs) (by simpa using dσ'r.symm)⟩
    · exact ⟨Or.inl fZs, fun e => absurd (e.symm.trans (by rw [fl, fYs])) (by simpa using dσ'r.symm)⟩
    · exact ⟨Or.inl fR1, fun e => absurd (e.symm.trans fS1) (by simpa using dσr.symm)⟩
    · exact ⟨Or.inl fR2, fun e => absurd (e.symm.trans fS2) (by simpa using dσ'r.symm)⟩
  have pairOf : ∀ j₁ j₂ P Q, P ∈ nbw G x3 j₁ → Q ∈ nbw G x3 j₂ → j₁ ≤ D → j₂ ≤ D →
      P.headD x3 = Q.headD x3 → firstStep P ≠ firstStep Q →
      ((P, Q) ∈ [(Ys, (Ys.headD x3) :: Zs), ((Zs.headD x3) :: Ys, Zs), (S1, R1), (S2, R2)] ∨
      (Q, P) ∈ [(Ys, (Ys.headD x3) :: Zs), ((Zs.headD x3) :: Ys, Zs), (S1, R1), (S2, R2)]) :=
    fun j₁ j₂ P Q hP hQ h1 h2 he hf =>
      hs P Q (mem_nbwLE hP h1) (mem_nbwLE hQ h2) he (fun e => hf (by rw [e]))
  -- a pair along `σ'` and `σ` is not known
  have noσ : ∀ j₁ j₂ P Q, P ∈ nbw G x3 j₁ → Q ∈ nbw G x3 j₂ → j₁ ≤ D → j₂ ≤ D →
      P.headD x3 = Q.headD x3 → firstStep P = some σ' → firstStep Q = some σ → False := by
    intro j₁ j₂ P Q hP hQ h1 h2 he fP fQ
    rcases (known P Q (pairOf j₁ j₂ P Q hP hQ h1 h2 he (by rw [fP, fQ]; simpa using dσσ'.symm))).1
      with e | e
    · rw [fP] at e; exact dσ'r (Option.some.inj e)
    · rw [fQ] at e; exact dσr (Option.some.inj e)
  -- a pair along `σ'` and `r` has a known `r`-walk
  have rwalk : ∀ j₁ j₂ P Q, P ∈ nbw G x3 j₁ → Q ∈ nbw G x3 j₂ → j₁ ≤ D → j₂ ≤ D →
      P.headD x3 = Q.headD x3 → firstStep P = some σ' → firstStep Q = some r →
      Q = (Ys.headD x3) :: Zs ∨ Q = Zs ∨ Q = R1 ∨ Q = R2 := by
    intro j₁ j₂ P Q hP hQ h1 h2 he fP fQ
    exact (known P Q (pairOf j₁ j₂ P Q hP hQ h1 h2 he (by rw [fP, fQ]; simpa using dσ'r))).2 fQ
  have hσ' : G.Adj x3 σ' := by
    obtain ⟨c, fc, hc⟩ := firstStep_adj (show S2 ∈ nbw G x3 (D - 1 + 1) by
      rw [show D - 1 + 1 = D by omega]; exact e2.hA)
    rw [fS2, Option.some.injEq] at fc; rwa [← fc] at hc
  have nS1 : firstStep S1 ≠ some σ' := by rw [fS1]; simpa using dσσ'
  have nR1 : firstStep R1 ≠ some σ' := by rw [fR1]; simpa using dσ'r.symm
  have noθ : ∀ j W, W ∈ nbw G x3 j → j ≤ D → W.headD x3 = R1.headD x3 → firstStep W ≠ some σ' := by
    intro j W hW hj he fW
    exact noσ j D W S1 hW e1.hA hj le_rfl (by rw [he, e1.he]) fW fS1
  obtain ⟨hS1', eS1'⟩ := prefix_mem_nbw e1.hA (show D - 1 ≤ D by omega)
  obtain ⟨hR1', eR1'⟩ := prefix_mem_nbw e1.hB (show D - 1 ≤ D by omega)
  have fS1' : firstStep (S1.drop (D - (D - 1))) = some σ := by
    rw [firstStep_prefix e1.hA (by omega) (by omega), fS1]
  have fR1' : firstStep (R1.drop (D - (D - 1))) = some r := by
    rw [firstStep_prefix e1.hB (by omega) (by omega), fR1]
  have pR1' : ∀ i, i ≤ D - 1 → pos x3 (R1.drop (D - (D - 1))) i = pos x3 R1 i :=
    fun i hi => pos_prefix e1.hB (by omega) hi
  rcases h.frame.intersection e1.hA e1.hB e1.he rfl e1.fne hσ' nS1 nR1 noθ with
    ⟨W, hW, fW, eW | eW⟩ | ⟨W, hW, fW, ⟨aW, nβ, nW2⟩ | ⟨aW, nβ, nW2⟩⟩ |
      ⟨U, U', hU, hU', eU, fUU, fU, fU'⟩
  · exact noσ D (D - 1) W _ hW hS1' le_rfl (by omega) (by rw [eW, eS1']) fW fS1'
  · rcases rwalk D (D - 1) W _ hW hR1' le_rfl (by omega) (by rw [eW, eR1']) fW fR1' with
      e | e | e | e
    · exact ne_of_length_ne hR1' lC' (by omega) e
    · apply dx; rw [← pZs2, ← e, pR1' 2 (by omega), pR1]
    · exact ne_of_length_ne hR1' e1.hB (by omega) e
    · exact ne_of_length_ne hR1' e2.hB (by omega) e
  · -- `γ` next to the vertex before the end of `S1`
    have hQ : W.headD x3 :: S1.drop (D - (D - 1)) ∈ nbw G x3 (D - 1 + 1) :=
      step_cons hS1' (by rw [eS1']; exact aW.symm) (by
        rw [pred_prefix e1.hA (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
        simpa using nW2)
    rw [show D - 1 + 1 = D by omega] at hQ
    exact noσ D D W _ hW hQ le_rfl le_rfl rfl fW (by rw [firstStep_cons hS1' (by omega), fS1'])
  · have hQ : W.headD x3 :: R1.drop (D - (D - 1)) ∈ nbw G x3 (D - 1 + 1) :=
      step_cons hR1' (by rw [eR1']; exact aW.symm) (by
        rw [pred_prefix e1.hB (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
        simpa using nW2)
    rw [show D - 1 + 1 = D by omega] at hQ
    have pQ : ∀ i, i ≤ D - 1 → pos x3 (W.headD x3 :: R1.drop (D - (D - 1))) i = pos x3 R1 i :=
      fun i hi => by rw [pos_cons hR1' hi, pR1' i hi]
    rcases rwalk D D W _ hW hQ le_rfl le_rfl rfl fW (by rw [firstStep_cons hR1' (by omega), fR1']) with
      e | e | e | e
    · apply dx
      have := congrArg (fun l => pos x3 l 2) e
      rw [pQ 2 (by omega), pR1, pos_cons oC.hZ (by omega), pZs2] at this
      exact this.symm
    · exact ne_of_length_ne hQ oC.hZ (by omega) e
    · apply nβ
      have := congrArg (fun l => List.headD l x3) e
      simpa using this
    · apply p4
      have := congrArg (fun l => pos x3 l 4) e
      rw [pQ 4 (by omega)] at this
      exact this
  · -- (iii): an odd cycle through `σ'` avoiding `x3`
    have hU1 : U' ∈ nbw G σ' (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    obtain ⟨hU'', eU''⟩ := prefix_mem_nbw hU' (show D - 1 ≤ D by omega)
    have fU'' : firstStep (U'.drop (D - (D - 1))) = firstStep U' :=
      firstStep_prefix hU' (by omega) (by omega)
    have On : OddAt G D σ' U (U'.drop (D - (D - 1))) := ⟨hU, hU'', by rw [fU'']; exact fUU, by
      rw [eU, eU'', ← pos_length hU']
      have := adj_pos hU' (show D - 1 < D by omega); rw [show D - 1 + 1 = D by omega] at this
      exact this.symm⟩
    have nU'' : firstStep (U'.drop (D - (D - 1))) ≠ some x3 := by rw [fU'']; exact fU'
    -- the odd cycle `C2`, seen from `σ'`
    obtain ⟨oC', -, -, fZc, fYc, pZc, -⟩ := oC.symm.shift hg
    have p1 : pos x3 Ys 1 = σ' := by
      have := firstStep_pos_one oC.hY (by omega); rw [fYs] at this; exact (Option.some.inj this).symm
    rw [p1] at oC' fZc pZc
    have hYs2 : pos x3 Ys 2 ≠ x3 := by
      have hYs : Ys ∈ nbw G x3 (D - 3 + 2) := by rw [show D - 3 + 2 = D - 1 by omega]; exact oC.hY
      have := firstStep_dropLast_ne hYs
      rw [firstStep_dropLast_eq hYs] at this
      exact fun e => this (by rw [e])
    -- the even cycle `D2`, seen from `σ'`
    obtain ⟨eE, -, fBε, -, pBε, -⟩ := e2.symm.shift hg
    have p1' : pos x3 S2 1 = σ' := by
      have := firstStep_pos_one e2.hA (by omega); rw [fS2] at this; exact (Option.some.inj this).symm
    rw [p1'] at eE fBε pBε
    -- the two odd cycles through `σ'` have four different ends
    have d1 : U.headD σ' ≠ ((Zs.headD x3) :: Ys.dropLast).headD σ' := by
      intro e; obtain ⟨-, hz⟩ := h.odd_pair_unique On oC' e
      exact nU'' (by rw [hz, fZc])
    have d2 : U.headD σ' ≠ ((Zs.drop 1).dropLast ++ [x3, σ']).headD σ' := by
      intro e; obtain ⟨hz, -⟩ := h.odd_pair_unique On oC'.symm e
      exact fU (by rw [hz, fZc])
    have d3 : (U'.drop (D - (D - 1))).headD σ' ≠ ((Zs.headD x3) :: Ys.dropLast).headD σ' := by
      intro e; obtain ⟨-, hz⟩ := h.odd_pair_unique On.symm oC' e
      exact fU (by rw [hz, fZc])
    have d4 : (U'.drop (D - (D - 1))).headD σ' ≠ ((Zs.drop 1).dropLast ++ [x3, σ']).headD σ' := by
      intro e; obtain ⟨hz, -⟩ := h.odd_pair_unique On.symm oC'.symm e
      exact nU'' (by rw [hz, fZc])
    have hs' := h.satBy_of_2222 σ' On.adj.ne d1 d2 d3 d4 oC'.adj.ne
      (mem_nbwLE On.hY (by omega)) (mem_nbwLE (On.symm.long hg) le_rfl) rfl rfl
      (ne_of_length_ne On.hY (On.symm.long hg) (by omega))
      (mem_nbwLE (On.long hg) le_rfl) (mem_nbwLE On.hZ (by omega)) rfl rfl
      (ne_of_length_ne (On.long hg) On.hZ (by omega))
      (mem_nbwLE oC'.hY (by omega)) (mem_nbwLE (oC'.symm.long hg) le_rfl) rfl rfl
      (ne_of_length_ne oC'.hY (oC'.symm.long hg) (by omega))
      (mem_nbwLE (oC'.long hg) le_rfl) (mem_nbwLE oC'.hZ (by omega)) rfl rfl
      (ne_of_length_ne (oC'.long hg) oC'.hZ (by omega))
    have hK := hs' _ _ (mem_nbwLE eE.hA le_rfl) (mem_nbwLE eE.hB le_rfl) eE.he
      (fun e => eE.fne (by rw [e]))
    have pB3 : pos σ' ((R2.drop 1).dropLast ++ [x3, σ']) 3 = x4 := by rw [pBε 2 (by omega), pR2]
    have pZ3 : pos σ' ((Zs.drop 1).dropLast ++ [x3, σ']) 3 = x := by rw [pZc 2 (by omega), pZs2]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩) | (⟨b, -⟩ | ⟨b, -⟩ | ⟨b, -⟩ | ⟨b, -⟩)
    · rw [b, On.symm.firstStep_long hg] at fBε; exact nU'' fBε
    · rw [b] at fBε; exact nU'' fBε
    · rw [b, pos_cons oC'.hZ (by omega), pZ3] at pB3; exact dx pB3
    · rw [b, pZ3] at pB3; exact dx pB3
    · rw [b] at fBε; exact fU fBε
    · rw [b, On.firstStep_long hg] at fBε; exact fU fBε
    · rw [b, fYc] at fBε; exact hYs2 (Option.some.inj fBε)
    · rw [b, oC'.firstStep_long hg, fYc] at fBε; exact hYs2 (Option.some.inj fBε)

end Def4

/-- Two walks of length `D` from `a` ending at adjacent vertices differ at position `2`. -/
theorem _root_.LeapsInBounds.Proofs.CubicGirth.Gir.diverge2 {D : ℕ} (hg : Gir G D) {a b b' : V}
    {W W' : List V} (hW : W ∈ nbw G a D) (hW' : W' ∈ nbw G a D) (eW : W.headD a = b)
    (eW' : W'.headD a = b') (hbb : G.Adj b b') (hp : W'.tail.head? ≠ some b) :
    pos a W 2 ≠ pos a W' 2 := by
  have hD := hg.four_le
  intro hv
  obtain ⟨hr, -⟩ := reverse_mem_nbw hW
  obtain ⟨hr', -⟩ := reverse_mem_nbw hW'
  rw [eW] at hr; rw [eW'] at hr'
  obtain ⟨hp1, ep1⟩ := prefix_mem_nbw hr (show D - 2 ≤ D by omega)
  obtain ⟨hp2, ep2⟩ := prefix_mem_nbw hr' (show D - 2 ≤ D by omega)
  have q1 := pos_reverse hW (show D - 2 ≤ D by omega)
  have q2 := pos_reverse hW' (show D - 2 ≤ D by omega)
  rw [eW, show D - (D - 2) = 2 by omega] at q1
  rw [eW', show D - (D - 2) = 2 by omega] at q2
  have f2 : firstStep (W'.reverse.drop (D - (D - 2))) ≠ some b := by
    rw [firstStep_prefix hr' (by omega) (by omega),
      firstStep_reverse (by rw [length_of_mem_nbw hW']; omega)]
    exact hp
  obtain ⟨hq, eq, -, -⟩ := prepend_step hbb hp2 (fun _ => f2)
  have := hg.unique b (mem_nbwLE (D := D - 1) hp1 (by omega)) (mem_nbwLE (D := D - 1) hq (by omega))
    (by rw [ep1, eq, ep2, q1, q2, hv])
  exact ne_of_length_ne hp1 hq (by omega) this

namespace L32

variable {D : ℕ} {x : V} {Y Zq E Fr : List V} (c : L32 G D x Y Zq E Fr)
include c

/-- The known pairs at `x`. -/
abbrev K (x : V) (Y Zq E Fr : List V) : List (List V × List V) :=
  [(Y, (Y.headD x) :: Zq), ((Zq.headD x) :: Y, Zq), (E, (E.headD x) :: Fr), ((Fr.headD x) :: E, Fr)]

/-- Every known pair has a walk along `u`. -/
theorem K_fs (hg : Gir G D) {A B : List V} (hK : (A, B) ∈ K x Y Zq E Fr) :
    firstStep A = firstStep Y ∨ firstStep B = firstStep Y := by
  simp only [K, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl (c.o1.firstStep_long hg)
  · exact Or.inl c.fu.symm
  · exact Or.inl (by rw [c.o2.firstStep_long hg, c.fu])

theorem sat (h : Def4 G D) : SatBy G D x (K x Y Zq E Fr) := by
  have hg := h.gir
  have hD := h.five_le
  have l1 := c.o1.long hg
  have l1' := c.o1.symm.long hg
  have l2 := c.o2.long hg
  have l2' := c.o2.symm.long hg
  have fl1 := c.o1.firstStep_long hg
  have fl2 := c.o2.firstStep_long hg
  have dye : Y.headD x ≠ E.headD x := by
    intro e
    exact c.dv (by rw [hg.unique x (mem_nbwLE c.o1.hY le_rfl) (mem_nbwLE c.o2.hY le_rfl) e])
  have dyf : Y.headD x ≠ Fr.headD x := by
    intro e
    have := hg.eq_of_firstStep_eq x c.o1.hY l2 (by omega) le_rfl (by rw [e]; rfl) (by rw [fl2, c.fu])
    exact ne_of_length_ne c.o1.hY l2 (by omega) this
  have dze : Zq.headD x ≠ E.headD x := by
    intro e
    have := hg.eq_of_firstStep_eq x l1 c.o2.hY le_rfl (by omega) (by rw [← e]; rfl) (by rw [fl1, c.fu])
    exact ne_of_length_ne l1 c.o2.hY (by omega) this
  have dzf : Zq.headD x ≠ Fr.headD x := by
    intro e
    have := hg.eq_of_firstStep_eq x l1 l2 le_rfl le_rfl (by simp only [List.headD_cons]; exact e) (by rw [fl1, fl2, c.fu])
    exact c.dv (by rw [(List.cons.inj this).2])
  exact h.satBy_of_2222 x c.o1.adj.ne dye dyf dze dzf c.o2.adj.ne
    (mem_nbwLE c.o1.hY (by omega)) (mem_nbwLE l1' le_rfl) rfl rfl (ne_of_length_ne c.o1.hY l1' (by omega))
    (mem_nbwLE l1 le_rfl) (mem_nbwLE c.o1.hZ (by omega)) rfl rfl (ne_of_length_ne l1 c.o1.hZ (by omega))
    (mem_nbwLE c.o2.hY (by omega)) (mem_nbwLE l2' le_rfl) rfl rfl (ne_of_length_ne c.o2.hY l2' (by omega))
    (mem_nbwLE l2 le_rfl) (mem_nbwLE c.o2.hZ (by omega)) rfl rfl (ne_of_length_ne l2 c.o2.hZ (by omega))

/-- **No `{r, q}` cycle at `x`.** -/
theorem noRQ (h : Def4 G D) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂) (hsum : L₁ + L₂ ≤ 2 * D)
    (he : W₁.headD x = W₂.headD x) (f₁ : firstStep W₁ = firstStep Fr) (f₂ : firstStep W₂ = firstStep Zq) :
    False := by
  have hg := h.gir
  have hf : firstStep W₁ ≠ firstStep W₂ := by rw [f₁, f₂]; exact c.fqr.symm
  obtain ⟨U₁, U₂, -, -, hK, fU₁, fU₂, -⟩ := Def4.SatBy.meet h (c.sat h) h₁ h₂ h1 h2 hsum he hf
  have nr : firstStep Fr ≠ firstStep Y := by rw [c.fu]; exact c.o2.fne.symm
  have nq : firstStep Zq ≠ firstStep Y := c.o1.fne.symm
  rcases hK with hK | hK <;> rcases c.K_fs hg hK with e | e
  · exact nr (by rw [← f₁, ← fU₁, e])
  · exact nq (by rw [← f₂, ← fU₂, e])
  · exact nq (by rw [← f₂, ← fU₂, e])
  · exact nr (by rw [← f₁, ← fU₁, e])

/-- **No `{r, u}` cycle at `x` following `Y` up to position `D - 2`.** -/
theorem noRU (h : Def4 G D) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (h1 : 1 ≤ L₁) (hL₁ : L₁ ≤ D + 1) (h2 : D - 2 ≤ L₂)
    (hsum : L₁ + L₂ ≤ 2 * D) (he : W₁.headD x = W₂.headD x) (f₁ : firstStep W₁ = firstStep Fr)
    (f₂ : firstStep W₂ = firstStep Y) (hp : pos x W₂ (D - 2) = pos x Y (D - 2)) : False := by
  have hg := h.gir
  have hD := h.five_le
  have nr : firstStep Fr ≠ firstStep Y := by rw [c.fu]; exact c.o2.fne.symm
  have nq : firstStep Zq ≠ firstStep Y := c.o1.fne.symm
  have hf : firstStep W₁ ≠ firstStep W₂ := by rw [f₁, f₂]; exact nr
  obtain ⟨U₁, U₂, k₁, k₂, hK, fU₁, fU₂, hk₁, hk₂, hk, -, a₂⟩ :=
    Def4.SatBy.meet h (c.sat h) h₁ h₂ h1 (by omega) hsum he hf
  have pU₂ : pos x U₂ (D - 2) = pos x Y (D - 2) := by rw [a₂ _ (by omega) (by omega), hp]
  have fl1 := c.o1.firstStep_long hg
  have fl1' := c.o1.symm.firstStep_long hg
  have fl2 := c.o2.firstStep_long hg
  have fl2' := c.o2.symm.firstStep_long hg
  have pfE : pos x ((Fr.headD x) :: E) (D - 2) = pos x E (D - 2) := pos_cons c.o2.hY (by omega)
  rw [f₁] at fU₁
  rw [f₂] at fU₂
  simp only [K, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
  rcases hK with (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) |
    (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)
  · rw [e1] at fU₁; exact nr fU₁.symm
  · rw [e1, fl1] at fU₁; exact nr fU₁.symm
  · rw [e1, ← c.fu] at fU₁; exact nr fU₁.symm
  · rw [e1, fl2, ← c.fu] at fU₁; exact nr fU₁.symm
  · rw [e2, fl1'] at fU₁; exact c.fqr fU₁
  · rw [e2] at fU₁; exact c.fqr fU₁
  · rw [e1] at pU₂; exact c.dv pU₂.symm
  · rw [e1, pfE] at pU₂; exact c.dv pU₂.symm

/-- `V` (length `LV`) is never met by a walk from `x` along `r` of length at most `D + 1` with total
length at most `2D`. -/
def Excl (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (x : V) (Fr V' : List V) (LV : ℕ) : Prop :=
  ∀ L W, W ∈ nbw G x L → 1 ≤ L → L ≤ D + 1 → firstStep W = firstStep Fr → W.headD x = V'.headD x →
    L + LV ≤ 2 * D → False

theorem exZ (h : Def4 G D) : Excl G D x Fr Zq (D - 1) := fun L W hW h1 _ hf he hs =>
  c.noRQ h hW c.o1.hZ h1 (by have := h.five_le; omega) hs he hf rfl

theorem exY (h : Def4 G D) : Excl G D x Fr Y (D - 1) := fun L W hW h1 hL hf he hs =>
  c.noRU h hW c.o1.hY h1 hL (by omega) hs he hf rfl rfl

theorem exZ1 (h : Def4 G D) : Excl G D x Fr (Zq.drop 1) (D - 2) := by
  have hD := h.five_le
  obtain ⟨hZ', -⟩ := prefix_mem_nbw c.o1.hZ (show D - 2 ≤ D - 1 by omega)
  rw [show D - 1 - (D - 2) = 1 by omega] at hZ'
  have fZ' : firstStep (Zq.drop 1) = firstStep Zq := by
    have := firstStep_prefix c.o1.hZ (show 1 ≤ D - 2 by omega) (show D - 2 ≤ D - 1 by omega)
    rwa [show D - 1 - (D - 2) = 1 by omega] at this
  exact fun L W hW h1 _ hf he hs => c.noRQ h hW hZ' h1 (by omega) hs he hf fZ'

theorem exY1 (h : Def4 G D) : Excl G D x Fr (Y.drop 1) (D - 2) := by
  have hD := h.five_le
  obtain ⟨hY', eY'⟩ := prefix_mem_nbw c.o1.hY (show D - 2 ≤ D - 1 by omega)
  rw [show D - 1 - (D - 2) = 1 by omega] at hY' eY'
  have fY' : firstStep (Y.drop 1) = firstStep Y := by
    have := firstStep_prefix c.o1.hY (show 1 ≤ D - 2 by omega) (show D - 2 ≤ D - 1 by omega)
    rwa [show D - 1 - (D - 2) = 1 by omega] at this
  exact fun L W hW h1 hL hf he hs => c.noRU h hW hY' h1 hL le_rfl hs he hf fY'
    (by rw [pos_length hY', eY'])

/-- **Routes to an end of `C1`.** From a neighbour `w ≠ x` of `r`, a shortest walk to the end `t` of
`T` has length `D`, does not start with `r`, and does not arrive from the ends of `V₁`, `V₂`. -/
theorem toT (h : Def4 G D) {T V₁ V₂ : List V} {L₁ L₂ : ℕ} (hT : T ∈ nbw G x (D - 1))
    (exT : Excl G D x Fr T (D - 1)) (hL₁ : L₁ ≤ D - 1) (ex₁ : Excl G D x Fr V₁ L₁)
    (hL₂ : L₂ ≤ D - 1) (ex₂ : Excl G D x Fr V₂ L₂) {w : V} (hrw : G.Adj (pos x Fr 1) w) (hwx : w ≠ x) :
    ∃ P, P ∈ nbw G w D ∧ P.headD w = T.headD x ∧ firstStep P ≠ some (pos x Fr 1) ∧
      pos w P (D - 1) ≠ V₁.headD x ∧ pos w P (D - 1) ≠ V₂.headD x ∧ G.dist w (T.headD x) = D := by
  have hg := h.gir
  have hD := h.five_le
  set r := pos x Fr 1 with hr
  have fFr : firstStep Fr = some r := firstStep_pos_one c.o2.hZ (by omega)
  have axr : G.Adj x r := by
    have := adj_pos c.o2.hZ (show 0 < D - 1 by omega); rwa [pos_zero c.o2.hZ] at this
  -- walks `x r w P'`
  have xrw : ∀ k P', P' ∈ nbw G w k → firstStep P' ≠ some r →
      ∃ W, W ∈ nbw G x (k + 2) ∧ W.headD x = P'.headD w ∧ firstStep W = firstStep Fr := by
    intro k P' hP' fP'
    obtain ⟨hQ, eQ, fQ, -⟩ := prepend_step hrw hP' (fun _ => fP')
    obtain ⟨hW, eW, fW, -⟩ := prepend_step axr hQ (fun _ => by rw [fQ]; simpa using hwx)
    exact ⟨_, hW, by rw [eW, eQ], by rw [fW, fFr]⟩
  obtain ⟨P, hP, eP, -⟩ := exists_nbw_of_dist h.conn w (G.dist w (T.headD x)) (T.headD x) rfl
  set L := G.dist w (T.headD x) with hL
  have hLD : L ≤ D := h.diam w _
  have fP : firstStep P ≠ some r := by
    intro hfr
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · rw [h0, mem_nbw_zero] at hP; rw [hP] at hfr
      simp [firstStep] at hfr; exact hrw.ne hfr.symm
    have hP1 : P ∈ nbw G w (L - 1 + 1) := by rwa [show L - 1 + 1 = L by omega]
    obtain ⟨hR, eR⟩ := dropLast_mem_nbw' hP1
    have p1 : pos w P 1 = r := by
      have := firstStep_pos_one hP hpos; rw [hfr] at this; exact (Option.some.inj this).symm
    rw [p1, eP] at eR; rw [p1] at hR
    by_cases hx : 1 ≤ L - 1 ∧ firstStep P.dropLast = some x
    · obtain ⟨hl, hx⟩ := hx
      have hR1 : P.dropLast ∈ nbw G r (L - 2 + 1) := by rwa [show L - 2 + 1 = L - 1 by omega]
      obtain ⟨hR', eR'⟩ := dropLast_mem_nbw' hR1
      have p1' : pos r P.dropLast 1 = x := by
        have := firstStep_pos_one hR hl; rw [hx] at this; exact (Option.some.inj this).symm
      rw [p1', eR] at eR'; rw [p1'] at hR'
      have := hg.unique x (mem_nbwLE (D := D - 1) hR' (by omega)) (mem_nbwLE hT le_rfl) eR'
      have l := congrArg List.length this
      rw [length_of_mem_nbw hR', length_of_mem_nbw hT] at l
      omega
    · obtain ⟨hW, eW, fW, -⟩ := prepend_step axr hR (fun hl e => hx ⟨hl, e⟩)
      exact exT _ _ hW (by omega) (by omega) (by rw [fW, fFr]) (by rw [eW, eR]) (by omega)
  have hLD' : L = D := by
    by_contra hne
    obtain ⟨W, hW, eW, fW⟩ := xrw L P hP fP
    exact exT _ W hW (by omega) (by omega) fW (by rw [eW, eP]) (by omega)
  rw [hLD'] at hP
  refine ⟨P, hP, eP, fP, ?_, ?_, hLD'⟩
  all_goals
    intro e
    obtain ⟨hP', eP'⟩ := prefix_mem_nbw hP (show D - 1 ≤ D by omega)
    have fP' : firstStep (P.drop (D - (D - 1))) = firstStep P :=
      firstStep_prefix hP (show 1 ≤ D - 1 by omega) (show D - 1 ≤ D by omega)
    obtain ⟨W, hW, eW, fW⟩ := xrw _ _ hP' (by rw [fP']; exact fP)
  · exact ex₁ _ W hW (by omega) (by omega) fW (by rw [eW, eP', e]) (by omega)
  · exact ex₂ _ W hW (by omega) (by omega) fW (by rw [eW, eP', e]) (by omega)

/-- **[MPV] Lemma 3.2.** The configuration `L32` is impossible. -/
theorem false_ (h : Def4 G D) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have hcub := h.cubic
  set r := pos x Fr 1 with hr
  set x3 := pos x Fr 2 with hx3
  have fFr : firstStep Fr = some r := firstStep_pos_one c.o2.hZ (by omega)
  have axr : G.Adj x r := by
    have := adj_pos c.o2.hZ (show 0 < D - 1 by omega); rwa [pos_zero c.o2.hZ] at this
  have arx3 : G.Adj r x3 := adj_pos c.o2.hZ (show 1 < D - 1 by omega)
  have dist3 : G.dist x x3 = 2 := hg.dist_pos x c.o2.hZ (show 2 ≤ D - 1 by omega) (by omega)
  have dxx3 : x ≠ x3 := by intro e; rw [← e, SimpleGraph.dist_self] at dist3; omega
  obtain ⟨x4, arx4, dx4x, dx4x3⟩ := third_nb hcub axr.symm arx3 dxx3
  -- the routes from `x3`, `x4` to `z` and `y`
  have exZ := c.exZ h
  have exY := c.exY h
  have exZ1 := c.exZ1 h
  have exY1 := c.exY1 h
  obtain ⟨hZ', eZ'⟩ := prefix_mem_nbw c.o1.hZ (show D - 2 ≤ D - 1 by omega)
  obtain ⟨hY', eY'⟩ := prefix_mem_nbw c.o1.hY (show D - 2 ≤ D - 1 by omega)
  rw [show D - 1 - (D - 2) = 1 by omega] at hZ' eZ' hY' eY'
  obtain ⟨P1, hP1, eP1, fP1, pP1a, pP1b, dP1⟩ :=
    c.toT h c.o1.hZ exZ (by omega) exY (by omega) exZ1 arx3 dxx3.symm
  obtain ⟨P2, hP2, eP2, fP2, pP2a, pP2b, -⟩ :=
    c.toT h c.o1.hZ exZ (by omega) exY (by omega) exZ1 arx4 dx4x
  obtain ⟨Q1, hQ1, eQ1, fQ1, pQ1a, pQ1b, -⟩ :=
    c.toT h c.o1.hY exY (by omega) exZ (by omega) exY1 arx3 dxx3.symm
  obtain ⟨Q2, hQ2, eQ2, fQ2, pQ2a, pQ2b, -⟩ :=
    c.toT h c.o1.hY exY (by omega) exZ (by omega) exY1 arx4 dx4x
  rw [eZ'] at pP1b pP2b
  rw [eY'] at pQ1b pQ2b
  set y := Y.headD x with hy
  set z := Zq.headD x with hz
  -- the neighbours of `z` and `y`
  have azy : G.Adj z y := c.o1.adj.symm
  have az1 : G.Adj z (pos x Zq (D - 2)) := by
    have := adj_pos c.o1.hZ (show D - 2 < D - 1 by omega)
    rw [show D - 2 + 1 = D - 1 by omega, pos_length c.o1.hZ] at this; exact this.symm
  have ay1 : G.Adj y (pos x Y (D - 2)) := by
    have := adj_pos c.o1.hY (show D - 2 < D - 1 by omega)
    rw [show D - 2 + 1 = D - 1 by omega, pos_length c.o1.hY] at this; exact this.symm
  have dyz1 : y ≠ pos x Zq (D - 2) := c.o1.end_ne_pred hg
  have dzy1 : z ≠ pos x Y (D - 2) := c.o1.symm.end_ne_pred hg
  obtain ⟨z2, az2, dz2y, dz2z1⟩ := third_nb hcub azy az1 dyz1
  obtain ⟨y2, ay2, dy2z, dy2y1⟩ := third_nb hcub azy.symm ay1 dzy1
  have predZ : ∀ w P, P ∈ nbw G w D → P.headD w = z → pos w P (D - 1) ≠ y →
      pos w P (D - 1) ≠ pos x Zq (D - 2) → pos w P (D - 1) = z2 := by
    intro w P hP eP n1 n2
    have := adj_pos hP (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hP, eP] at this
    rcases hg.eq_of_adj_of_three azy az1 az2 dyz1 (Ne.symm dz2y) (Ne.symm dz2z1) this.symm with
      e | e | e
    · exact absurd e n1
    · exact absurd e n2
    · exact e
  have predY : ∀ w P, P ∈ nbw G w D → P.headD w = y → pos w P (D - 1) ≠ z →
      pos w P (D - 1) ≠ pos x Y (D - 2) → pos w P (D - 1) = y2 := by
    intro w P hP eP n1 n2
    have := adj_pos hP (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hP, eP] at this
    rcases hg.eq_of_adj_of_three azy.symm ay1 ay2 dzy1 (Ne.symm dy2z) (Ne.symm dy2y1) this.symm with
      e | e | e
    · exact absurd e n1
    · exact absurd e n2
    · exact e
  have zP1 := predZ x3 P1 hP1 eP1 pP1a pP1b
  have zP2 := predZ x4 P2 hP2 eP2 pP2a pP2b
  have yQ1 := predY x3 Q1 hQ1 eQ1 pQ1a pQ1b
  have yQ2 := predY x4 Q2 hQ2 eQ2 pQ2a pQ2b
  -- walks from `r`
  have mkB : ∀ (w : V) (P : List V), G.Adj r w → P ∈ nbw G w D → firstStep P ≠ some r →
      ∃ B, B ∈ nbw G r D ∧ B.headD r = pos w P (D - 1) ∧ firstStep B = some w ∧
        (∀ i, i ≤ D - 1 → pos r B (i + 1) = pos w P i) := by
    intro w P hrw hP fP
    obtain ⟨hP', eP'⟩ := prefix_mem_nbw hP (show D - 1 ≤ D by omega)
    have fP' := firstStep_prefix hP (show 1 ≤ D - 1 by omega) (show D - 1 ≤ D by omega)
    obtain ⟨hB, eB, fB, pB⟩ := prepend_step hrw hP' (fun _ => by rw [fP']; exact fP)
    rw [show D - 1 + 1 = D by omega] at hB
    exact ⟨_, hB, by rw [eB, eP'], fB, fun i hi => by rw [pB i hi, pos_prefix hP (by omega) hi]⟩
  obtain ⟨Bz3, hBz3, eBz3, fBz3, pBz3⟩ := mkB x3 P1 arx3 hP1 fP1
  obtain ⟨Bz4, hBz4, eBz4, fBz4, pBz4⟩ := mkB x4 P2 arx4 hP2 fP2
  obtain ⟨By3, hBy3, eBy3, fBy3, pBy3⟩ := mkB x3 Q1 arx3 hQ1 fQ1
  obtain ⟨By4, hBy4, eBy4, fBy4, pBy4⟩ := mkB x4 Q2 arx4 hQ2 fQ2
  have d34 : some x4 ≠ some x3 := by simpa using dx4x3
  have ez : EvenAt G D r Bz4 Bz3 := ⟨hBz4, hBz3, by rw [eBz4, eBz3, zP1, zP2], by rw [fBz4, fBz3]; exact d34⟩
  have ey : EvenAt G D r By4 By3 := ⟨hBy4, hBy3, by rw [eBy4, eBy3, yQ1, yQ2], by rw [fBy4, fBy3]; exact d34⟩
  -- shift `D1`, `D2` to `x3`
  have p13 : pos r Bz3 1 = x3 := by
    have := firstStep_pos_one hBz3 (by omega); rw [fBz3] at this; exact (Option.some.inj this).symm
  have p13' : pos r By3 1 = x3 := by
    have := firstStep_pos_one hBy3 (by omega); rw [fBy3] at this; exact (Option.some.inj this).symm
  obtain ⟨e1, eR1, fR1, fS1, pR1, -⟩ := ez.shift hg
  obtain ⟨e2, eR2, fR2, fS2, pR2, -⟩ := ey.shift hg
  rw [p13] at e1 eR1 fR1 pR1
  rw [p13'] at e2 eR2 fR2 pR2
  -- shift `C2` to `x3` (twice)
  obtain ⟨oR, -, -, -, -, -, pY1⟩ := c.o2.shift hg
  obtain ⟨oC, -, -, fZs, fYs, pZs, -⟩ := oR.symm.shift hg
  have p1 : pos r ((E.headD x) :: Fr.dropLast) 1 = x3 := pY1 1 (by omega)
  rw [p1] at oC fZs pZs
  -- positions
  have pZs2 : pos x3 ((((E.drop 1).dropLast ++ [x, r]).drop 1).dropLast ++ [r, x3]) 2 = x := by
    rw [pZs 1 (by omega)]
    obtain ⟨-, -, -, -, -, pZ1, -⟩ := c.o2.shift hg
    rw [pZ1 0 (by omega), pos_zero c.o2.hY]
  have pZs3 : pos x3 ((((E.drop 1).dropLast ++ [x, r]).drop 1).dropLast ++ [r, x3]) 3 = pos x E 1 := by
    rw [pZs 2 (by omega)]
    obtain ⟨-, -, -, -, -, pZ1, -⟩ := c.o2.shift hg
    rw [pZ1 1 (by omega)]
  have pR1_2 : pos x3 ((Bz4.drop 1).dropLast ++ [r, x3]) 2 = x4 := by
    rw [pR1 1 (by omega), pBz4 0 (by omega), pos_zero hP2]
  have pR2_2 : pos x3 ((By4.drop 1).dropLast ++ [r, x3]) 2 = x4 := by
    rw [pR2 1 (by omega), pBy4 0 (by omega), pos_zero hQ2]
  have pR1_4 : pos x3 ((Bz4.drop 1).dropLast ++ [r, x3]) 4 = pos x4 P2 2 := by
    rw [pR1 3 (by omega), pBz4 2 (by omega)]
  have pR2_4 : pos x3 ((By4.drop 1).dropLast ++ [r, x3]) 4 = pos x4 Q2 2 := by
    rw [pR2 3 (by omega), pBy4 2 (by omega)]
  have dv2 : pos x4 P2 2 ≠ pos x4 Q2 2 := by
    refine hg.diverge2 hP2 hQ2 eP2 eQ2 azy ?_
    rw [pred_end (show Q2 ∈ nbw G x4 (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega])]
    intro e; exact pQ2a (Option.some.inj e)
  -- names
  set Ys := (((E.drop 1).dropLast ++ [x, r]).headD r) :: ((E.headD x) :: Fr.dropLast).dropLast with hYs
  set Zs := (((E.drop 1).dropLast ++ [x, r]).drop 1).dropLast ++ [r, x3] with hZs
  set S1 := (pos r Bz4 (D - 1)) :: Bz3.dropLast with hS1
  set R1 := (Bz4.drop 1).dropLast ++ [r, x3] with hR1
  set S2 := (pos r By4 (D - 1)) :: By3.dropLast with hS2
  set R2 := (By4.drop 1).dropLast ++ [r, x3] with hR2
  -- `x3` is saturated
  have eS1 : S1.headD x3 = pos x4 P2 (D - 2) := by
    have := pBz4 (D - 2) (by omega); rw [show D - 2 + 1 = D - 1 by omega] at this
    rw [e1.he, eR1, this]
  have eS2 : S2.headD x3 = pos x4 Q2 (D - 2) := by
    have := pBy4 (D - 2) (by omega); rw [show D - 2 + 1 = D - 1 by omega] at this
    rw [e2.he, eR2, this]
  have d34' : S1.headD x3 ≠ S2.headD x3 := by
    rw [eS1, eS2]; intro e
    obtain ⟨hP2', eP2'⟩ := prefix_mem_nbw hP2 (show D - 2 ≤ D by omega)
    obtain ⟨hQ2', eQ2'⟩ := prefix_mem_nbw hQ2 (show D - 2 ≤ D by omega)
    have := hg.unique x4 (mem_nbwLE (D := D - 1) hP2' (by omega)) (mem_nbwLE (D := D - 1) hQ2' (by omega))
      (by rw [eP2', eQ2', e])
    apply dv2
    rw [← pos_prefix hP2 (show D - 2 ≤ D by omega) (show 2 ≤ D - 2 by omega), this,
      pos_prefix hQ2 (show D - 2 ≤ D by omega) (show 2 ≤ D - 2 by omega)]
  have lC := oC.long hg
  have lC' := oC.symm.long hg
  have sat3 := h.satBy_of_2222 x3 oC.adj.ne (h.even_odd_end e1 oC).symm (h.even_odd_end e2 oC).symm
    (h.even_odd_end e1 oC.symm).symm (h.even_odd_end e2 oC.symm).symm d34'
    (mem_nbwLE oC.hY (by omega)) (mem_nbwLE lC' le_rfl) rfl rfl (ne_of_length_ne oC.hY lC' (by omega))
    (mem_nbwLE lC le_rfl) (mem_nbwLE oC.hZ (by omega)) rfl rfl (ne_of_length_ne lC oC.hZ (by omega))
    (mem_nbwLE e1.hA le_rfl) (mem_nbwLE e1.hB le_rfl) rfl e1.he.symm (fun e => e1.fne (by rw [e]))
    (mem_nbwLE e2.hA le_rfl) (mem_nbwLE e2.hB le_rfl) rfl e2.he.symm (fun e => e2.fne (by rw [e]))
  have sat3' := h.satBy_of_2222 x3 oC.adj.ne (h.even_odd_end e2 oC).symm (h.even_odd_end e1 oC).symm
    (h.even_odd_end e2 oC.symm).symm (h.even_odd_end e1 oC.symm).symm (Ne.symm d34')
    (mem_nbwLE oC.hY (by omega)) (mem_nbwLE lC' le_rfl) rfl rfl (ne_of_length_ne oC.hY lC' (by omega))
    (mem_nbwLE lC le_rfl) (mem_nbwLE oC.hZ (by omega)) rfl rfl (ne_of_length_ne lC oC.hZ (by omega))
    (mem_nbwLE e2.hA le_rfl) (mem_nbwLE e2.hB le_rfl) rfl e2.he.symm (fun e => e2.fne (by rw [e]))
    (mem_nbwLE e1.hA le_rfl) (mem_nbwLE e1.hB le_rfl) rfl e1.he.symm (fun e => e1.fne (by rw [e]))
  -- the directions at `x3`
  set s := pos x3 P1 1 with hs
  set s' := pos x3 Q1 1 with hs'
  have fP1s : firstStep P1 = some s := firstStep_pos_one hP1 (by omega)
  have fQ1s : firstStep Q1 = some s' := firstStep_pos_one hQ1 (by omega)
  have fS1' : firstStep S1 = some s := by rw [fS1, pBz3 1 (by omega)]
  have fS2' : firstStep S2 = some s' := by rw [fS2, pBy3 1 (by omega)]
  have dsr : s ≠ r := fun e => fP1 (by rw [fP1s, e])
  have ds'r : s' ≠ r := fun e => fQ1 (by rw [fQ1s, e])
  have ax3s : G.Adj x3 s := by
    have := adj_pos hP1 (show 0 < D by omega); rwa [pos_zero hP1] at this
  have ax3s' : G.Adj x3 s' := by
    have := adj_pos hQ1 (show 0 < D by omega); rwa [pos_zero hQ1] at this
  obtain ⟨c', fc', ax3c'⟩ := firstStep_adj (show Ys ∈ nbw G x3 (D - 2 + 1) by
    rw [show D - 2 + 1 = D - 1 by omega]; exact oC.hY)
  have dc'r : c' ≠ r := fun e => oC.fne (by rw [fc', fZs, e])
  by_cases hss : s = s'
  swap
  · -- Case 2
    rcases hg.eq_of_adj_of_three arx3.symm ax3s ax3s' (Ne.symm dsr) (Ne.symm ds'r) hss ax3c' with
      e | e | e
    · exact absurd e dc'r
    · exact h.x3_case2 oC fZs (by rw [fc', e]) pZs2 e2 fS2' fR2 e1 fS1' fR1 pR2_2 pR1_2
        (Ne.symm dx4x) (by rw [pR1_4, pR2_4]; exact Ne.symm dv2) (Ne.symm hss) ds'r dsr sat3'
    · exact h.x3_case2 oC fZs (by rw [fc', e]) pZs2 e1 fS1' fR1 e2 fS2' fR2 pR1_2 pR2_2
        (Ne.symm dx4x) (by rw [pR1_4, pR2_4]; exact dv2) hss dsr ds'r sat3
  -- Case 1: `P1` and `Q1` leave `x3` along the same edge
  have known3 : ∀ P Q, P ∈ nbwLE G x3 D → Q ∈ nbwLE G x3 D → P.headD x3 = Q.headD x3 →
      firstStep P ≠ some r → firstStep P ≠ firstStep Q →
      firstStep Q = some r ∧ (Q = (Ys.headD x3) :: Zs ∨ Q = Zs ∨ Q = R1 ∨ Q = R2) := by
    intro P Q hP hQ he nP hf
    have hK := sat3 P Q hP hQ he (fun e => hf (by rw [e]))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    have fl' := oC.symm.firstStep_long hg
    have fl := oC.firstStep_long hg
    rcases hK with (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨by rw [b, fl', fZs], Or.inl b⟩
    · exact ⟨by rw [b, fZs], Or.inr (Or.inl b)⟩
    · exact ⟨by rw [b, fR1], Or.inr (Or.inr (Or.inl b))⟩
    · exact ⟨by rw [b, fR2], Or.inr (Or.inr (Or.inr b))⟩
    · exact absurd (by rw [b, fl', fZs]) nP
    · exact absurd (by rw [b, fZs]) nP
    · exact absurd (by rw [b, fR1]) nP
    · exact absurd (by rw [b, fR2]) nP
  obtain ⟨r', ax3r', dr'r, dr's⟩ := third_nb hcub arx3.symm ax3s (Ne.symm dsr)
  have nr' : some r' ≠ some r := by simpa using dr'r
  have hno : ∀ j W, W ∈ nbw G x3 j → j ≤ D → W.headD x3 = z → firstStep W ≠ some r' := by
    intro j W hW hj eW fW
    obtain ⟨fr, -⟩ := known3 W P1 (mem_nbwLE hW hj) (mem_nbwLE hP1 le_rfl) (by rw [eW, eP1])
      (by rw [fW]; exact nr') (by rw [fW, fP1s]; simpa using dr's)
    rw [fP1s] at fr; exact dsr (Option.some.inj fr)
  obtain ⟨z', Z, azz', hZ, eZ, fZ⟩ := route h.conn ax3r' (show 1 ≤ D by omega) dP1 (h.diam r' z) hno
  rcases hg.eq_of_adj_of_three azy az1 az2 dyz1 (Ne.symm dz2y) (Ne.symm dz2z1) azz' with e | e | e
  · -- `z' = y`: a pair along `r'` and `s`
    obtain ⟨fr, -⟩ := known3 Z Q1 (mem_nbwLE hZ le_rfl) (mem_nbwLE hQ1 le_rfl) (by rw [eZ, eQ1, e])
      (by rw [fZ]; exact nr') (by rw [fZ, fQ1s, ← hss]; simpa using dr's)
    rw [fQ1s] at fr; exact ds'r (Option.some.inj fr)
  · -- `z' = z1`: the walk `x3 r x q … z1`
    have fZq1 : firstStep (Zq.drop 1) = firstStep Zq := by
      have := firstStep_prefix c.o1.hZ (show 1 ≤ D - 2 by omega) (show D - 2 ≤ D - 1 by omega)
      rwa [show D - 1 - (D - 2) = 1 by omega] at this
    have pZq1 : ∀ i, i ≤ D - 2 → pos x (Zq.drop 1) i = pos x Zq i := by
      intro i hi
      have := pos_prefix c.o1.hZ (show D - 2 ≤ D - 1 by omega) hi
      rwa [show D - 1 - (D - 2) = 1 by omega] at this
    obtain ⟨hX', eX', fX', pX'⟩ := prepend_step axr.symm hZ' (fun _ => by
      rw [fZq1, ← fFr]; exact c.fqr)
    obtain ⟨hX, eX, fX, pX⟩ := prepend_step arx3.symm hX' (fun _ => by rw [fX']; simpa using dxx3)
    rw [show D - 2 + 1 + 1 = D by omega] at hX
    obtain ⟨-, hm⟩ := known3 Z _ (mem_nbwLE hZ le_rfl) (mem_nbwLE hX le_rfl)
      (by rw [eZ, eX, eX', eZ', e]) (by rw [fZ]; exact nr') (by rw [fZ, fX]; exact nr')
    have pX2 : pos x3 ((((Zq.drop 1).dropLast ++ [x, r]).dropLast ++ [r, x3])) 2 = x := by
      rw [pX 1 (by omega), pX' 0 (by omega), pos_zero hZ']
    have pX3 : pos x3 ((((Zq.drop 1).dropLast ++ [x, r]).dropLast ++ [r, x3])) 3 = pos x Zq 1 := by
      rw [pX 2 (by omega), pX' 1 (by omega), pZq1 1 (by omega)]
    have dEZ : pos x E 1 ≠ pos x Zq 1 := by
      intro e'
      apply c.o1.fne
      rw [c.fu, firstStep_pos_one c.o2.hY (by omega), firstStep_pos_one c.o1.hZ (by omega), e']
    rcases hm with b | b | b | b
    · rw [b, pos_cons oC.hZ (by omega), pZs3] at pX3; exact dEZ pX3
    · exact ne_of_length_ne hX oC.hZ (by omega) b
    · rw [b, pR1_2] at pX2; exact dx4x pX2
    · rw [b, pR2_2] at pX2; exact dx4x pX2
  · -- `z' = z2`: a pair along `r'` and `s` with `P1` minus its last step
    obtain ⟨hP1', eP1'⟩ := prefix_mem_nbw hP1 (show D - 1 ≤ D by omega)
    have fP1' := firstStep_prefix hP1 (show 1 ≤ D - 1 by omega) (show D - 1 ≤ D by omega)
    obtain ⟨fr, -⟩ := known3 Z _ (mem_nbwLE hZ le_rfl) (mem_nbwLE hP1' (by omega))
      (by rw [eZ, eP1', zP1, e]) (by rw [fZ]; exact nr') (by rw [fZ, fP1', fP1s]; simpa using dr's)
    rw [fP1', fP1s] at fr; exact dsr (Option.some.inj fr)

end L32

end LeapsInBounds.Proofs.CubicDefectFour
