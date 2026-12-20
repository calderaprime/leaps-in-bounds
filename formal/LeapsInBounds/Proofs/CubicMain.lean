module

public import LeapsInBounds.Proofs.CubicSeg
import Mathlib.Tactic

/-!
# Two `2D`-cycles sharing a `(D-1)`-arc at a vertex with known pairs (the main configuration)

Setting: `x` with `2D`-cycles `D1 = (A1, B1)` and `D2 = (A2, B2)` whose arcs `B1, B2` agree up to
position `D - 1` (the shared arc `I` from `x` to `x' = pos B1 (D-1)`), and at `x` the only pair along
the directions of `B1, A1` is `D1` (`hK1`), the only one along `B2, A2` is `D2` (`hK2`).

For `1 ≤ k ≤ D - 2`, let `s` be the third neighbour of `pos B1 k`. The Intersection Lemma at
`pos B1 k` with `D1` (`far`) gives a pair at `x'` whose `I`-walk passes `s` at position `D - k`, or an
odd cycle through `s` with an end next to `pos A1 (D-k)`. If both `D1` and `D2` give odd cycles,
`two_odd` makes them equal, and a short closed walk appears (`both_odd`). So `x'` gets pairs from
`k = 1, 2, 3` besides `D1, D2`: five walks along `I`, over the budget (`pairs_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- A walk along `B` to `pos B k`, then leaving along `s` (off `B`), does not pair at `x` with a
walk along `A`. -/
theorem xside {x : V} {A B : List V} (e : EvenAt G D x A B)
    (hK : ∀ U U', U ∈ nbwLE G x D → U' ∈ nbwLE G x D → U.headD x = U'.headD x →
      firstStep U = firstStep B → firstStep U' = firstStep A → U = B)
    {k j L : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ D) {s : V} (hadj : G.Adj (pos x B k) s)
    (hs : s ≠ pos x B (k + 1)) (hs' : s ≠ pos x B (k - 1))
    {W Q : List V} (hW : W ∈ nbw G (pos x B k) j) (fW : firstStep W = some s)
    (hQ : Q ∈ nbw G x L) (hL1 : 1 ≤ L) (fQ : firstStep Q = firstStep A)
    (he : W.headD (pos x B k) = Q.headD x) (hsum : k + j + L ≤ 2 * D) (hL : L + k + 2 ≤ 2 * D) :
    False := by
  have hg := h.gir
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [mem_nbw_zero.mp hW] at fW
    have : pos x B k = s := by simpa [firstStep] using fW
    exact hadj.ne this
  obtain ⟨hP, eP⟩ := prefix_mem_nbw e.hB (show k ≤ D by omega)
  have hW' : W ∈ nbw G ((B.drop (D - k)).headD x) j := by rw [eP]; exact hW
  obtain ⟨R, hR, eR, pR1, pR2⟩ := join hP hW' (fun _ _ => by
    rw [fW, pos_prefix e.hB (by omega) (by omega)]; simpa using hs')
  rw [eP] at eR pR2
  have pW1 : pos (pos x B k) W 1 = s := by
    have := firstStep_pos_one hW hj; rw [fW] at this; exact (Option.some.inj this).symm
  have fR : firstStep R = firstStep B := by
    rw [firstStep_pos_one hR (by omega), pR1 1 hk1, pos_prefix e.hB (by omega) hk1,
      firstStep_pos_one e.hB (by omega)]
  obtain ⟨U1, U2, k1, k2, hU1, hU2, hUe, fU1, fU2, hk1', hk2', hkk, a1, -⟩ :=
    hg.pair_of_meet' x _ (k + j) L R Q le_rfl hR hQ (by omega) hL1 hsum (by rw [eR, he])
      (by rw [fR, fQ]; exact Ne.symm e.fne)
  have := hK U1 U2 hU1 hU2 hUe (fU1.trans fR) (fU2.trans fQ)
  have p := a1 (k + 1) (by omega) (by omega)
  rw [this, pR2 1 hj, pW1] at p
  exact hs p.symm

/-- **The Intersection Lemma at `pos B k`** (see the module docstring). -/
theorem far {x : V} {A B : List V} (e : EvenAt G D x A B)
    (hK : ∀ U U', U ∈ nbwLE G x D → U' ∈ nbwLE G x D → U.headD x = U'.headD x →
      firstStep U = firstStep B → firstStep U' = firstStep A → U = B)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 2 ≤ D) {s : V} (hadj : G.Adj (pos x B k) s)
    (hs : s ≠ pos x B (k + 1)) (hs' : s ≠ pos x B (k - 1)) :
    (∃ U U', U ∈ nbwLE G (pos x B (D - 1)) D ∧ U' ∈ nbwLE G (pos x B (D - 1)) D ∧
      U.headD (pos x B (D - 1)) = U'.headD (pos x B (D - 1)) ∧
      firstStep U = some (pos x B (D - 2)) ∧ firstStep U' = some (B.headD x) ∧
      (∀ t, t ≤ D - 1 - k → pos (pos x B (D - 1)) U t = pos x B (D - 1 - t)) ∧
      pos (pos x B (D - 1)) U (D - k) = s) ∨
    (∃ Uo Uo' σ, Uo ∈ nbw G s (D - 1) ∧ Uo' ∈ nbw G s D ∧ Uo.headD s = Uo'.headD s ∧
      firstStep Uo ≠ firstStep Uo' ∧ Uo.headD s = σ ∧ G.Adj (pos x A (D - k)) σ ∧
      σ ≠ pos x A (D - 1 - k) ∧ σ ≠ pos x A (D - k + 1) ∧ G.dist s (pos x A (D - k)) = D) := by
  classical
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨F, Bk, eFB, pF, pFA, pBk, pBkA, fF, fBk⟩ := e.shiftN hg k hk1 (by omega)
  set v := pos x B k with hv
  have hβ : F.headD v = pos x A (D - k) := by
    rw [← pos_length eFB.hA]; have := pFA k le_rfl; rwa [show D - k + k = D by omega] at this
  have pBk1 : pos v Bk (D - 1) = pos x A (D - 1 - k) := by
    have := pBkA (D - 1 - k) (by omega); rwa [show k + (D - 1 - k) = D - 1 by omega] at this
  have pBk2 : pos v Bk (D - 2) = pos x A (D - 2 - k) := by
    have := pBkA (D - 2 - k) (by omega); rwa [show k + (D - 2 - k) = D - 2 by omega] at this
  have pF1 : pos v F (D - 1) = pos x A (D - k + 1) := by
    have := pFA (k - 1) (by omega)
    rwa [show D - k + (k - 1) = D - 1 by omega, show D - (k - 1) = D - k + 1 by omega] at this
  have nA : firstStep Bk ≠ some s := by rw [fBk]; simpa using hs'.symm
  have nB : firstStep F ≠ some s := by rw [fF]; simpa using hs.symm
  have noθ : ∀ j W, W ∈ nbw G v j → j ≤ D → W.headD v = F.headD v → firstStep W ≠ some s := by
    intro j W hW hj eW fW
    obtain ⟨hQ, eQ⟩ := prefix_mem_nbw e.hA (show D - k ≤ D by omega)
    exact h.xside e hK hk1 (by omega) hadj hs hs' hW fW hQ (by omega)
      (firstStep_prefix e.hA (by omega) (by omega)) (by rw [eW, hβ, eQ]) (by omega) (by omega)
  -- the far side: pairs at `x'`
  set x' := pos x B (D - 1) with hx'
  have ex' : pos v F (D - 1 - k) = x' := by
    rw [pF (D - 1 - k) (by omega), show k + (D - 1 - k) = D - 1 by omega]
  have mk : ∀ W, W ∈ nbw G v D → firstStep W = some s → ∀ n T, T ∈ nbw G x' n → 1 ≤ n →
      n ≤ k + 1 → firstStep T = some (B.headD x) → T.headD x' = W.headD v →
      ∃ U U', U ∈ nbwLE G x' D ∧ U' ∈ nbwLE G x' D ∧ U.headD x' = U'.headD x' ∧
        firstStep U = some (pos x B (D - 2)) ∧ firstStep U' = some (B.headD x) ∧
        (∀ t, t ≤ D - 1 - k → pos x' U t = pos x B (D - 1 - t)) ∧ pos x' U (D - k) = s := by
    intro W hW fW n T hT hn1 hnk fT eT
    obtain ⟨S1, hS1, eS1, pS1⟩ := rseg eFB.hA (i := 0) (j := D - 1 - k) (by omega) (by omega)
    simp only [Nat.sub_zero] at hS1 pS1
    rw [ex'] at hS1 pS1
    rw [ex', pos_zero eFB.hA] at eS1
    have hW' : W ∈ nbw G (S1.headD x') D := by rw [eS1]; exact hW
    obtain ⟨R, hR, eR, pR1, pR2⟩ := join hS1 hW' (fun _ _ => by
      rw [fW, pS1 _ (by omega), show D - 1 - k - (D - 1 - k - 1) = 1 by omega, pF 1 (by omega)]
      simpa using hs)
    rw [eS1] at eR pR2
    have pW1 : pos v W 1 = s := by
      have := firstStep_pos_one hW (by omega); rw [fW] at this; exact (Option.some.inj this).symm
    have fR : firstStep R = some (pos x B (D - 2)) := by
      rw [firstStep_pos_one hR (by omega), pR1 1 (by omega), pS1 1 (by omega),
        pF _ (by omega), show k + (D - 1 - k - 1) = D - 2 by omega]
    have dω : pos x B (D - 2) ≠ B.headD x := by
      intro hh
      rw [← pos_length e.hB] at hh
      have := hg.pos_inj x e.hB le_rfl (by omega) le_rfl hh
      omega
    obtain ⟨U1, U2, k1, k2, hU1, hU2, hUe, fU1, fU2, hk1', hk2', hkk, a1, -⟩ :=
      hg.pair_of_meet' x' _ (D - 1 - k + D) n R T le_rfl hR hT (by omega) hn1 (by omega)
        (by rw [eR, eT]) (by rw [fR, fT]; simpa using dω)
    refine ⟨U1, U2, hU1, hU2, hUe, fU1.trans fR, fU2.trans fT, fun t ht => ?_, ?_⟩
    · rw [a1 t (by omega) (by omega), pR1 t ht, pS1 t ht, pF _ (by omega),
        show k + (D - 1 - k - t) = D - 1 - t by omega]
    · rw [a1 (D - k) (by omega) (by omega), show D - k = D - 1 - k + 1 by omega, pR2 1 (by omega),
        pW1]
  -- the walk from `x'` along `F` to `pos F (D-1)`
  obtain ⟨S2, hS2, eS2, pS2⟩ := seg eFB.hA (i := D - 1 - k) (j := D - 1) (by omega) (by omega)
  rw [ex', show D - 1 - (D - 1 - k) = k by omega] at hS2 pS2
  rw [ex'] at eS2
  have fS2 : firstStep S2 = some (B.headD x) := by
    rw [firstStep_pos_one hS2 hk1, pS2 1 hk1, show D - 1 - k + 1 = D - k by omega, pF _ (by omega),
      show k + (D - k) = D by omega, pos_length e.hB]
  rcases h.frame.intersection' eFB.hB eFB.hA eFB.he.symm rfl (Ne.symm eFB.fne) hadj nA nB noθ with
    ⟨W, hW, fW, eW | eW⟩ | ⟨W, hW, fW, ⟨aW, nβ, nW2⟩ | ⟨aW, nβ, nW2⟩⟩ |
      ⟨Uo, Uo', β₁, hUo, hUo', eUo, fUU, -, -, eβ, aβ, n1, n2, hdist⟩
  · -- (i) on the `x`-side
    obtain ⟨hQ, eQ⟩ := prefix_mem_nbw e.hA (show D - 1 - k ≤ D by omega)
    exact (h.xside e hK hk1 (by omega) hadj hs hs' hW fW hQ (by omega)
      (firstStep_prefix e.hA (by omega) (by omega)) (by rw [eW, pBk1, eQ]) (by omega)
      (by omega)).elim
  · -- (i) on the far side
    exact Or.inl (mk W hW fW k S2 hS2 hk1 (by omega) fS2 (by rw [eS2, eW]))
  · -- (ii) on the `x`-side
    obtain ⟨hQ, eQ⟩ := prefix_mem_nbw e.hA (show D - 1 - k ≤ D by omega)
    have hQ' := step_cons hQ (u := W.headD v) (by rw [eQ, ← pBk1]; exact aW.symm) (by
      rw [pred_prefix e.hA (show 1 ≤ D - 1 - k by omega) (by omega),
        show D - 1 - k - 1 = D - 2 - k by omega, ← pBk2]
      simpa using nW2)
    exact (h.xside e hK hk1 (by omega) hadj hs hs' hW fW hQ' (by omega)
      (by rw [firstStep_cons hQ (by omega), firstStep_prefix e.hA (by omega) (by omega)]) rfl
      (by omega) (by omega)).elim
  · -- (ii) on the far side
    have hS2' : S2 ∈ nbw G x' (k - 1 + 1) := by rwa [show k - 1 + 1 = k by omega]
    have hT := step_cons hS2 (u := W.headD v) (by rw [eS2]; exact aW.symm) (by
      rw [pred_end hS2', pS2 _ (by omega), show D - 1 - k + (k - 1) = D - 2 by omega]
      simpa using nW2)
    exact Or.inl (mk W hW fW (k + 1) _ hT (by omega) le_rfl
      (by rw [firstStep_cons hS2 hk1, fS2]) rfl)
  · -- (iii)
    right
    rw [hβ] at aβ hdist
    rw [pBk1] at n1
    rw [pF1] at n2
    exact ⟨Uo, Uo', β₁, hUo, hUo', eUo, fUU, eβ, aβ, n1, n2, hdist⟩

/-- **Both Intersection Lemmas give odd cycles.** By `two_odd` the two odd cycles through `s` are
the same, so their ends `σ, σ'` (next to `pos A1 (D-k)`, `pos A2 (D-k)`) are equal or adjacent; this
closes a short walk through `x` or through `x'`, except for `k = 2, D = 5`, where `x'` gets an odd
cycle leaving it along the ends of `A1`, `A2`. -/
theorem both_odd {x : V} {A1 B1 A2 B2 : List V} (e1 : EvenAt G D x A1 B1) (e2 : EvenAt G D x A2 B2)
    (agree : ∀ i, i ≤ D - 1 → pos x B1 i = pos x B2 i) (fA : firstStep A1 ≠ firstStep A2)
    (dω : A1.headD x ≠ A2.headD x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 2 ≤ D) {s : V}
    {Uo Uo' Vo Vo' : List V} {σ σ' : V}
    (hUo : Uo ∈ nbw G s (D - 1)) (hUo' : Uo' ∈ nbw G s D) (eUo : Uo.headD s = Uo'.headD s)
    (fUU : firstStep Uo ≠ firstStep Uo') (eσ : Uo.headD s = σ) (aσ : G.Adj (pos x A1 (D - k)) σ)
    (n1 : σ ≠ pos x A1 (D - 1 - k)) (n2 : σ ≠ pos x A1 (D - k + 1))
    (d1 : G.dist s (pos x A1 (D - k)) = D)
    (hVo : Vo ∈ nbw G s (D - 1)) (hVo' : Vo' ∈ nbw G s D) (eVo : Vo.headD s = Vo'.headD s)
    (fVV : firstStep Vo ≠ firstStep Vo') (eσ' : Vo.headD s = σ') (aσ' : G.Adj (pos x A2 (D - k)) σ')
    (n1' : σ' ≠ pos x A2 (D - 1 - k)) (n2' : σ' ≠ pos x A2 (D - k + 1))
    (d2 : G.dist s (pos x A2 (D - k)) = D) :
    k = 2 ∧ D = 5 ∧ ∃ P Q, OddAt G D (pos x B1 (D - 1)) P Q ∧
      firstStep P ≠ some (pos x B1 (D - 2)) ∧ firstStep Q ≠ some (pos x B1 (D - 2)) := by
  classical
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨O1, eO1, fO1⟩ := oddAt_of_pair hg hUo hUo' eUo fUU
  obtain ⟨O2, eO2, fO2⟩ := oddAt_of_pair hg hVo hVo' eVo fVV
  -- `σ = σ'` or `σ ~ σ'`
  have hσ : σ = σ' ∨ G.Adj σ σ' := by
    by_cases hd : Uo = Vo ∧ Uo'.drop 1 = Vo'.drop 1
    · left; rw [← eσ, ← eσ', hd.1]
    by_cases hd' : Uo = Vo'.drop 1 ∧ Uo'.drop 1 = Vo
    · right
      have := O2.adj
      rw [eσ', ← hd'.1, eσ] at this
      exact this.symm
    exact (h.two_odd O1 O2 hd hd').elim
  -- distances
  have dσ : G.dist s σ ≤ D - 1 := by rw [← eσ]; exact dist_head_le h.conn hUo
  have dσ' : G.dist s σ' ≤ D - 1 := by rw [← eσ']; exact dist_head_le h.conn hVo
  have nσβ2 : σ ≠ pos x A2 (D - k) := fun hh => by rw [hh, d2] at dσ; omega
  have nσ'β1 : σ' ≠ pos x A1 (D - k) := fun hh => by rw [hh, d1] at dσ'; omega
  -- walks from `x`
  obtain ⟨hX1, eX1⟩ := prefix_mem_nbw e1.hA (show D - k ≤ D by omega)
  obtain ⟨hX2, eX2⟩ := prefix_mem_nbw e2.hA (show D - k ≤ D by omega)
  have pX1 := pred_prefix e1.hA (show 1 ≤ D - k by omega) (show D - k ≤ D by omega)
  have pX2 := pred_prefix e2.hA (show 1 ≤ D - k by omega) (show D - k ≤ D by omega)
  rw [show D - k - 1 = D - 1 - k by omega] at pX1 pX2
  have hX1σ := step_cons hX1 (u := σ) (by rw [eX1]; exact aσ) (by rw [pX1]; simpa using n1)
  have hX2σ' := step_cons hX2 (u := σ') (by rw [eX2]; exact aσ') (by rw [pX2]; simpa using n1')
  have fX1 : firstStep (σ :: A1.drop (D - (D - k))) = firstStep A1 := by
    rw [firstStep_cons hX1 (by omega), firstStep_prefix e1.hA (by omega) (by omega)]
  have fX2 : firstStep (σ' :: A2.drop (D - (D - k))) = firstStep A2 := by
    rw [firstStep_cons hX2 (by omega), firstStep_prefix e2.hA (by omega) (by omega)]
  -- walks from `x'`
  set x' := pos x B1 (D - 1) with hx'
  obtain ⟨F1, Bk1, eF1, pF1, pFA1, -, -, fF1, -⟩ := e1.shiftN hg (D - 1) (by omega) le_rfl
  obtain ⟨F2, Bk2, eF2, pF2, pFA2, -, -, fF2, -⟩ := e2.shiftN hg (D - 1) (by omega) le_rfl
  rw [← agree (D - 1) le_rfl] at eF2 pF2 pFA2
  have qA1 : ∀ i, i ≤ D - 1 → pos x' F1 (1 + i) = pos x A1 (D - i) := fun i hi => by
    have := pFA1 i hi; rwa [show D - (D - 1) = 1 by omega] at this
  have qA2 : ∀ i, i ≤ D - 1 → pos x' F2 (1 + i) = pos x A2 (D - i) := fun i hi => by
    have := pFA2 i hi; rwa [show D - (D - 1) = 1 by omega] at this
  obtain ⟨hY1, eY1⟩ := prefix_mem_nbw eF1.hA (show k + 1 ≤ D by omega)
  obtain ⟨hY2, eY2⟩ := prefix_mem_nbw eF2.hA (show k + 1 ≤ D by omega)
  have pY1 := pred_prefix eF1.hA (show 1 ≤ k + 1 by omega) (show k + 1 ≤ D by omega)
  have pY2 := pred_prefix eF2.hA (show 1 ≤ k + 1 by omega) (show k + 1 ≤ D by omega)
  have e1k : pos x' F1 (k + 1) = pos x A1 (D - k) := by rw [add_comm]; exact qA1 k (by omega)
  have e2k : pos x' F2 (k + 1) = pos x A2 (D - k) := by rw [add_comm]; exact qA2 k (by omega)
  have e1k' : pos x' F1 (k + 1 - 1) = pos x A1 (D - k + 1) := by
    rw [show k + 1 - 1 = 1 + (k - 1) by omega, qA1 (k - 1) (by omega),
      show D - (k - 1) = D - k + 1 by omega]
  have e2k' : pos x' F2 (k + 1 - 1) = pos x A2 (D - k + 1) := by
    rw [show k + 1 - 1 = 1 + (k - 1) by omega, qA2 (k - 1) (by omega),
      show D - (k - 1) = D - k + 1 by omega]
  have hY1σ := step_cons hY1 (u := σ) (by rw [eY1, e1k]; exact aσ) (by rw [pY1, e1k']; simpa using n2)
  have hY2σ' := step_cons hY2 (u := σ') (by rw [eY2, e2k]; exact aσ') (by rw [pY2, e2k']; simpa using n2')
  have fY1 : firstStep (σ :: F1.drop (D - (k + 1))) = some (A1.headD x) := by
    rw [firstStep_cons hY1 (by omega), firstStep_prefix eF1.hA (by omega) (by omega), fF1,
      show D - 1 + 1 = D by omega, pos_length e1.hB, ← e1.he]
  have fY2 : firstStep (σ' :: F2.drop (D - (k + 1))) = some (A2.headD x) := by
    rw [firstStep_cons hY2 (by omega), firstStep_prefix eF2.hA (by omega) (by omega), fF2,
      show D - 1 + 1 = D by omega, pos_length e2.hB, ← e2.he]
  rcases hσ with rfl | aσσ
  · -- `σ = σ'`
    exfalso
    rcases Nat.lt_or_ge (k + 2) D with hlt | hge
    · have := hg.unique x' (mem_nbwLE hY1σ (by omega)) (mem_nbwLE hY2σ' (by omega)) rfl
      have hf := congrArg firstStep this
      rw [fY1, fY2] at hf
      exact dω (Option.some.inj hf)
    · have := hg.unique x (mem_nbwLE hX1σ (by omega)) (mem_nbwLE hX2σ' (by omega)) rfl
      have hf := congrArg firstStep this
      rw [fX1, fX2] at hf
      exact fA hf
  · -- `σ ~ σ'`
    have hW1 := step_cons hX1σ (u := σ') (by simpa using aσσ) (by
      simp only [List.tail_cons]; rw [head?_of_mem_nbw hX1, eX1]; simpa using nσ'β1)
    have hV1 := step_cons hY1σ (u := σ') (by simpa using aσσ) (by
      simp only [List.tail_cons]; rw [head?_of_mem_nbw hY1, eY1, e1k]; simpa using nσ'β1)
    have m1 := hg.meet_lengths x hW1 hX2σ' rfl (by
      simp only [List.tail_cons]; rw [head?_of_mem_nbw hX2, eX2]; simpa using nσβ2) (by omega)
    have m2 := hg.meet_lengths x' hV1 hY2σ' rfl (by
      simp only [List.tail_cons]; rw [head?_of_mem_nbw hY2, eY2, e2k]; simpa using nσβ2) (by omega)
    have hk2 : k = 2 := by omega
    have hD5 : D = 5 := by omega
    refine ⟨hk2, hD5, ?_⟩
    have hP : σ' :: F2.drop (D - (k + 1)) ∈ nbw G x' (D - 1) := by
      have := hY2σ'; rwa [show k + 1 + 1 = D - 1 by omega] at this
    have hQ : σ' :: σ :: F1.drop (D - (k + 1)) ∈ nbw G x' D := by
      have := hV1; rwa [show k + 1 + 1 + 1 = D by omega] at this
    have fP : firstStep (σ' :: F2.drop (D - (k + 1))) = some (A2.headD x) := by
      rw [firstStep_cons hY2 (by omega), firstStep_prefix eF2.hA (by omega) (by omega), fF2,
        show D - 1 + 1 = D by omega, pos_length e2.hB, ← e2.he]
    have fQ : firstStep (σ' :: σ :: F1.drop (D - (k + 1))) = some (A1.headD x) := by
      rw [firstStep_cons hY1σ (by omega), fY1]
    obtain ⟨O, -, fO⟩ := oddAt_of_pair hg hP hQ rfl (by rw [fP, fQ]; simpa using Ne.symm dω)
    have dB : ∀ {A B : List V}, EvenAt G D x A B → pos x B (D - 2) ≠ A.headD x := by
      intro A B e hh
      rw [e.he, ← pos_length e.hB] at hh
      have := hg.pos_inj x e.hB le_rfl (by omega) le_rfl hh
      omega
    refine ⟨_, _, O, ?_, ?_⟩
    · rw [fP, agree (D - 2) (by omega)]; simpa using (dB e2).symm
    · rw [fO, fQ]; simpa using (dB e1).symm

/-- A vertex on an odd cycle whose arcs leave it along `P, Q` has at most two walks along a third
direction `d` that are paired with walks along other directions. -/
theorem three_i {v : V} {P Q : List V} (o : OddAt G D v P Q) {d : V}
    (hP : firstStep P ≠ some d) (hQ : firstStep Q ≠ some d)
    {U1 U2 U3 U1' U2' U3' : List V}
    (h1 : U1 ∈ nbwLE G v D) (h1' : U1' ∈ nbwLE G v D) (e1 : U1.headD v = U1'.headD v)
    (f1 : firstStep U1 = some d) (f1' : firstStep U1' ≠ some d)
    (h2 : U2 ∈ nbwLE G v D) (h2' : U2' ∈ nbwLE G v D) (e2 : U2.headD v = U2'.headD v)
    (f2 : firstStep U2 = some d) (f2' : firstStep U2' ≠ some d)
    (h3 : U3 ∈ nbwLE G v D) (h3' : U3' ∈ nbwLE G v D) (e3 : U3.headD v = U3'.headD v)
    (f3 : firstStep U3 = some d) (f3' : firstStep U3' ≠ some d)
    (n12 : U1 ≠ U2) (n13 : U1 ≠ U3) (n23 : U2 ≠ U3) : False := by
  have hg := h.gir
  obtain ⟨A1, B1, A2, B2, ev1, ev2, -, -, -, -, -, hs⟩ := h.classify o
  have fl := o.firstStep_long hg
  have fl' := o.symm.firstStep_long hg
  have mem : ∀ U U', U ∈ nbwLE G v D → U' ∈ nbwLE G v D → U.headD v = U'.headD v →
      firstStep U = some d → firstStep U' ≠ some d → U = A1 ∨ U = B1 ∨ U = A2 ∨ U = B2 := by
    intro U U' hU hU' he fU fU'
    have := hs U U' hU hU' he (fun e => fU' (by rw [← e]; exact fU))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with (⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩)
    · rw [a] at fU; exact absurd fU hP
    · rw [a, fl] at fU; exact absurd fU hP
    · exact Or.inl a
    · exact Or.inr (Or.inr (Or.inl a))
    · rw [a, fl'] at fU; exact absurd fU hQ
    · rw [a] at fU; exact absurd fU hQ
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inr a))
  have g1 := ev1.fne
  have g2 := ev2.fne
  rcases mem U1 U1' h1 h1' e1 f1 f1' with rfl | rfl | rfl | rfl <;>
  rcases mem U2 U2' h2 h2' e2 f2 f2' with rfl | rfl | rfl | rfl <;>
  rcases mem U3 U3' h3 h3' e3 f3 f3' with rfl | rfl | rfl | rfl <;>
  first
  | exact n12 rfl | exact n13 rfl | exact n23 rfl
  | exact g1 (f1.trans f2.symm) | exact g1 (f2.trans f1.symm)
  | exact g1 (f1.trans f3.symm) | exact g1 (f3.trans f1.symm)
  | exact g1 (f2.trans f3.symm) | exact g1 (f3.trans f2.symm)
  | exact g2 (f1.trans f2.symm) | exact g2 (f2.trans f1.symm)
  | exact g2 (f1.trans f3.symm) | exact g2 (f3.trans f1.symm)
  | exact g2 (f2.trans f3.symm) | exact g2 (f3.trans f2.symm)

/-- **The main configuration is impossible** (see the module docstring). -/
theorem main_cfg {x : V} {A1 B1 A2 B2 : List V} (e1 : EvenAt G D x A1 B1) (e2 : EvenAt G D x A2 B2)
    (agree : ∀ i, i ≤ D - 1 → pos x B1 i = pos x B2 i) (fA : firstStep A1 ≠ firstStep A2)
    (dω : A1.headD x ≠ A2.headD x)
    (hK1 : ∀ U U', U ∈ nbwLE G x D → U' ∈ nbwLE G x D → U.headD x = U'.headD x →
      firstStep U = firstStep B1 → firstStep U' = firstStep A1 → U = B1)
    (hK2 : ∀ U U', U ∈ nbwLE G x D → U' ∈ nbwLE G x D → U.headD x = U'.headD x →
      firstStep U = firstStep B2 → firstStep U' = firstStep A2 → U = B2) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  set x' := pos x B1 (D - 1) with hx'
  set d := pos x B1 (D - 2) with hd
  have agree' : pos x B2 (D - 1) = x' := (agree (D - 1) le_rfl).symm
  have dB : ∀ {A B : List V}, EvenAt G D x A B → pos x B (D - 2) ≠ B.headD x := by
    intro A B e hh
    rw [← pos_length e.hB] at hh
    have := hg.pos_inj x e.hB le_rfl (by omega) le_rfl hh
    omega
  -- the `k`-th pair at `x'`
  have get : ∀ k, 1 ≤ k → k ≤ 3 → ∃ s, s ≠ pos x B1 (k - 1) ∧
      ((∃ U, U ∈ nbwLE G x' D ∧ firstStep U = some d ∧
        (∀ t, t ≤ D - 1 - k → pos x' U t = pos x B1 (D - 1 - t)) ∧ pos x' U (D - k) = s ∧
        ∃ U', U' ∈ nbwLE G x' D ∧ U'.headD x' = U.headD x' ∧ firstStep U' ≠ some d) ∨
      (k = 2 ∧ D = 5 ∧ ∃ P Q, OddAt G D x' P Q ∧ firstStep P ≠ some d ∧ firstStep Q ≠ some d)) := by
    intro k hk1 hk3
    have a0 : G.Adj (pos x B1 k) (pos x B1 (k - 1)) := by
      have := adj_pos e1.hB (show k - 1 < D by omega)
      rw [show k - 1 + 1 = k by omega] at this; exact this.symm
    have a2 : G.Adj (pos x B1 k) (pos x B1 (k + 1)) := adj_pos e1.hB (by omega)
    have dn := Gir.pos_pred_ne_succ e1.hB hk1 (show k + 1 ≤ D by omega)
    obtain ⟨s, hs, ns0, ns2⟩ := third_nb h.cubic a0 a2 dn
    refine ⟨s, ns0, ?_⟩
    have hs2 : G.Adj (pos x B2 k) s := by rw [← agree k (by omega)]; exact hs
    have r1 := h.far e1 hK1 hk1 (by omega) hs ns2 ns0
    have r2 := h.far e2 hK2 hk1 (by omega) hs2 (by rw [← agree (k + 1) (by omega)]; exact ns2)
      (by rw [← agree (k - 1) (by omega)]; exact ns0)
    rw [agree', ← agree (D - 2) (by omega)] at r2
    rcases r1 with ⟨U, U', hU, hU', eU, fU, fU', pU, pUs⟩ |
      ⟨Uo, Uo', σ, hUo, hUo', eUo, fUU, eσ, aσ, n1, n2, d1⟩
    · left
      refine ⟨U, hU, fU, pU, pUs, U', hU', eU.symm, ?_⟩
      rw [fU']; simpa using (dB e1).symm
    rcases r2 with ⟨U, U', hU, hU', eU, fU, fU', pU, pUs⟩ |
      ⟨Vo, Vo', σ', hVo, hVo', eVo, fVV, eσ', aσ', n1', n2', d2⟩
    · left
      refine ⟨U, hU, fU, fun t ht => by rw [pU t ht]; exact (agree _ (by omega)).symm, pUs, U', hU',
        eU.symm, ?_⟩
      rw [fU', hd, agree (D - 2) (by omega)]; simpa using (dB e2).symm
    · right
      exact h.both_odd e1 e2 agree fA dω hk1 (by omega) hUo hUo' eUo fUU eσ aσ n1 n2 d1 hVo hVo'
        eVo fVV eσ' aσ' n1' n2' d2
  -- `D1` and `D2` at `x'`
  obtain ⟨F1, Bk1, eF1, -, -, pBk1, pBkA1, fF1, fBk1⟩ := e1.shiftN hg (D - 1) (by omega) le_rfl
  obtain ⟨F2, Bk2, eF2, -, -, pBk2, pBkA2, fF2, fBk2⟩ := e2.shiftN hg (D - 1) (by omega) le_rfl
  rw [agree'] at eF2 pBk2 pBkA2
  rw [show D - 1 - 1 = D - 2 by omega] at fBk1 fBk2
  rw [← agree (D - 2) (by omega)] at fBk2
  have qD1 : pos x' Bk1 D = pos x A1 1 := by
    have := pBkA1 1 (by omega); rwa [show D - 1 + 1 = D by omega] at this
  have qD2 : pos x' Bk2 D = pos x A2 1 := by
    have := pBkA2 1 (by omega); rwa [show D - 1 + 1 = D by omega] at this
  have gF1 : firstStep F1 ≠ some d := by
    rw [fF1, show D - 1 + 1 = D by omega, pos_length e1.hB]; simpa using (dB e1).symm
  have gF2 : firstStep F2 ≠ some d := by
    rw [fF2, show D - 1 + 1 = D by omega, pos_length e2.hB, hd, agree (D - 2) (by omega)]
    simpa using (dB e2).symm
  have nBk : Bk1 ≠ Bk2 := by
    intro e
    have : pos x' Bk1 D = pos x' Bk2 D := by rw [e]
    rw [qD1, qD2] at this
    exact fA (by rw [firstStep_pos_one e1.hA (by omega), firstStep_pos_one e2.hA (by omega), this])
  have nUB : ∀ k U s, 1 ≤ k → k ≤ 3 → pos x' U (D - k) = s → s ≠ pos x B1 (k - 1) →
      U ≠ Bk1 ∧ U ≠ Bk2 := by
    intro k U s hk1 hk3 hU hs
    constructor
    · rintro rfl; rw [pBk1 _ (by omega), show D - 1 - (D - k) = k - 1 by omega] at hU
      exact hs hU.symm
    · rintro rfl; rw [pBk2 _ (by omega), show D - 1 - (D - k) = k - 1 by omega,
        ← agree _ (by omega)] at hU
      exact hs hU.symm
  have nUU : ∀ k l U W s, k < l → l ≤ 3 → (∀ t, t ≤ D - 1 - k → pos x' U t = pos x B1 (D - 1 - t)) →
      pos x' W (D - l) = s → s ≠ pos x B1 (l - 1) → U ≠ W := by
    intro k l U W s hkl hl pU hW hs e
    rw [← e, pU _ (by omega), show D - 1 - (D - l) = l - 1 by omega] at hW
    exact hs hW.symm
  obtain ⟨s1, ns1, r1⟩ := get 1 le_rfl (by norm_num)
  obtain ⟨s3, ns3, r3⟩ := get 3 (by norm_num) le_rfl
  obtain ⟨s2, ns2, r2⟩ := get 2 (by norm_num) (by norm_num)
  rcases r1 with ⟨U1, hU1, fU1, pU1, sU1, U1', hU1', eU1, fU1'⟩ | ⟨h1, -⟩
  swap; · omega
  rcases r3 with ⟨U3, hU3, fU3, pU3, sU3, U3', hU3', eU3, fU3'⟩ | ⟨h3, -⟩
  swap; · omega
  obtain ⟨n1a, n1b⟩ := nUB 1 U1 s1 le_rfl (by norm_num) sU1 ns1
  obtain ⟨n3a, n3b⟩ := nUB 3 U3 s3 (by norm_num) le_rfl sU3 ns3
  have n13 := nUU 1 3 U1 U3 s3 (by norm_num) le_rfl pU1 sU3 ns3
  rcases r2 with ⟨U2, hU2, fU2, pU2, sU2, U2', hU2', eU2, fU2'⟩ | ⟨-, -, P, Q, O, fP, fQ⟩
  · obtain ⟨n2a, n2b⟩ := nUB 2 U2 s2 (by norm_num) (by norm_num) sU2 ns2
    have n12 := nUU 1 2 U1 U2 s2 (by norm_num) (by norm_num) pU1 sU2 ns2
    have n23 := nUU 2 3 U2 U3 s3 (by norm_num) le_rfl pU2 sU3 ns3
    have hc : #({U1, U2, U3, Bk1, Bk2} : Finset (List V)) = 5 := by
      rw [card_insert_of_notMem (by simp [n12, n13, n1a, n1b]),
        card_insert_of_notMem (by simp [n23, n2a, n2b]),
        card_insert_of_notMem (by simp [n3a, n3b]), card_pair nBk]
    have := h.pairs_le x' (some d) {U1, U2, U3, Bk1, Bk2} (by
      intro U hU
      simp only [mem_insert, mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hU1, fU1, U1', hU1', eU1, fU1'⟩
      · exact ⟨hU2, fU2, U2', hU2', eU2, fU2'⟩
      · exact ⟨hU3, fU3, U3', hU3', eU3, fU3'⟩
      · exact ⟨mem_nbwLE eF1.hB le_rfl, fBk1, F1, mem_nbwLE eF1.hA le_rfl, eF1.he, gF1⟩
      · exact ⟨mem_nbwLE eF2.hB le_rfl, fBk2, F2, mem_nbwLE eF2.hA le_rfl, eF2.he, gF2⟩)
    omega
  · exact h.three_i O fP fQ hU1 hU1' eU1.symm fU1 fU1'
      (mem_nbwLE eF1.hB le_rfl) (mem_nbwLE eF1.hA le_rfl) eF1.he.symm fBk1 gF1
      (mem_nbwLE eF2.hB le_rfl) (mem_nbwLE eF2.hA le_rfl) eF2.he.symm fBk2 gF2 n1a n1b nBk

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
