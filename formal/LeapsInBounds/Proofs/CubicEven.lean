module

public import LeapsInBounds.Proofs.CubicNoOdd
import Mathlib.Tactic

/-!
# Section 4 tools: witness counting

With no `(2D-1)`-cycles (`no_odd`), the Intersection Lemma at a vertex `α` of a `2D`-cycle, with the
third neighbour `s` of `α`, always produces a pair of walks at a vertex of the cycle on one of its two
arcs, one walk of which follows that arc back to `α` and then goes to `s` (a *witness*): `far_core`.
`walks_le8`: at most `8` walks from a vertex belong to pairs. `split_count`: counting sources that each
give a witness at one of two vertices.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sources each giving a witness at one of two vertices: their number is at most the number of
possible witnesses. -/
theorem split_count {ι : Type*} [Fintype ι] {β : Type*} [Inhabited β] (P Q : ι → β → Prop)
    (hPQ : ∀ i, (∃ U, P i U) ∨ (∃ U, Q i U))
    (injP : ∀ i j U, P i U → P j U → i = j) (injQ : ∀ i j U, Q i U → Q j U → i = j)
    (Sx Sy : Finset β) (hP : ∀ i U, P i U → U ∈ Sx) (hQ : ∀ i U, Q i U → U ∈ Sy) :
    Fintype.card ι ≤ #Sx + #Sy := by
  classical
  set A := univ.filter (fun i => ∃ U, P i U) with hA
  let g : ι → β := fun i => if hi : ∃ U, P i U then Classical.choose hi else default
  let g' : ι → β := fun i => if hi : ∃ U, Q i U then Classical.choose hi else default
  have gP : ∀ i, (∃ U, P i U) → P i (g i) := by
    intro i hi; simp only [g, dite_eq_left]; rw [dif_pos hi]; exact Classical.choose_spec hi
  have gQ : ∀ i, (∃ U, Q i U) → Q i (g' i) := by
    intro i hi; simp only [g', dif_pos hi]; exact Classical.choose_spec hi
  have c1 : #A ≤ #Sx := by
    apply card_le_card_of_injOn g
    · intro i hi
      exact hP i _ (gP i (mem_filter.mp hi).2)
    · intro i hi j hj e
      have pi := gP i (mem_filter.mp hi).2
      have pj := gP j (mem_filter.mp hj).2
      rw [← e] at pj
      exact injP i j _ pi pj
  have hB : ∀ i ∈ univ \ A, ∃ U, Q i U := by
    intro i hi
    have : ¬ ∃ U, P i U := fun h' => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h'⟩)
    exact (hPQ i).resolve_left this
  have c2 : #(univ \ A) ≤ #Sy := by
    apply card_le_card_of_injOn g'
    · intro i hi
      exact hQ i _ (gQ i (hB i hi))
    · intro i hi j hj e
      have pi := gQ i (hB i hi)
      have pj := gQ j (hB j hj)
      rw [← e] at pj
      exact injQ i j _ pi pj
  have := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at this
  omega

namespace Frame

variable {D : ℕ} (h : Frame G D)
include h

/-- A pair at `pos X p` from a walk `W` leaving `α` along `s` (witness construction). -/
theorem mkpair {α s : V} {X W T : List V} (hX : X ∈ nbw G α D) (nX : firstStep X ≠ some s)
    {p j n : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ D - 1) (hW : W ∈ nbw G α j) (hj : j ≤ D)
    (fW : firstStep W = some s) (has : G.Adj α s) (hT : T ∈ nbw G (pos α X p) n) (hn1 : 1 ≤ n)
    (hn : n ≤ D - p) (fT : firstStep T ≠ some (pos α X (p - 1)))
    (eT : T.headD (pos α X p) = W.headD α) :
    ∃ U U', U ∈ nbwLE G (pos α X p) D ∧ U' ∈ nbwLE G (pos α X p) D ∧
      U'.headD (pos α X p) = U.headD (pos α X p) ∧ U' ≠ U ∧
      (∀ t, t ≤ p → pos (pos α X p) U t = pos α X (p - t)) ∧ pos (pos α X p) U (p + 1) = s := by
  have hg := h.gir
  have hD := h.five_le
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [mem_nbw_zero.mp hW] at fW
    have : α = s := by simpa [firstStep] using fW
    exact absurd this has.ne
  obtain ⟨S1, hS1, eS1, pS1⟩ := rseg hX (i := 0) (j := p) (by omega) (by omega)
  simp only [Nat.sub_zero] at hS1 pS1
  rw [pos_zero hX] at eS1
  have hW' : W ∈ nbw G (S1.headD (pos α X p)) j := by rw [eS1]; exact hW
  have pX1 : pos α X 1 ≠ s := by
    intro e; apply nX; rw [firstStep_pos_one hX (by omega), e]
  obtain ⟨R, hR, eR, pR1, pR2⟩ := join hS1 hW' (fun _ _ => by
    rw [fW, pS1 _ (by omega), show p - (p - 1) = 1 by omega]; simpa using Ne.symm pX1)
  rw [eS1] at eR pR2
  have fR : firstStep R = some (pos α X (p - 1)) := by
    rw [firstStep_pos_one hR (by omega), pR1 1 hp1, pS1 1 hp1]
  obtain ⟨U1, U2, k1, k2, hU1, hU2, hUe, fU1, fU2, hk1', hk2', hkk, a1, -⟩ :=
    hg.pair_of_meet' (pos α X p) _ (p + j) n R T le_rfl hR hT (by omega) hn1 (by omega)
      (by rw [eR, eT]) (by rw [fR]; exact Ne.symm fT)
  refine ⟨U1, U2, hU1, hU2, hUe.symm, fun e => ?_, fun t ht => ?_, ?_⟩
  · exact fT (by rw [← fU2, e, fU1, fR])
  · rw [a1 t (by omega) (by omega), pR1 t ht, pS1 t ht]
  · rw [a1 (p + 1) (by omega) (by omega), pR2 1 (by omega)]
    have := firstStep_pos_one hW (by omega); rw [fW] at this; exact (Option.some.inj this).symm

end Frame

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- **At most eight walks from a vertex belong to pairs.** -/
theorem walks_le8 (v : V) (S : Finset (List V))
    (hS : ∀ U ∈ S, U ∈ nbwLE G v D ∧ ∃ U', U' ∈ nbwLE G v D ∧ U'.headD v = U.headD v ∧ U' ≠ U) :
    #S ≤ 8 := by
  classical
  set E := S.image (fun U => U.headD v) with hE
  have hm : ∀ w ∈ E, (2 : ℤ) ≤ mult (G := G) v D w ∧
      (#(S.filter (fun U => U.headD v = w)) : ℤ) ≤ mult (G := G) v D w := by
    intro w hw
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hw
    obtain ⟨hU1, U', hU', eU', nU'⟩ := hS U hU
    constructor
    · exact_mod_cast two_le_mult hU1 hU' (Ne.symm nU') rfl eU'
    · have hsub : S.filter (fun W => W.headD v = U.headD v) ⊆
          (nbwLE G v D).filter (fun l => l.headD v = U.headD v) := fun l hl => by
        obtain ⟨hlS, hle⟩ := mem_filter.mp hl
        exact mem_filter.mpr ⟨(hS l hlS).1, hle⟩
      exact_mod_cast card_le_card hsub
  have hsum : (#S : ℤ) = ∑ w ∈ E, (#(S.filter (fun U => U.headD v = w)) : ℤ) := by
    rw [card_eq_sum_card_image (fun U => U.headD v) S]; push_cast; rfl
  have hb := h.budget v E
  have h1 : (#S : ℤ) ≤ ∑ w ∈ E, (mult (G := G) v D w : ℤ) := by
    rw [hsum]; exact sum_le_sum (fun w hw => (hm w hw).2)
  have h2 : (#E : ℤ) ≤ ∑ w ∈ E, ((mult (G := G) v D w : ℤ) - 1) := by
    rw [card_eq_sum_ones]; push_cast
    exact sum_le_sum (fun w hw => by have := (hm w hw).1; linarith)
  have h3 : ∑ w ∈ E, (mult (G := G) v D w : ℤ) =
      ∑ w ∈ E, ((mult (G := G) v D w : ℤ) - 1) + #E := by
    rw [sum_sub_distrib]; simp
  have : (#S : ℤ) ≤ 8 := by linarith
  exact_mod_cast this

/-- **The Intersection Lemma without odd cycles**: a witness at `pos F m` or at `pos Bk k`. -/
theorem far_core {α s : V} {F Bk : List V} (e : EvenAt G D α F Bk) (has : G.Adj α s)
    (nF : firstStep F ≠ some s) (nB : firstStep Bk ≠ some s) {m k : ℕ} (hm1 : 1 ≤ m)
    (hm : m ≤ D - 1) (hk1 : 1 ≤ k) (hk : k ≤ D - 1) :
    (∃ U U', U ∈ nbwLE G (pos α F m) D ∧ U' ∈ nbwLE G (pos α F m) D ∧
      U'.headD (pos α F m) = U.headD (pos α F m) ∧ U' ≠ U ∧
      (∀ t, t ≤ m → pos (pos α F m) U t = pos α F (m - t)) ∧ pos (pos α F m) U (m + 1) = s) ∨
    (∃ U U', U ∈ nbwLE G (pos α Bk k) D ∧ U' ∈ nbwLE G (pos α Bk k) D ∧
      U'.headD (pos α Bk k) = U.headD (pos α Bk k) ∧ U' ≠ U ∧
      (∀ t, t ≤ k → pos (pos α Bk k) U t = pos α Bk (k - t)) ∧ pos (pos α Bk k) U (k + 1) = s) := by
  classical
  have hg := h.gir
  have hD := h.five_le
  -- the part of `X` from position `p` to the end, as a walk
  have tailw : ∀ (X : List V), X ∈ nbw G α D → ∀ p, 1 ≤ p → p ≤ D - 1 →
      ∃ T, T ∈ nbw G (pos α X p) (D - p) ∧ T.headD (pos α X p) = X.headD α ∧
        firstStep T ≠ some (pos α X (p - 1)) := by
    intro X hX p hp1 hp
    obtain ⟨T, hT, eT, pT⟩ := seg hX (i := p) (j := D) (by omega) (le_rfl)
    refine ⟨T, hT, by rw [eT, pos_length hX], ?_⟩
    rw [firstStep_pos_one hT (by omega), pT 1 (by omega)]
    have := Gir.pos_pred_ne_succ hX hp1 (show p + 1 ≤ D by omega)
    simpa using Ne.symm this
  -- the part from `p` to `D - 1`, followed by `γ`
  have tailγ : ∀ (X : List V), X ∈ nbw G α D → ∀ p, 1 ≤ p → p ≤ D - 1 → ∀ γ : V,
      G.Adj (pos α X (D - 1)) γ → γ ≠ pos α X (D - 2) →
      ∃ T, T ∈ nbw G (pos α X p) (D - p) ∧ T.headD (pos α X p) = γ ∧
        firstStep T ≠ some (pos α X (p - 1)) := by
    intro X hX p hp1 hp γ aγ nγ
    obtain ⟨S, hS, eS, pS⟩ := seg hX (i := p) (j := D - 1) hp (by omega)
    have hT := step_cons hS (u := γ) (by rw [eS]; exact aγ) (by
      rcases Nat.lt_or_ge p (D - 1) with hlt | hge
      · have hS1 : S ∈ nbw G (pos α X p) (D - 1 - p - 1 + 1) := by
          rwa [show D - 1 - p - 1 + 1 = D - 1 - p by omega]
        rw [pred_end hS1, pS _ (by omega), show p + (D - 1 - p - 1) = D - 2 by omega]
        simpa using nγ
      · have : D - 1 - p = 0 := by omega
        rw [this, mem_nbw_zero] at hS
        rw [hS]; simp)
    refine ⟨_, by rwa [show D - 1 - p + 1 = D - p by omega] at hT, rfl, ?_⟩
    rcases Nat.lt_or_ge p (D - 1) with hlt | hge
    · rw [firstStep_cons hS (by omega), firstStep_pos_one hS (by omega), pS 1 (by omega)]
      have := Gir.pos_pred_ne_succ hX hp1 (show p + 1 ≤ D by omega)
      simpa using Ne.symm this
    · have : D - 1 - p = 0 := by omega
      rw [this, mem_nbw_zero] at hS
      rw [hS, show p - 1 = D - 2 by omega]
      simpa [firstStep] using nγ
  by_cases hθ : ∃ j W, W ∈ nbw G α j ∧ j ≤ D ∧ W.headD α = F.headD α ∧ firstStep W = some s
  · obtain ⟨j, W, hW, hj, eW, fW⟩ := hθ
    obtain ⟨T, hT, eT, fT⟩ := tailw Bk e.hB k hk1 hk
    exact Or.inr (h.frame.mkpair e.hB nB hk1 hk hW hj fW has hT (by omega) le_rfl fT
      (by rw [eT, eW, e.he]))
  push Not at hθ
  have noθ : ∀ j W, W ∈ nbw G α j → j ≤ D → W.headD α = F.headD α → firstStep W ≠ some s :=
    fun j W hW hj eW fW => hθ j W hW hj eW fW
  have odd1 : ∀ (X : List V), X ∈ nbw G α D → firstStep X ≠ some s → ∀ W, W ∈ nbw G α D →
      firstStep W = some s → W.headD α = pos α X (D - 1) → False := by
    intro X hX nX W hW fW eW
    obtain ⟨hP, eP⟩ := prefix_mem_nbw hX (show D - 1 ≤ D by omega)
    obtain ⟨o, -, -⟩ := oddAt_of_pair hg hP hW (by rw [eP, eW])
      (by rw [firstStep_prefix hX (by omega) (by omega), fW]; exact nX)
    exact h.no_odd o
  rcases h.frame.intersection' e.hA e.hB rfl e.he.symm e.fne has nF nB noθ with
    ⟨W, hW, fW, eW | eW⟩ | ⟨W, hW, fW, ⟨aW, -, nW2⟩ | ⟨aW, -, nW2⟩⟩ |
      ⟨U, U', -, hU, hU', eU, fUU, -, -, -⟩
  · exact (odd1 F e.hA nF W hW fW eW).elim
  · exact (odd1 Bk e.hB nB W hW fW eW).elim
  · obtain ⟨T, hT, eT, fT⟩ := tailγ F e.hA m hm1 hm _ aW.symm nW2
    exact Or.inl (h.frame.mkpair e.hA nF hm1 hm hW le_rfl fW has hT (by omega) le_rfl fT eT)
  · obtain ⟨T, hT, eT, fT⟩ := tailγ Bk e.hB k hk1 hk _ aW.symm nW2
    exact Or.inr (h.frame.mkpair e.hB nB hk1 hk hW le_rfl fW has hT (by omega) le_rfl fT eT)
  · obtain ⟨o, -, -⟩ := oddAt_of_pair hg hU hU' eU fUU
    exact (h.no_odd o).elim

/-- Walks from `v` that belong to pairs, minus a set `B` of such walks: at most `8 - #B`. -/
theorem free_le {v : V} (B : Finset (List V))
    (hB : ∀ U ∈ B, U ∈ nbwLE G v D ∧ ∃ U', U' ∈ nbwLE G v D ∧ U'.headD v = U.headD v ∧ U' ≠ U) :
    #(((nbwLE G v D).filter (fun U => ∃ U', U' ∈ nbwLE G v D ∧ U'.headD v = U.headD v ∧ U' ≠ U)) \ B)
      + #B ≤ 8 := by
  classical
  have c := h.walks_le8 v ((nbwLE G v D).filter
    (fun U => ∃ U', U' ∈ nbwLE G v D ∧ U'.headD v = U.headD v ∧ U' ≠ U))
    (fun U hU => mem_filter.mp hU)
  have sub : B ⊆ (nbwLE G v D).filter
      (fun U => ∃ U', U' ∈ nbwLE G v D ∧ U'.headD v = U.headD v ∧ U' ≠ U) :=
    fun U hU => mem_filter.mpr (hB U hU)
  rw [card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

/-- **[MPV] Prop 4.1, without odd cycles: no `Θ_D`.** -/
theorem no_theta_even {x : V} {P1 P2 P3 : List V} (h1 : P1 ∈ nbw G x D) (h2 : P2 ∈ nbw G x D)
    (h3 : P3 ∈ nbw G x D) (e12 : P1.headD x = P2.headD x) (e13 : P1.headD x = P3.headD x)
    (f12 : firstStep P1 ≠ firstStep P2) (f13 : firstStep P1 ≠ firstStep P3)
    (f23 : firstStep P2 ≠ firstStep P3) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  set y := P1.headD x with hy
  let Pth : Fin 3 → List V := ![P1, P2, P3]
  let Oth : Fin 3 → List V := ![P2, P3, P1]
  have hP : ∀ i, Pth i ∈ nbw G x D := by intro i; fin_cases i <;> assumption
  have hO : ∀ i, Oth i ∈ nbw G x D := by intro i; fin_cases i <;> assumption
  have eP : ∀ i, (Pth i).headD x = y := by
    intro i; fin_cases i
    · rfl
    · exact e12.symm
    · exact e13.symm
  have eO : ∀ i, (Oth i).headD x = y := by
    intro i; fin_cases i
    · exact e12.symm
    · exact e13.symm
    · rfl
  have fPO : ∀ i, firstStep (Oth i) ≠ firstStep (Pth i) := by
    intro i; fin_cases i
    · exact Ne.symm f12
    · exact Ne.symm f23
    · exact f13
  have fPP : ∀ i i', i ≠ i' → firstStep (Pth i) ≠ firstStep (Pth i') := by
    intro i i' hii; fin_cases i <;> fin_cases i' <;> simp_all [Pth] <;> first
      | exact f12 | exact f13 | exact f23 | exact Ne.symm f12 | exact Ne.symm f13 | exact Ne.symm f23
  have p1 : ∀ i i', pos x (Pth i) 1 = pos x (Pth i') 1 → i = i' := by
    intro i i' e; by_contra hii; apply fPP i i' hii
    rw [firstStep_pos_one (hP i) (by omega), firstStep_pos_one (hP i') (by omega), e]
  have dPP : ∀ i i', pos x (Pth i) (D - 1) = pos x (Pth i') (D - 1) → i = i' := by
    intro i i' e; by_contra hii
    have hne : Pth i ≠ Pth i' := fun h' => fPP i i' hii (by rw [h'])
    have := hg.pred_ne x (hP i) (hP i') le_rfl le_rfl (by rw [eP, eP]) hne
    have hi1 : Pth i ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact hP i
    have hi2 : Pth i' ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact hP i'
    rw [pred_end hi1, pred_end hi2, e] at this
    exact this rfl
  have ev : ∀ i, EvenAt G D x (Oth i) (Pth i) := fun i => ⟨hO i, hP i, by rw [eO, eP], fPO i⟩
  -- the third neighbours along the paths
  have offs : ∀ (i : Fin 3) (j : Fin 4), ∃ s, G.Adj (pos x (Pth i) (j.val + 1)) s ∧
      s ≠ pos x (Pth i) j.val ∧ s ≠ pos x (Pth i) (j.val + 1 + 1) := by
    intro i j
    have hj := j.isLt
    have a0 : G.Adj (pos x (Pth i) (j.val + 1)) (pos x (Pth i) j.val) :=
      (adj_pos (hP i) (show j.val < D by omega)).symm
    have a2 : G.Adj (pos x (Pth i) (j.val + 1)) (pos x (Pth i) (j.val + 1 + 1)) :=
      adj_pos (hP i) (show j.val + 1 < D by omega)
    have dn := Gir.pos_pred_ne_succ (hP i) (show 1 ≤ j.val + 1 by omega) (show j.val + 1 + 1 ≤ D by omega)
    rw [Nat.add_sub_cancel] at dn
    exact third_nb h.cubic a0 a2 dn
  choose sf hsf using offs
  -- witnesses at `x` and at `y`
  let Wx : Fin 3 × Fin 4 → List V → Prop := fun ij U => U ∈ nbwLE G x D ∧
    (∃ U', U' ∈ nbwLE G x D ∧ U'.headD x = U.headD x ∧ U' ≠ U) ∧
    (∀ t, t ≤ ij.2.val + 1 → pos x U t = pos x (Pth ij.1) t) ∧
    pos x U (ij.2.val + 1 + 1) = sf ij.1 ij.2
  let Wy : Fin 3 × Fin 4 → List V → Prop := fun ij U => U ∈ nbwLE G y D ∧
    (∃ U', U' ∈ nbwLE G y D ∧ U'.headD y = U.headD y ∧ U' ≠ U) ∧
    (∀ t, t ≤ D - (ij.2.val + 1) → pos y U t = pos x (Pth ij.1) (D - t)) ∧
    pos y U (D - (ij.2.val + 1) + 1) = sf ij.1 ij.2
  have src : ∀ ij, (∃ U, Wx ij U) ∨ (∃ U, Wy ij U) := by
    rintro ⟨i, j⟩
    have hj := j.isLt
    obtain ⟨F, Bk, e', pF, -, pBk, -, fF, fBk⟩ := (ev i).shiftN hg (j.val + 1) (by omega) (by omega)
    obtain ⟨has, n0, n2⟩ := hsf i j
    rcases h.far_core e' has (by rw [fF]; simpa using Ne.symm n2)
      (by rw [fBk, Nat.add_sub_cancel]; simpa using Ne.symm n0) (m := D - (j.val + 1))
      (k := j.val + 1) (by omega) (by omega) (by omega) (by omega) with
      ⟨U, U', hU, hU', eU, nU, pU, sU⟩ | ⟨U, U', hU, hU', eU, nU, pU, sU⟩
    · right
      have ey : pos (pos x (Pth i) (j.val + 1)) F (D - (j.val + 1)) = y := by
        rw [pF _ (by omega), show j.val + 1 + (D - (j.val + 1)) = D by omega, pos_length (hP i), eP]
      rw [ey] at hU hU' eU pU sU
      refine ⟨U, hU, ⟨U', hU', eU, nU⟩, fun t ht => ?_, sU⟩
      dsimp only at ht ⊢
      rw [pU t ht, pF _ (by omega)]; congr 1; omega
    · left
      have ex : pos (pos x (Pth i) (j.val + 1)) Bk (j.val + 1) = x := by
        rw [pBk _ le_rfl, Nat.sub_self, pos_zero (hP i)]
      rw [ex] at hU hU' eU pU sU
      refine ⟨U, hU, ⟨U', hU', eU, nU⟩, fun t ht => ?_, sU⟩
      dsimp only at ht ⊢
      rw [pU t ht, pBk _ (by omega)]; congr 1; omega
  have injx : ∀ ij ij' U, Wx ij U → Wx ij' U → ij = ij' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ U ⟨-, -, p, s⟩ ⟨-, -, p', s'⟩
    simp only at p s p' s'
    have hii : i = i' := p1 i i' (by rw [← p 1 (by omega), p' 1 (by omega)])
    subst hii
    rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
    · exfalso; rw [p' _ (by omega)] at s; exact (hsf i j).2.2 s.symm
    · exact Prod.ext rfl (Fin.ext heq)
    · exfalso; rw [p _ (by omega)] at s'; exact (hsf i j').2.2 s'.symm
  have injy : ∀ ij ij' U, Wy ij U → Wy ij' U → ij = ij' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ U ⟨-, -, p, s⟩ ⟨-, -, p', s'⟩
    simp only at p s p' s'
    have hj := j.isLt
    have hj' := j'.isLt
    have hii : i = i' := dPP i i' (by rw [← p 1 (by omega), p' 1 (by omega)])
    subst hii
    rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
    · exfalso; rw [p _ (by omega), show D - (D - (j'.val + 1) + 1) = j'.val by omega] at s'
      exact (hsf i j').2.1 s'.symm
    · exact Prod.ext rfl (Fin.ext heq)
    · exfalso; rw [p' _ (by omega), show D - (D - (j.val + 1) + 1) = j.val by omega] at s
      exact (hsf i j).2.1 s.symm
  -- the known walks at `x` and at `y`
  have injP : Function.Injective Pth := fun i i' e => p1 i i' (by rw [e])
  have hRev : ∀ i, (Pth i).reverse ∈ nbw G y D ∧ (Pth i).reverse.headD y = x := by
    intro i; have := reverse_mem_nbw (hP i); rwa [eP] at this
  have injR : Function.Injective (fun i => (Pth i).reverse) :=
    fun i i' e => injP (List.reverse_injective e)
  have bx := h.free_le (v := x) (univ.image Pth) (by
    intro U hU
    obtain ⟨i, -, rfl⟩ := mem_image.mp hU
    refine ⟨mem_nbwLE (hP i) le_rfl, Pth (i + 1), mem_nbwLE (hP _) le_rfl, by rw [eP, eP], ?_⟩
    intro e; have := injP e; fin_cases i <;> simp at this)
  have by' := h.free_le (v := y) (univ.image (fun i => (Pth i).reverse)) (by
    intro U hU
    obtain ⟨i, -, rfl⟩ := mem_image.mp hU
    refine ⟨mem_nbwLE (hRev i).1 le_rfl, (Pth (i + 1)).reverse, mem_nbwLE (hRev _).1 le_rfl,
      by rw [(hRev _).2, (hRev _).2], ?_⟩
    intro e; have := injR e; fin_cases i <;> simp at this)
  rw [card_image_of_injective _ injP, card_univ, Fintype.card_fin] at bx
  rw [card_image_of_injective _ injR, card_univ, Fintype.card_fin] at by'
  have key := split_count Wx Wy src injx injy
    (((nbwLE G x D).filter (fun U => ∃ U', U' ∈ nbwLE G x D ∧ U'.headD x = U.headD x ∧ U' ≠ U)) \
      univ.image Pth)
    (((nbwLE G y D).filter (fun U => ∃ U', U' ∈ nbwLE G y D ∧ U'.headD y = U.headD y ∧ U' ≠ U)) \
      univ.image (fun i => (Pth i).reverse)) (fun ij U hW => by
      obtain ⟨hU, pr, p, s⟩ := hW
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hU, pr⟩, fun hm => ?_⟩
      obtain ⟨i', -, rfl⟩ := mem_image.mp hm
      have hj := ij.2.isLt
      by_cases hii : i' = ij.1
      · subst hii; exact (hsf _ _).2.2 (by rw [← s])
      · exact hii (p1 _ _ (by rw [← p 1 (by omega)])))
    (fun ij U hW => by
      obtain ⟨hU, pr, p, s⟩ := hW
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hU, pr⟩, fun hm => ?_⟩
      obtain ⟨i', -, e⟩ := mem_image.mp hm
      have hj := ij.2.isLt
      have pr' : ∀ t, t ≤ D → pos y (Pth i').reverse t = pos x (Pth i') (D - t) := by
        intro t ht; have := pos_reverse (hP i') ht; rwa [eP] at this
      by_cases hii : i' = ij.1
      · subst hii
        rw [← e, pr' _ (by omega), show D - (D - (ij.2.val + 1) + 1) = ij.2.val by omega] at s
        exact (hsf _ _).2.1 s.symm
      · exact hii (dPP _ _ (by rw [← pr' 1 (by omega), e, p 1 (by omega)])))
  simp only [Fintype.card_prod, Fintype.card_fin] at key
  omega

/-- Sources on the arc `B` (shared part): a witness at `x` or at `pos B (D-1)`. -/
theorem srcB_gen {x : V} {A B : List V} (e : EvenAt G D x A B) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k + 2 ≤ D) {s : V} (has : G.Adj (pos x B k) s) (n0 : s ≠ pos x B (k - 1))
    (n2 : s ≠ pos x B (k + 1)) :
    (∃ U U', U ∈ nbwLE G x D ∧ U' ∈ nbwLE G x D ∧ U'.headD x = U.headD x ∧ U' ≠ U ∧
      (∀ t, t ≤ k → pos x U t = pos x B t) ∧ pos x U (k + 1) = s) ∨
    (∃ U U', U ∈ nbwLE G (pos x B (D - 1)) D ∧ U' ∈ nbwLE G (pos x B (D - 1)) D ∧
      U'.headD (pos x B (D - 1)) = U.headD (pos x B (D - 1)) ∧ U' ≠ U ∧
      (∀ t, t ≤ D - 1 - k → pos (pos x B (D - 1)) U t = pos x B (D - 1 - t)) ∧
      pos (pos x B (D - 1)) U (D - k) = s) := by
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨F, Bk, e', pF, -, pBk, -, fF, fBk⟩ := e.shiftN hg k hk1 (by omega)
  rcases h.far_core e' has (by rw [fF]; simpa using Ne.symm n2) (by rw [fBk]; simpa using Ne.symm n0)
    (m := D - 1 - k) (k := k) (by omega) (by omega) hk1 (by omega) with
    ⟨U, U', hU, hU', eU, nU, pU, sU⟩ | ⟨U, U', hU, hU', eU, nU, pU, sU⟩
  · right
    have ey : pos (pos x B k) F (D - 1 - k) = pos x B (D - 1) := by
      rw [pF _ (by omega), show k + (D - 1 - k) = D - 1 by omega]
    rw [ey] at hU hU' eU pU sU
    refine ⟨U, U', hU, hU', eU, nU, fun t ht => ?_, by rwa [show D - 1 - k + 1 = D - k by omega] at sU⟩
    rw [pU t ht, pF _ (by omega)]; congr 1; omega
  · left
    have ex : pos (pos x B k) Bk k = x := by rw [pBk _ le_rfl, Nat.sub_self, pos_zero e.hB]
    rw [ex] at hU hU' eU pU sU
    refine ⟨U, U', hU, hU', eU, nU, fun t ht => ?_, sU⟩
    rw [pU t ht, pBk _ (by omega)]; congr 1; omega

/-- Sources on the arc `A` (unshared part), at least `2` from `x`: a witness at `x` or at
`pos B (D-1)` (reached from `A`'s end). -/
theorem srcA_gen {x : V} {A B : List V} (e : EvenAt G D x A B) {j : ℕ} (hj2 : 2 ≤ j)
    (hj : j ≤ D - 1) {s : V} (has : G.Adj (pos x A j) s) (n0 : s ≠ pos x A (j - 1))
    (n2 : s ≠ pos x A (j + 1)) :
    (∃ U U', U ∈ nbwLE G x D ∧ U' ∈ nbwLE G x D ∧ U'.headD x = U.headD x ∧ U' ≠ U ∧
      (∀ t, t ≤ j → pos x U t = pos x A t) ∧ pos x U (j + 1) = s) ∨
    (∃ U U', U ∈ nbwLE G (pos x B (D - 1)) D ∧ U' ∈ nbwLE G (pos x B (D - 1)) D ∧
      U'.headD (pos x B (D - 1)) = U.headD (pos x B (D - 1)) ∧ U' ≠ U ∧
      (∀ t, 1 ≤ t → t ≤ D - j + 1 → pos (pos x B (D - 1)) U t = pos x A (D + 1 - t)) ∧
      pos (pos x B (D - 1)) U (D - j + 1 + 1) = s) := by
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨F, Bk, e', pF, pFA, pBk, -, fF, fBk⟩ := e.symm.shiftN hg j (by omega) hj
  rcases h.far_core e' has (by rw [fF]; simpa using Ne.symm n2) (by rw [fBk]; simpa using Ne.symm n0)
    (m := D - j + 1) (k := j) (by omega) (by omega) (by omega) hj with
    ⟨U, U', hU, hU', eU, nU, pU, sU⟩ | ⟨U, U', hU, hU', eU, nU, pU, sU⟩
  · right
    have ey : pos (pos x A j) F (D - j + 1) = pos x B (D - 1) := by
      rw [pFA 1 (by omega)]
    rw [ey] at hU hU' eU pU sU
    refine ⟨U, U', hU, hU', eU, nU, fun t ht1 ht => ?_, sU⟩
    rw [pU t ht, pF _ (by omega)]; congr 1; omega
  · left
    have ex : pos (pos x A j) Bk j = x := by rw [pBk _ le_rfl, Nat.sub_self, pos_zero e.hA]
    rw [ex] at hU hU' eU pU sU
    refine ⟨U, U', hU, hU', eU, nU, fun t ht => ?_, sU⟩
    rw [pU t ht, pBk _ (by omega)]; congr 1; omega

/-- **Two `2D`-cycles sharing a `(D-1)`-arc are impossible (no odd cycles).** -/
theorem main_even {x : V} {A1 B1 A2 B2 : List V} (e1 : EvenAt G D x A1 B1)
    (e2 : EvenAt G D x A2 B2) (agree : ∀ i, i ≤ D - 1 → pos x B1 i = pos x B2 i)
    (fA : firstStep A1 ≠ firstStep A2) (dω : A1.headD x ≠ A2.headD x) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  set x' := pos x B1 (D - 1) with hx'
  have agree' : pos x B2 (D - 1) = x' := (agree (D - 1) le_rfl).symm
  -- `D1`, `D2` seen from `x'`
  obtain ⟨Fw1, I1, ee1, pFw1, pFwA1, pI1, -, fFw1, fI1⟩ := e1.shiftN hg (D - 1) (by omega) le_rfl
  obtain ⟨Fw2, I2, ee2, pFw2, pFwA2, pI2, -, fFw2, fI2⟩ := e2.shiftN hg (D - 1) (by omega) le_rfl
  rw [agree'] at ee2 pFw2 pFwA2 pI2
  have qA1 : ∀ r, r ≤ D - 1 → pos x' Fw1 (1 + r) = pos x A1 (D - r) := fun r hr => by
    have := pFwA1 r hr; rwa [show D - (D - 1) = 1 by omega] at this
  have qA2 : ∀ r, r ≤ D - 1 → pos x' Fw2 (1 + r) = pos x A2 (D - r) := fun r hr => by
    have := pFwA2 r hr; rwa [show D - (D - 1) = 1 by omega] at this
  -- first vertices of the known walks
  have p1 : ∀ {X : List V} {j : ℕ}, X ∈ nbw G x j → 1 ≤ j → firstStep X = some (pos x X 1) :=
    fun hX hj => firstStep_pos_one hX hj
  have dA1B1 : pos x A1 1 ≠ pos x B1 1 := fun e => e1.fne (by rw [p1 e1.hA (by omega),
    p1 e1.hB (by omega), e])
  have dA2B2 : pos x A2 1 ≠ pos x B2 1 := fun e => e2.fne (by rw [p1 e2.hA (by omega),
    p1 e2.hB (by omega), e])
  have dA1A2 : pos x A1 1 ≠ pos x A2 1 := fun e => fA (by rw [p1 e1.hA (by omega),
    p1 e2.hA (by omega), e])
  have dA2B1 : pos x A2 1 ≠ pos x B1 1 := by rw [agree 1 (by omega)]; exact dA2B2
  have ω1 : pos x B1 D = A1.headD x := by rw [pos_length e1.hB, ← e1.he]
  have ω2 : pos x B2 D = A2.headD x := by rw [pos_length e2.hB, ← e2.he]
  have dI : ∀ {A B : List V}, EvenAt G D x A B → pos x B (D - 2) ≠ pos x B D := by
    intro A B e hh
    have := hg.pos_inj x e.hB le_rfl (by omega) le_rfl hh; omega
  have y1 : pos x' I1 1 = pos x B1 (D - 2) := by rw [pI1 1 (by omega), show D - 1 - 1 = D - 2 by omega]
  have y2 : pos x' I2 1 = pos x B1 (D - 2) := by
    rw [pI2 1 (by omega), show D - 1 - 1 = D - 2 by omega, ← agree (D - 2) (by omega)]
  have w1 : pos x' Fw1 1 = A1.headD x := by
    rw [pFw1 1 (by omega), show D - 1 + 1 = D by omega, ω1]
  have w2 : pos x' Fw2 1 = A2.headD x := by
    rw [pFw2 1 (by omega), show D - 1 + 1 = D by omega, ω2]
  have dIw1 : pos x B1 (D - 2) ≠ A1.headD x := by rw [← ω1]; exact dI e1
  have dIw2 : pos x B1 (D - 2) ≠ A2.headD x := by
    rw [← ω2, agree (D - 2) (by omega)]; exact dI e2
  -- the three groups of sources
  let pth : Fin 3 → List V := ![B1, A1, A2]
  let pth' : Fin 3 → List V := ![I1, Fw1, Fw2]
  let po : Fin 3 → ℕ := ![1, 2, 2]
  let qo : Fin 3 → ℕ := ![2, 1, 1]
  have hpth : ∀ g, pth g ∈ nbw G x D := by intro g; fin_cases g <;> first | exact e1.hB | exact e1.hA | exact e2.hA
  have hpth' : ∀ g, pth' g ∈ nbw G x' D := by
    intro g; fin_cases g <;> first | exact ee1.hB | exact ee1.hA | exact ee2.hA
  have f1 : ∀ g g', pos x (pth g) 1 = pos x (pth g') 1 → g = g' := by
    intro g g' e; fin_cases g <;> fin_cases g' <;> simp only [pth] at e <;> first
      | rfl | exact absurd e dA1B1.symm | exact absurd e dA1B1 | exact absurd e dA2B1
      | exact absurd e dA2B1.symm | exact absurd e dA1A2 | exact absurd e dA1A2.symm
  have f1' : ∀ g g', pos x' (pth' g) 1 = pos x' (pth' g') 1 → g = g' := by
    intro g g' e; fin_cases g <;> fin_cases g' <;> first
      | rfl
      | exact absurd (y1.symm.trans (e.trans w1)) dIw1
      | exact absurd (y1.symm.trans (e.trans w2)) dIw2
      | exact absurd (w1.symm.trans (e.trans y1)) dIw1.symm
      | exact absurd (w2.symm.trans (e.trans y1)) dIw2.symm
      | exact absurd (w1.symm.trans (e.trans w2)) dω
      | exact absurd (w2.symm.trans (e.trans w1)) dω.symm
  -- positions of the sources
  let p : Fin 3 → Fin 3 → ℕ := fun g i => i.val + po g
  let q : Fin 3 → Fin 3 → ℕ := fun g i => D - (i.val + qo g)
  have hpo : ∀ g, 1 ≤ po g ∧ po g ≤ 2 := by intro g; fin_cases g <;> decide
  have hqo : ∀ g, 1 ≤ qo g ∧ qo g ≤ 2 := by intro g; fin_cases g <;> decide
  have offs : ∀ g (i : Fin 3), ∃ s, G.Adj (pos x (pth g) (p g i)) s ∧
      s ≠ pos x (pth g) (p g i - 1) ∧ s ≠ pos x (pth g) (p g i + 1) := by
    intro g i
    have hi := i.isLt
    have hpg := hpo g
    have hp1 : 1 ≤ p g i := by show 1 ≤ i.val + po g; omega
    have hp4 : p g i ≤ 4 := by show i.val + po g ≤ 4; omega
    have a0 : G.Adj (pos x (pth g) (p g i)) (pos x (pth g) (p g i - 1)) := by
      have := adj_pos (hpth g) (show p g i - 1 < D by omega)
      rw [show p g i - 1 + 1 = p g i by omega] at this; exact this.symm
    have a2 := adj_pos (hpth g) (show p g i < D by omega)
    exact third_nb h.cubic a0 a2 (Gir.pos_pred_ne_succ (hpth g) hp1 (show p g i + 1 ≤ D by omega))
  choose sf hsf using offs
  -- witnesses
  let Wx : Fin 3 × Fin 3 → List V → Prop := fun gi U => U ∈ nbwLE G x D ∧
    (∃ U', U' ∈ nbwLE G x D ∧ U'.headD x = U.headD x ∧ U' ≠ U) ∧
    (∀ t, t ≤ p gi.1 gi.2 → pos x U t = pos x (pth gi.1) t) ∧ pos x U (p gi.1 gi.2 + 1) = sf gi.1 gi.2
  let Wy : Fin 3 × Fin 3 → List V → Prop := fun gi U => U ∈ nbwLE G x' D ∧
    (∃ U', U' ∈ nbwLE G x' D ∧ U'.headD x' = U.headD x' ∧ U' ≠ U) ∧
    (∀ t, t ≤ q gi.1 gi.2 → pos x' U t = pos x' (pth' gi.1) t) ∧
    pos x' U (q gi.1 gi.2 + 1) = sf gi.1 gi.2
  have z0 : ∀ {U : List V}, U ∈ nbwLE G x' D → pos x' U 0 = x' := by
    intro U hU; obtain ⟨j, -, hj⟩ := of_mem_nbwLE hU; exact pos_zero hj
  have src0 : ∀ i : Fin 3, (∃ U, Wx (0, i) U) ∨ (∃ U, Wy (0, i) U) := by
    intro i
    have hi := i.isLt
    obtain ⟨has, n0, n2⟩ := hsf 0 i
    rcases h.srcB_gen e1 (k := i.val + 1) (by omega) (by omega) has n0 n2 with
      ⟨U, U', hU, hU', eU, nU, pU, sU⟩ | ⟨U, U', hU, hU', eU, nU, pU, sU⟩
    · exact Or.inl ⟨U, hU, ⟨U', hU', eU, nU⟩, pU, sU⟩
    · refine Or.inr ⟨U, hU, ⟨U', hU', eU, nU⟩, fun t ht => ?_, ?_⟩
      · have ht' : t ≤ D - (i.val + 2) := ht
        show pos x' U t = pos x' I1 t
        rw [pU t (by omega), pI1 t (by omega)]
      · show pos x' U (D - (i.val + 2) + 1) = sf 0 i
        rw [show D - (i.val + 2) + 1 = D - (i.val + 1) by omega]; exact sU
  have srcA : ∀ (g : Fin 3) (A B Fw : List V), EvenAt G D x A B → pth g = A → pth' g = Fw →
      po g = 2 → qo g = 1 → pos x B (D - 1) = x' → Fw ∈ nbw G x' D →
      (∀ r, r ≤ D - 1 → pos x' Fw (1 + r) = pos x A (D - r)) →
      ∀ i : Fin 3, (∃ U, Wx (g, i) U) ∨ (∃ U, Wy (g, i) U) := by
    intro g A B Fw e hA hF hp hq hB hFw qA i
    have hi := i.isLt
    obtain ⟨has, n0, n2⟩ := hsf g i
    have pp : p g i = i.val + 2 := by show i.val + po g = _; rw [hp]
    have qq : q g i = D - (i.val + 1) := by show D - (i.val + qo g) = _; rw [hq]
    rw [pp, hA] at has n0 n2
    rcases h.srcA_gen e (j := i.val + 2) (by omega) (by omega) has n0 n2 with
      ⟨U, U', hU, hU', eU, nU, pU, sU⟩ | ⟨U, U', hU, hU', eU, nU, pU, sU⟩
    · refine Or.inl ⟨U, hU, ⟨U', hU', eU, nU⟩, fun t ht => ?_, ?_⟩
      · rw [pp] at ht; show pos x U t = pos x (pth g) t; rw [hA]; exact pU t ht
      · show pos x U (p g i + 1) = sf g i; rw [pp]; exact sU
    · rw [hB] at hU hU' eU pU sU
      refine Or.inr ⟨U, hU, ⟨U', hU', eU, nU⟩, fun t ht => ?_, ?_⟩
      · rw [qq] at ht
        show pos x' U t = pos x' (pth' g) t
        rw [hF]
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · rw [z0 hU, pos_zero hFw]
        · rw [pU t ht0 (by omega), show t = 1 + (t - 1) by omega, qA (t - 1) (by omega)]
          congr 1; omega
      · show pos x' U (q g i + 1) = sf g i
        rw [qq, show D - (i.val + 1) + 1 = D - (i.val + 2) + 1 + 1 by omega]; exact sU
  have src : ∀ gi, (∃ U, Wx gi U) ∨ (∃ U, Wy gi U) := by
    rintro ⟨g, i⟩
    fin_cases g
    · exact src0 i
    · exact srcA 1 A1 B1 Fw1 e1 rfl rfl rfl rfl rfl ee1.hA qA1 i
    · exact srcA 2 A2 B2 Fw2 e2 rfl rfl rfl rfl agree' ee2.hA qA2 i
  -- the third neighbour is not on the known walk at `x'`
  have hF4 : ∀ g i, sf g i ≠ pos x' (pth' g) (q g i + 1) := by
    intro g i
    have hi := i.isLt
    fin_cases g
    · have := (hsf 0 i).2.1
      show sf 0 i ≠ pos x' I1 (D - (i.val + 2) + 1)
      rw [pI1 _ (by omega), show D - 1 - (D - (i.val + 2) + 1) = i.val + 1 - 1 by omega]
      exact this
    · have := (hsf 1 i).2.1
      show sf 1 i ≠ pos x' Fw1 (D - (i.val + 1) + 1)
      rw [show D - (i.val + 1) + 1 = 1 + (D - (i.val + 1)) by omega, qA1 _ (by omega),
        show D - (D - (i.val + 1)) = i.val + 2 - 1 by omega]
      exact this
    · have := (hsf 2 i).2.1
      show sf 2 i ≠ pos x' Fw2 (D - (i.val + 1) + 1)
      rw [show D - (i.val + 1) + 1 = 1 + (D - (i.val + 1)) by omega, qA2 _ (by omega),
        show D - (D - (i.val + 1)) = i.val + 2 - 1 by omega]
      exact this
  -- injectivity
  have injx : ∀ gi gi' U, Wx gi U → Wx gi' U → gi = gi' := by
    rintro ⟨g, i⟩ ⟨g', i'⟩ U ⟨-, -, pa, sa⟩ ⟨-, -, pb, sb⟩
    dsimp only at pa sa pb sb
    have hpg := hpo g
    have hpg' := hpo g'
    have hi := i.isLt
    have hi' := i'.isLt
    have hgg : g = g' := f1 g g' (by
      rw [← pa 1 (by show 1 ≤ i.val + po g; omega), pb 1 (by show 1 ≤ i'.val + po g'; omega)])
    subst hgg
    have e1' : p g i = i.val + po g := rfl
    have e2' : p g i' = i'.val + po g := rfl
    rcases lt_trichotomy i.val i'.val with hlt | heq | hgt
    · exfalso; rw [pb _ (by omega)] at sa; exact (hsf g i).2.2 sa.symm
    · exact Prod.ext rfl (Fin.ext heq)
    · exfalso; rw [pa _ (by omega)] at sb; exact (hsf g i').2.2 sb.symm
  have injy : ∀ gi gi' U, Wy gi U → Wy gi' U → gi = gi' := by
    rintro ⟨g, i⟩ ⟨g', i'⟩ U ⟨-, -, pa, sa⟩ ⟨-, -, pb, sb⟩
    dsimp only at pa sa pb sb
    have hqg := hqo g
    have hqg' := hqo g'
    have hi := i.isLt
    have hi' := i'.isLt
    have hgg : g = g' := f1' g g' (by
      rw [← pa 1 (by show 1 ≤ D - (i.val + qo g); omega),
        pb 1 (by show 1 ≤ D - (i'.val + qo g'); omega)])
    subst hgg
    have e1' : q g i = D - (i.val + qo g) := rfl
    have e2' : q g i' = D - (i'.val + qo g) := rfl
    rcases lt_trichotomy i.val i'.val with hlt | heq | hgt
    · exfalso; rw [pa _ (by omega)] at sb; exact hF4 g i' sb.symm
    · exact Prod.ext rfl (Fin.ext heq)
    · exfalso; rw [pb _ (by omega)] at sa; exact hF4 g i sa.symm
  -- the known walks
  have eI1 : I1.headD x' = pos x A1 1 := by
    have := qA1 (D - 1) le_rfl
    rw [show 1 + (D - 1) = D by omega, show D - (D - 1) = 1 by omega] at this
    rw [← ee1.he, ← pos_length ee1.hA]; exact this
  have eI2 : I2.headD x' = pos x A2 1 := by
    have := qA2 (D - 1) le_rfl
    rw [show 1 + (D - 1) = D by omega, show D - (D - 1) = 1 by omega] at this
    rw [← ee2.he, ← pos_length ee2.hA]; exact this
  have aI : ∀ t, t ≤ D - 1 → pos x' I2 t = pos x' I1 t := by
    intro t ht; rw [pI1 t ht, pI2 t ht, agree _ (by omega)]
  have ne1 : ∀ {P Q : List V} {v : V}, pos v P 1 ≠ pos v Q 1 → P ≠ Q := fun hh e => hh (by rw [e])
  have nXB : B1 ≠ B2 := by
    intro e; apply dω; rw [e1.he, e2.he, e]
  have nYI : I1 ≠ I2 := by
    intro e; apply dA1A2; rw [← eI1, ← eI2, e]
  have bx := h.free_le (v := x) {B1, A1, A2, B2} (by
    intro U hU
    simp only [mem_insert, mem_singleton] at hU
    rcases hU with e | e | e | e <;> rw [e]
    · exact ⟨mem_nbwLE e1.hB le_rfl, A1, mem_nbwLE e1.hA le_rfl, e1.he, ne1 dA1B1⟩
    · exact ⟨mem_nbwLE e1.hA le_rfl, B1, mem_nbwLE e1.hB le_rfl, e1.he.symm, ne1 dA1B1.symm⟩
    · exact ⟨mem_nbwLE e2.hA le_rfl, B2, mem_nbwLE e2.hB le_rfl, e2.he.symm, ne1 dA2B2.symm⟩
    · exact ⟨mem_nbwLE e2.hB le_rfl, A2, mem_nbwLE e2.hA le_rfl, e2.he, ne1 dA2B2⟩)
  have by' := h.free_le (v := x') {I1, Fw1, Fw2, I2} (by
    intro U hU
    simp only [mem_insert, mem_singleton] at hU
    rcases hU with e | e | e | e <;> rw [e]
    · exact ⟨mem_nbwLE ee1.hB le_rfl, Fw1, mem_nbwLE ee1.hA le_rfl, ee1.he,
        ne1 (by rw [y1, w1]; exact Ne.symm dIw1)⟩
    · exact ⟨mem_nbwLE ee1.hA le_rfl, I1, mem_nbwLE ee1.hB le_rfl, ee1.he.symm,
        ne1 (by rw [y1, w1]; exact dIw1)⟩
    · exact ⟨mem_nbwLE ee2.hA le_rfl, I2, mem_nbwLE ee2.hB le_rfl, ee2.he.symm,
        ne1 (by rw [y2, w2]; exact dIw2)⟩
    · exact ⟨mem_nbwLE ee2.hB le_rfl, Fw2, mem_nbwLE ee2.hA le_rfl, ee2.he,
        ne1 (by rw [y2, w2]; exact Ne.symm dIw2)⟩)
  have n1 : B1 ≠ A1 := ne1 dA1B1.symm
  have n2 : B1 ≠ A2 := ne1 dA2B1.symm
  have n3 : A1 ≠ A2 := ne1 dA1A2
  have n4 : A1 ≠ B2 := ne1 (show pos x A1 1 ≠ pos x B2 1 by rw [← agree 1 (by omega)]; exact dA1B1)
  have n5 : A2 ≠ B2 := ne1 dA2B2
  have m1 : I1 ≠ Fw1 := ne1 (show pos x' I1 1 ≠ pos x' Fw1 1 by rw [y1, w1]; exact dIw1)
  have m2 : I1 ≠ Fw2 := ne1 (show pos x' I1 1 ≠ pos x' Fw2 1 by rw [y1, w2]; exact dIw2)
  have m3 : Fw1 ≠ Fw2 := ne1 (show pos x' Fw1 1 ≠ pos x' Fw2 1 by rw [w1, w2]; exact dω)
  have m4 : Fw1 ≠ I2 := ne1 (show pos x' Fw1 1 ≠ pos x' I2 1 by rw [w1, y2]; exact Ne.symm dIw1)
  have m5 : Fw2 ≠ I2 := ne1 (show pos x' Fw2 1 ≠ pos x' I2 1 by rw [w2, y2]; exact Ne.symm dIw2)
  have cx : #({B1, A1, A2, B2} : Finset (List V)) = 4 := by
    rw [card_insert_of_notMem (by simp [n1, n2, nXB]), card_insert_of_notMem (by simp [n3, n4]),
      card_pair n5]
  have cy : #({I1, Fw1, Fw2, I2} : Finset (List V)) = 4 := by
    rw [card_insert_of_notMem (by simp [m1, m2, nYI]), card_insert_of_notMem (by simp [m3, m4]),
      card_pair m5]
  rw [cx] at bx
  rw [cy] at by'
  have key := split_count Wx Wy src injx injy
    (((nbwLE G x D).filter (fun U => ∃ U', U' ∈ nbwLE G x D ∧ U'.headD x = U.headD x ∧ U' ≠ U)) \
      {B1, A1, A2, B2})
    (((nbwLE G x' D).filter (fun U => ∃ U', U' ∈ nbwLE G x' D ∧ U'.headD x' = U.headD x' ∧ U' ≠ U)) \
      {I1, Fw1, Fw2, I2})
    (fun gi U hW => by
      obtain ⟨hU, pr, pa, sa⟩ := hW
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hU, pr⟩, fun hm => ?_⟩
      obtain ⟨g, i⟩ := gi
      dsimp only at pa sa
      have hpg := hpo g
      have hi := i.isLt
      have h1 : 1 ≤ p g i := by show 1 ≤ i.val + po g; omega
      have hp4 : p g i ≤ 4 := by show i.val + po g ≤ 4; omega
      have viaP : ∀ g', U = pth g' → False := by
        intro g' e
        by_cases hgg : g' = g
        · subst hgg; rw [e] at sa; exact (hsf g' i).2.2 sa.symm
        · exact hgg (f1 g' g (by rw [← e, pa 1 h1]))
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with e | e | e | e
      · exact viaP 0 e
      · exact viaP 1 e
      · exact viaP 2 e
      · by_cases hg0 : g = 0
        · subst hg0
          have hp0 : p 0 i = i.val + 1 := rfl
          rw [e, ← agree _ (by omega)] at sa; exact (hsf 0 i).2.2 sa.symm
        · exact hg0 (f1 g 0 (by rw [← pa 1 h1, e]; exact (agree 1 (by omega)).symm)))
    (fun gi U hW => by
      obtain ⟨hU, pr, pa, sa⟩ := hW
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hU, pr⟩, fun hm => ?_⟩
      obtain ⟨g, i⟩ := gi
      dsimp only at pa sa
      have hqg := hqo g
      have hi := i.isLt
      have h1 : 1 ≤ q g i := by show 1 ≤ D - (i.val + qo g); omega
      have viaP : ∀ g', U = pth' g' → False := by
        intro g' e
        by_cases hgg : g' = g
        · subst hgg; rw [e] at sa; exact hF4 g' i sa.symm
        · exact hgg (f1' g' g (by rw [← e, pa 1 h1]))
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with e | e | e | e
      · exact viaP 0 e
      · exact viaP 1 e
      · exact viaP 2 e
      · by_cases hg0 : g = 0
        · subst hg0
          have hq : q 0 i + 1 ≤ D - 1 := by
            show D - (i.val + 2) + 1 ≤ D - 1; omega
          rw [e, aI _ hq] at sa; exact hF4 0 i sa.symm
        · exact hg0 (f1' g 0 (by rw [← pa 1 h1, e]; exact aI 1 (by omega))))
  simp only [Fintype.card_prod, Fintype.card_fin] at key
  omega

/-- **[MPV] Theorem 4.1: there is no cubic graph of diameter `D ≥ 5` with `M(3, D) - 4` vertices.** -/
theorem false_ : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have hcub := h.cubic
  -- a vertex
  have hpow : (32 : ℤ) ≤ 2 ^ D := by
    have : (2 : ℤ) ^ 5 ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
    simpa using this
  have hpos : 0 < Fintype.card V := by have := h.card; omega
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
  -- a repeat at `x`
  obtain ⟨w, hw⟩ : ∃ w, 2 ≤ mult (G := G) x D w := by
    by_contra hc
    push Not at hc
    have := h.budget_eq x
    have hle : ∑ w, ((mult (G := G) x D w : ℤ) - 1) ≤ 0 :=
      sum_nonpos (fun w _ => by have := hc w; omega)
    linarith
  unfold mult at hw
  obtain ⟨P, hP, Q, hQ, nPQ⟩ := one_lt_card.mp
    (show 1 < #((nbwLE G x D).filter (fun l => l.headD x = w)) by omega)
  obtain ⟨hP1, eP⟩ := mem_filter.mp hP
  obtain ⟨hQ1, eQ⟩ := mem_filter.mp hQ
  obtain ⟨j1, h1, hPj⟩ := of_mem_nbwLE hP1
  obtain ⟨j2, h2, hQj⟩ := of_mem_nbwLE hQ1
  have hPQ : P.headD x = Q.headD x := eP.trans eQ.symm
  -- a pair is an even pair
  have evenp : ∀ {P Q : List V} {j1 j2 : ℕ}, P ∈ nbw G x j1 → Q ∈ nbw G x j2 → j1 ≤ D → j2 ≤ D →
      P.headD x = Q.headD x → P ≠ Q → j1 = D ∧ j2 = D := by
    intro P Q j1 j2 hP hQ h1 h2 he hne
    obtain ⟨-, -, hs⟩ := hg.repeat_lengths x hP hQ h1 h2 he hne
    have hf := hg.firstStep_ne x hP hQ h1 h2 he hne
    rcases (show j1 = D - 1 ∨ j1 = D by omega) with e1 | e1 <;>
    rcases (show j2 = D - 1 ∨ j2 = D by omega) with e2 | e2
    · rw [e1] at hP; rw [e2] at hQ
      exact absurd (hg.unique x (mem_nbwLE hP le_rfl) (mem_nbwLE hQ le_rfl) he) hne
    · rw [e1] at hP; rw [e2] at hQ
      exact (h.no_odd (oddAt_of_pair hg hP hQ he hf).1).elim
    · rw [e1] at hP; rw [e2] at hQ
      exact (h.no_odd (oddAt_of_pair hg hQ hP he.symm (Ne.symm hf)).1).elim
    · exact ⟨e1, e2⟩
  obtain ⟨ej1, ej2⟩ := evenp hPj hQj h1 h2 hPQ nPQ
  rw [ej1] at hPj
  rw [ej2] at hQj
  have e : EvenAt G D x P Q := ⟨hPj, hQj, hPQ, hg.firstStep_ne x hPj hQj le_rfl le_rfl hPQ nPQ⟩
  -- the third direction at `x`
  have hP1' : P ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  have hQ1' : Q ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  obtain ⟨a, fa, ha⟩ := firstStep_adj hP1'
  obtain ⟨b, fb, hb⟩ := firstStep_adj hQ1'
  have dab : a ≠ b := fun e' => e.fne (by rw [fa, fb, e'])
  obtain ⟨c, hc, dca, dcb⟩ := third_nb hcub ha hb dab
  have nA : firstStep P ≠ some c := by rw [fa]; simpa using Ne.symm dca
  have nB : firstStep Q ≠ some c := by rw [fb]; simpa using Ne.symm dcb
  have noθ : ∀ j W, W ∈ nbw G x j → j ≤ D → W.headD x = P.headD x → firstStep W ≠ some c := by
    intro j W hW hj eW fW
    have nWP : W ≠ P := fun e' => nA (by rw [← e']; exact fW)
    obtain ⟨ej, -⟩ := evenp hW e.hA hj le_rfl eW nWP
    rw [ej] at hW
    exact h.no_theta_even e.hA e.hB hW e.he eW.symm e.fne (by rw [fW]; exact nA)
      (by rw [fW]; exact nB)
  -- a second even cycle sharing a `(D-1)`-arc
  have second : ∀ {A B : List V}, EvenAt G D x A B → firstStep A ≠ some c →
      firstStep B ≠ some c → ∀ W, W ∈ nbw G x D → firstStep W = some c →
      G.Adj (W.headD x) (pos x B (D - 1)) → W.headD x ≠ B.headD x →
      W.headD x ≠ pos x B (D - 2) → False := by
    intro A B e' nA' nB' W hW fW aW nβ nW2
    obtain ⟨hPr, ePr⟩ := prefix_mem_nbw e'.hB (show D - 1 ≤ D by omega)
    have hQγ := step_cons hPr (u := W.headD x) (by rw [ePr]; exact aW.symm) (by
      rw [pred_prefix e'.hB (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
      simpa using nW2)
    rw [show D - 1 + 1 = D by omega] at hQγ
    have fQγ : firstStep (W.headD x :: B.drop (D - (D - 1))) = firstStep B := by
      rw [firstStep_cons hPr (by omega), firstStep_prefix e'.hB (by omega) (by omega)]
    have e2 : EvenAt G D x W (W.headD x :: B.drop (D - (D - 1))) :=
      ⟨hW, hQγ, rfl, by rw [fQγ, fW]; exact fun hh => nB' hh.symm⟩
    exact h.main_even e' e2 (fun i hi => by rw [pos_cons hPr hi, pos_prefix e'.hB (by omega) hi])
      (by rw [fW]; exact nA') (by rw [e'.he]; exact Ne.symm nβ)
  have ac : G.Adj x c := hc
  rcases h.frame.intersection' e.hA e.hB rfl e.he.symm e.fne ac nA nB noθ with
    ⟨W, hW, fW, eW | eW⟩ | ⟨W, hW, fW, ⟨aW, nβ, nW2⟩ | ⟨aW, nβ, nW2⟩⟩ |
      ⟨U, U', -, hU, hU', eU, fUU, -, -, -⟩
  · obtain ⟨hPr, ePr⟩ := prefix_mem_nbw e.hA (show D - 1 ≤ D by omega)
    exact h.no_odd (oddAt_of_pair hg hPr hW (by rw [ePr, eW])
      (by rw [firstStep_prefix e.hA (by omega) (by omega), fW]; exact nA)).1
  · obtain ⟨hPr, ePr⟩ := prefix_mem_nbw e.hB (show D - 1 ≤ D by omega)
    exact h.no_odd (oddAt_of_pair hg hPr hW (by rw [ePr, eW])
      (by rw [firstStep_prefix e.hB (by omega) (by omega), fW]; exact nB)).1
  · exact second e.symm nB nA W hW fW aW nβ nW2
  · exact second e nA nB W hW fW aW (by rw [← e.he]; exact nβ) nW2
  · exact h.no_odd (oddAt_of_pair hg hU hU' eU fUU).1

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
