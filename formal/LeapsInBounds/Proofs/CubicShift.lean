module

public import LeapsInBounds.Proofs.CubicMeet
import Mathlib.Tactic

/-!
# Short cycles seen from a vertex, and saturation by known pairs

`OddAt G D x Y Z`: `x` lies on a `(2D-1)`-cycle; `Y, Z` are its two arcs of length `D - 1` from `x`
(different first steps, adjacent ends `y, z`). The pairs at `x` are `(Y, y :: Z)` (end `y`) and
`(z :: Y, Z)` (end `z`). `EvenAt G D x A B`: `x` lies on a `2D`-cycle; `A, B` are its two arcs of
length `D` to the antipode. `shift` moves either description to the next vertex along `Z` (or `B`).

`SatBy x K`: every pair of different walks of length at most `D` from `x` with a common end is a pair
of the list `K` (in some order). Built from four known ends by `satBy_of_2222`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### List facts -/

/-- Positions are unchanged by extending a walk. -/
lemma pos_cons {x u : V} {j i : ℕ} {l : List V} (h : l ∈ nbw G x j) (hi : i ≤ j) :
    pos x (u :: l) i = pos x l i := by
  have hlen := length_of_mem_nbw h
  unfold pos
  rw [List.length_cons, hlen, show j + 1 + 1 - 1 - i = (j - i) + 1 by omega, List.drop_succ_cons,
    show j + 1 - 1 - i = j - i by omega]

/-- Positions on a walk with its start dropped. -/
lemma pos_dropLast {x : V} {j i : ℕ} {l : List V} (h : l ∈ nbw G x (j + 1)) (hi : i ≤ j) :
    pos (pos x l 1) l.dropLast i = pos x l (i + 1) := by
  have hlen := length_of_mem_nbw h
  have hdl : l.dropLast.length = j + 1 := by rw [List.length_dropLast, hlen]; rfl
  unfold pos
  rw [hdl, hlen, show j + 1 - 1 - i = j - i by omega, show j + 1 + 1 - 1 - (i + 1) = j - i by omega,
    headD_drop_eq _ _ _ (by rw [hdl]; omega), headD_drop_eq _ _ _ (by rw [hlen]; omega),
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_dropLast]
  split_ifs with hc
  · rw [List.getElem?_eq_getElem (by rw [hlen]; omega), headD_drop_eq x _ l (by omega),
      List.getD_eq_getElem?_getD]
    simp [List.getElem?_eq_getElem (show j - i < l.length by omega)]
  · rw [hlen] at hc; omega

/-- Two lists given by their walks are different if they differ at some position. -/
lemma ne_of_pos_ne {x : V} {i : ℕ} {l₁ l₂ : List V} (hp : pos x l₁ i ≠ pos x l₂ i) : l₁ ≠ l₂ := by
  intro e; exact hp (by rw [e])

/-! ### Cycles through a vertex -/

/-- `x` lies on a `(2D-1)`-cycle with arcs `Y`, `Z` of length `D - 1`. -/
structure OddAt (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (x : V) (Y Z : List V) : Prop where
  hY : Y ∈ nbw G x (D - 1)
  hZ : Z ∈ nbw G x (D - 1)
  fne : firstStep Y ≠ firstStep Z
  adj : G.Adj (Y.headD x) (Z.headD x)

/-- `x` lies on a `2D`-cycle with arcs `A`, `B` of length `D` to the antipode. -/
structure EvenAt (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (x : V) (A B : List V) : Prop where
  hA : A ∈ nbw G x D
  hB : B ∈ nbw G x D
  he : A.headD x = B.headD x
  fne : firstStep A ≠ firstStep B

lemma OddAt.symm {D : ℕ} {x : V} {Y Z : List V} (o : OddAt G D x Y Z) : OddAt G D x Z Y :=
  ⟨o.hZ, o.hY, Ne.symm o.fne, o.adj.symm⟩

lemma EvenAt.symm {D : ℕ} {x : V} {A B : List V} (e : EvenAt G D x A B) : EvenAt G D x B A :=
  ⟨e.hB, e.hA, e.he.symm, Ne.symm e.fne⟩

namespace OddAt

variable {D : ℕ} {x : V} {Y Z : List V}

/-- The end of `Y` is not the vertex before the end of `Z`. -/
theorem end_ne_pred (o : OddAt G D x Y Z) (hg : Gir G D) : Y.headD x ≠ pos x Z (D - 2) := by
  have hD := hg.four_le
  intro e
  obtain ⟨hZ', eZ'⟩ := prefix_mem_nbw o.hZ (show D - 2 ≤ D - 1 by omega)
  have := hg.unique x (mem_nbwLE o.hY le_rfl) (mem_nbwLE (D := D - 1) hZ' (by omega))
    (by rw [eZ', e])
  have l := congrArg List.length this
  rw [length_of_mem_nbw o.hY, length_of_mem_nbw hZ'] at l
  omega

/-- The long arc to the end of `Z`: `z :: Y`, of length `D`. -/
theorem long (o : OddAt G D x Y Z) (hg : Gir G D) : (Z.headD x) :: Y ∈ nbw G x D := by
  have hD := hg.four_le
  have hY1 : Y ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hY
  have := step_cons o.hY (u := Z.headD x) o.adj (by
    rw [pred_end hY1]; simpa using (o.symm.end_ne_pred hg))
  rwa [show D - 1 + 1 = D by omega] at this

theorem firstStep_long (o : OddAt G D x Y Z) (hg : Gir G D) :
    firstStep ((Z.headD x) :: Y) = firstStep Y :=
  firstStep_cons o.hY (by have := hg.four_le; omega)

/-- Shift to the second vertex `b` of `Z`: the arcs from `b` are `y :: Z.dropLast` and `b x Y'`
(`Y` without its last step, after `x`). -/
theorem shift (o : OddAt G D x Y Z) (hg : Gir G D) :
    OddAt G D (pos x Z 1) ((Y.headD x) :: Z.dropLast)
      ((Y.drop 1).dropLast ++ [x, pos x Z 1]) ∧
    ((Y.headD x) :: Z.dropLast).headD (pos x Z 1) = Y.headD x ∧
    ((Y.drop 1).dropLast ++ [x, pos x Z 1]).headD (pos x Z 1) = pos x Y (D - 2) ∧
    firstStep ((Y.drop 1).dropLast ++ [x, pos x Z 1]) = some x ∧
    firstStep ((Y.headD x) :: Z.dropLast) = some (pos x Z 2) ∧
    (∀ i, i ≤ D - 2 → pos (pos x Z 1) ((Y.drop 1).dropLast ++ [x, pos x Z 1]) (i + 1) = pos x Y i) ∧
    (∀ i, i ≤ D - 2 → pos (pos x Z 1) ((Y.headD x) :: Z.dropLast) i = pos x Z (i + 1)) := by
  have hD := hg.four_le
  have hZ1 : Z ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hZ
  obtain ⟨hZd, eZd⟩ := dropLast_mem_nbw' hZ1
  have tZd : Z.dropLast.tail.head? = some (pos x Z (D - 2)) := by
    rw [tail_head?_dropLast (by rw [length_of_mem_nbw o.hZ]; omega), pred_end hZ1]
  have h1 : (Y.headD x) :: Z.dropLast ∈ nbw G (pos x Z 1) (D - 2 + 1) :=
    step_cons hZd (by rw [eZd]; exact o.adj.symm) (by rw [tZd]; simpa using o.end_ne_pred hg)
  obtain ⟨hY', eY'⟩ := prefix_mem_nbw o.hY (show D - 2 ≤ D - 1 by omega)
  rw [show D - 1 - (D - 2) = 1 by omega] at hY' eY'
  have fY' : firstStep (Y.drop 1) = firstStep Y := by
    have := firstStep_prefix o.hY (show 1 ≤ D - 2 by omega) (show D - 2 ≤ D - 1 by omega)
    rwa [show D - 1 - (D - 2) = 1 by omega] at this
  have hfZ : firstStep Z = some (pos x Z 1) := firstStep_pos_one o.hZ (by omega)
  have axb : G.Adj x (pos x Z 1) := by
    have := adj_pos o.hZ (show 0 < D - 1 by omega); rwa [pos_zero o.hZ] at this
  obtain ⟨h2, e2, f2, p2⟩ := prepend_step axb.symm hY' (fun _ => by rw [fY', ← hfZ]; exact o.fne)
  have f1 : firstStep ((Y.headD x) :: Z.dropLast) = some (pos x Z 2) := by
    rw [firstStep_cons hZd (by omega), firstStep_dropLast_eq (show Z ∈ nbw G x (D - 3 + 2) by
      rw [show D - 3 + 2 = D - 1 by omega]; exact o.hZ)]
  have fne : firstStep ((Y.headD x) :: Z.dropLast) ≠ firstStep ((Y.drop 1).dropLast ++ [x, pos x Z 1]) := by
    rw [f1, f2]
    have := firstStep_dropLast_ne (show Z ∈ nbw G x (D - 3 + 2) by
      rw [show D - 3 + 2 = D - 1 by omega]; exact o.hZ)
    rw [firstStep_dropLast_eq (show Z ∈ nbw G x (D - 3 + 2) by
      rw [show D - 3 + 2 = D - 1 by omega]; exact o.hZ)] at this
    exact this
  have ady : G.Adj (Y.headD x) (pos x Y (D - 2)) := by
    have := adj_pos o.hY (show D - 2 < D - 1 by omega)
    rw [show D - 2 + 1 = D - 1 by omega, pos_length o.hY] at this; exact this.symm
  refine ⟨⟨by rwa [show D - 2 + 1 = D - 1 by omega] at h1, by rwa [show D - 2 + 1 = D - 1 by omega] at h2,
    fne, by rw [e2, eY']; exact ady⟩, rfl, by rw [e2, eY'], f2, f1, fun i hi => ?_, fun i hi => ?_⟩
  · rw [p2 i hi]
    have := pos_prefix o.hY (show D - 2 ≤ D - 1 by omega) hi
    rwa [show D - 1 - (D - 2) = 1 by omega] at this
  · rw [pos_cons hZd hi, pos_dropLast hZ1 hi]

end OddAt

namespace EvenAt

variable {D : ℕ} {x : V} {A B : List V}

/-- Shift to the second vertex `b` of `B`: the arcs from `b` are `A' :: B.dropLast` (`A'` the vertex
before the antipode on `A`) and `b x (A without its last step)`, ending at `A'`. -/
theorem shift (e : EvenAt G D x A B) (hg : Gir G D) :
    EvenAt G D (pos x B 1) ((pos x A (D - 1)) :: B.dropLast)
      ((A.drop 1).dropLast ++ [x, pos x B 1]) ∧
    ((A.drop 1).dropLast ++ [x, pos x B 1]).headD (pos x B 1) = pos x A (D - 1) ∧
    firstStep ((A.drop 1).dropLast ++ [x, pos x B 1]) = some x ∧
    firstStep ((pos x A (D - 1)) :: B.dropLast) = some (pos x B 2) ∧
    (∀ i, i ≤ D - 1 → pos (pos x B 1) ((A.drop 1).dropLast ++ [x, pos x B 1]) (i + 1) = pos x A i) ∧
    (∀ i, i ≤ D - 1 → pos (pos x B 1) ((pos x A (D - 1)) :: B.dropLast) i = pos x B (i + 1)) := by
  have hD := hg.four_le
  have hB1 : B ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact e.hB
  have hA1 : A ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact e.hA
  obtain ⟨hBd, eBd⟩ := dropLast_mem_nbw' hB1
  have nAB : A ≠ B := fun h => e.fne (by rw [h])
  have pne := hg.pred_ne x e.hA e.hB le_rfl le_rfl e.he nAB
  rw [pred_end hA1, pred_end hB1] at pne
  have tBd : B.dropLast.tail.head? = some (pos x B (D - 1)) := by
    rw [tail_head?_dropLast (by rw [length_of_mem_nbw e.hB]; omega), pred_end hB1]
  have aβ : G.Adj (B.headD x) (pos x A (D - 1)) := by
    have := adj_pos e.hA (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length e.hA, e.he] at this; exact this.symm
  have h1 : (pos x A (D - 1)) :: B.dropLast ∈ nbw G (pos x B 1) (D - 1 + 1) :=
    step_cons hBd (by rw [eBd]; exact aβ) (by
      rw [tBd]; intro v hv e'; rw [Option.mem_def, Option.some.injEq] at hv; rw [← hv] at e'
      exact pne (by rw [e']))
  obtain ⟨hA', eA'⟩ := prefix_mem_nbw e.hA (show D - 1 ≤ D by omega)
  rw [show D - (D - 1) = 1 by omega] at hA' eA'
  have fA' : firstStep (A.drop 1) = firstStep A := by
    have := firstStep_prefix e.hA (show 1 ≤ D - 1 by omega) (show D - 1 ≤ D by omega)
    rwa [show D - (D - 1) = 1 by omega] at this
  have hfB : firstStep B = some (pos x B 1) := firstStep_pos_one e.hB (by omega)
  have axb : G.Adj x (pos x B 1) := by
    have := adj_pos e.hB (show 0 < D by omega); rwa [pos_zero e.hB] at this
  obtain ⟨h2, e2, f2, p2⟩ := prepend_step axb.symm hA' (fun _ => by rw [fA', ← hfB]; exact e.fne)
  have f1 : firstStep ((pos x A (D - 1)) :: B.dropLast) = some (pos x B 2) := by
    rw [firstStep_cons hBd (by omega), firstStep_dropLast_eq (show B ∈ nbw G x (D - 2 + 2) by
      rw [show D - 2 + 2 = D by omega]; exact e.hB)]
  have fne : firstStep ((pos x A (D - 1)) :: B.dropLast) ≠ firstStep ((A.drop 1).dropLast ++ [x, pos x B 1]) := by
    rw [f1, f2]
    have := firstStep_dropLast_ne (show B ∈ nbw G x (D - 2 + 2) by rw [show D - 2 + 2 = D by omega]; exact e.hB)
    rwa [firstStep_dropLast_eq (show B ∈ nbw G x (D - 2 + 2) by
      rw [show D - 2 + 2 = D by omega]; exact e.hB)] at this
  refine ⟨⟨by rwa [show D - 1 + 1 = D by omega] at h1, by rwa [show D - 1 + 1 = D by omega] at h2,
    by rw [e2, eA']; rfl, fne⟩, by rw [e2, eA'], f2, f1, fun i hi => ?_, fun i hi => ?_⟩
  · rw [p2 i hi]
    have := pos_prefix e.hA (show D - 1 ≤ D by omega) hi
    rwa [show D - (D - 1) = 1 by omega] at this
  · rw [pos_cons hBd hi, pos_dropLast hB1 hi]

end EvenAt

/-! ### Saturation by a list of known pairs -/

/-- Every pair of different walks of length at most `D` from `x` with a common end is a pair of `K`. -/
def SatBy (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (x : V) (K : List (List V × List V)) : Prop :=
  ∀ U U', U ∈ nbwLE G x D → U' ∈ nbwLE G x D → U.headD x = U'.headD x → U ≠ U' →
    (U, U') ∈ K ∨ (U', U) ∈ K

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- Four known ends with two known walks each saturate `x`. -/
theorem satBy_of_2222 (x : V) {e₁ e₂ e₃ e₄ : V} (d12 : e₁ ≠ e₂) (d13 : e₁ ≠ e₃) (d14 : e₁ ≠ e₄)
    (d23 : e₂ ≠ e₃) (d24 : e₂ ≠ e₄) (d34 : e₃ ≠ e₄)
    {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : List V}
    (hA₁ : A₁ ∈ nbwLE G x D) (hB₁ : B₁ ∈ nbwLE G x D) (eA₁ : A₁.headD x = e₁) (eB₁ : B₁.headD x = e₁)
    (n₁ : A₁ ≠ B₁)
    (hA₂ : A₂ ∈ nbwLE G x D) (hB₂ : B₂ ∈ nbwLE G x D) (eA₂ : A₂.headD x = e₂) (eB₂ : B₂.headD x = e₂)
    (n₂ : A₂ ≠ B₂)
    (hA₃ : A₃ ∈ nbwLE G x D) (hB₃ : B₃ ∈ nbwLE G x D) (eA₃ : A₃.headD x = e₃) (eB₃ : B₃.headD x = e₃)
    (n₃ : A₃ ≠ B₃)
    (hA₄ : A₄ ∈ nbwLE G x D) (hB₄ : B₄ ∈ nbwLE G x D) (eA₄ : A₄.headD x = e₄) (eB₄ : B₄.headD x = e₄)
    (n₄ : A₄ ≠ B₄) :
    SatBy G D x [(A₁, B₁), (A₂, B₂), (A₃, B₃), (A₄, B₄)] := by
  intro U U' hU hU' he hne
  have s1 := h.sat2222 x d12 d13 d14 d23 d24 d34 hA₁ hB₁ eA₁ eB₁ n₁ hA₂ hB₂ eA₂ eB₂ n₂
    hA₃ hB₃ eA₃ eB₃ n₃ hA₄ hB₄ eA₄ eB₄ n₄ hU hU' he hne
  have s2 := h.sat2222 x d12 d13 d14 d23 d24 d34 hA₁ hB₁ eA₁ eB₁ n₁ hA₂ hB₂ eA₂ eB₂ n₂
    hA₃ hB₃ eA₃ eB₃ n₃ hA₄ hB₄ eA₄ eB₄ n₄ hU' hU he.symm (Ne.symm hne)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  rcases s1 with ⟨w1, a1 | a1⟩ | ⟨w1, a1 | a1⟩ | ⟨w1, a1 | a1⟩ | ⟨w1, a1 | a1⟩ <;>
  rcases s2 with ⟨w2, a2 | a2⟩ | ⟨w2, a2 | a2⟩ | ⟨w2, a2 | a2⟩ | ⟨w2, a2 | a2⟩ <;>
  first
  | exact absurd (a1.trans a2.symm) hne
  | exact absurd (w1.symm.trans (he.trans w2)) ‹_›
  | exact absurd (w1.symm.trans (he.trans w2)).symm ‹_›
  | (subst a1; subst a2; simp)

/-- Meeting walks at a saturated vertex: the pair they produce is a known one. -/
theorem SatBy.meet {x : V} {K : List (List V × List V)} (hs : SatBy G D x K) {L₁ L₂ : ℕ}
    {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁) (h₂ : W₂ ∈ nbw G x L₂) (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂)
    (hsum : L₁ + L₂ ≤ 2 * D) (he : W₁.headD x = W₂.headD x) (hf : firstStep W₁ ≠ firstStep W₂) :
    ∃ U₁ U₂ k₁ k₂, ((U₁, U₂) ∈ K ∨ (U₂, U₁) ∈ K) ∧ firstStep U₁ = firstStep W₁ ∧
      firstStep U₂ = firstStep W₂ ∧ k₁ ≤ L₁ ∧ k₂ ≤ L₂ ∧ 2 * D - 1 ≤ k₁ + k₂ ∧
      (∀ i, i ≤ k₁ → i ≤ D → pos x U₁ i = pos x W₁ i) ∧
      (∀ i, i ≤ k₂ → i ≤ D → pos x U₂ i = pos x W₂ i) := by
  obtain ⟨U₁, U₂, k₁, k₂, hU₁, hU₂, hUe, fU₁, fU₂, hk₁, hk₂, hk, a₁, a₂⟩ :=
    h.gir.pair_of_meet' x _ L₁ L₂ W₁ W₂ le_rfl h₁ h₂ h1 h2 hsum he hf
  refine ⟨U₁, U₂, k₁, k₂, hs U₁ U₂ hU₁ hU₂ hUe (fun e => hf (by rw [← fU₁, ← fU₂, e])),
    fU₁, fU₂, hk₁, hk₂, hk, a₁, a₂⟩

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
