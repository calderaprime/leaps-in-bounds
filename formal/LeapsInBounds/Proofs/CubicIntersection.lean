module

public import LeapsInBounds.Proofs.CubicThetaOdd
import Mathlib.Tactic

/-!
# The Intersection Lemma ([MPV] Lemma 2.1), walk form

Let `A, B` be walks of length `D` from `α` to `β` leaving `α` in different directions (a `2D`-cycle
`E` through `α` with antipode `β`), let `α₁` be the third neighbour of `α`, and suppose `β` is not
reached from `α` along `α₁` within `D` steps (`α` is not a branch vertex of a `Θ_D`). Then one of:
(i) a walk of length `D` from `α` along `α₁` ends at `pos A (D-1)` or `pos B (D-1)` (with the
  `(D-1)`-prefix of `A` or `B`: a `(2D-1)`-cycle through `α, α₁` sharing `D - 1` edges with `E`);
(ii) a walk of length `D` from `α` along `α₁` ends at a neighbour `γ ∉ E` of `pos A (D-1)` or of
  `pos B (D-1)` (a `2D`-cycle through `α, α₁` sharing `D - 1` edges with `E`);
(iii) `α₁` has walks of lengths `D - 1` and `D` with a common end, leaving `α₁` in two directions
  other than `α` (a `(2D-1)`-cycle through `α₁` avoiding `α`).
Only the girth and the diameter are used.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- What the Intersection Lemma needs: connected, cubic, diameter at most `D ≥ 5`, walks of length
`≤ D - 1` unique (girth at least `2D - 1`). Shared by the defect-4 and defect-6 settings. -/
structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Prop where
  conn : G.Connected
  cubic : IsCubic G
  diam : ∀ x w, G.dist x w ≤ D
  gir : Gir G D
  five_le : 5 ≤ D

theorem Def4.frame {D : ℕ} (h : Def4 G D) : Frame G D := ⟨h.conn, h.cubic, h.diam, h.gir, h.five_le⟩

namespace Frame

variable {D : ℕ} (h : Frame G D)
include h

/-- **Intersection Lemma**, walk form, with the end of the odd cycle in case (iii): it is the third
neighbour `β₁` of `β` (off the `2D`-cycle), and `d(α₁, β) = D`. -/
theorem intersection' {α α₁ β : V} {A B : List V} (hA : A ∈ nbw G α D) (hB : B ∈ nbw G α D)
    (eA : A.headD α = β) (eB : B.headD α = β) (fAB : firstStep A ≠ firstStep B)
    (hα₁ : G.Adj α α₁) (nA : firstStep A ≠ some α₁) (nB : firstStep B ≠ some α₁)
    (noθ : ∀ j W, W ∈ nbw G α j → j ≤ D → W.headD α = β → firstStep W ≠ some α₁) :
    (∃ W, W ∈ nbw G α D ∧ firstStep W = some α₁ ∧
      (W.headD α = pos α A (D - 1) ∨ W.headD α = pos α B (D - 1))) ∨
    (∃ W, W ∈ nbw G α D ∧ firstStep W = some α₁ ∧
      ((G.Adj (W.headD α) (pos α A (D - 1)) ∧ W.headD α ≠ β ∧ W.headD α ≠ pos α A (D - 2)) ∨
       (G.Adj (W.headD α) (pos α B (D - 1)) ∧ W.headD α ≠ β ∧ W.headD α ≠ pos α B (D - 2)))) ∨
    (∃ U U' β₁, U ∈ nbw G α₁ (D - 1) ∧ U' ∈ nbw G α₁ D ∧ U.headD α₁ = U'.headD α₁ ∧
      firstStep U ≠ firstStep U' ∧ firstStep U ≠ some α ∧ firstStep U' ≠ some α ∧
      U.headD α₁ = β₁ ∧ G.Adj β β₁ ∧ β₁ ≠ pos α A (D - 1) ∧ β₁ ≠ pos α B (D - 1) ∧
      G.dist α₁ β = D) := by
  classical
  have hD := h.five_le
  have hg := h.gir
  have hcub := h.cubic
  have hA1 : A ∈ nbw G α (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  have hB1 : B ∈ nbw G α (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  obtain ⟨a, fa, haa⟩ := firstStep_adj hA1
  obtain ⟨b, fb, hab⟩ := firstStep_adj hB1
  have dab : a ≠ b := fun e => fAB (by rw [fa, fb, e])
  have da1 : a ≠ α₁ := fun e => nA (by rw [fa, e])
  have db1 : b ≠ α₁ := fun e => nB (by rw [fb, e])
  have nAB : A ≠ B := fun e => fAB (by rw [e])
  -- `β` is at distance `D` from `α`
  have dαβ : G.dist α β = D := by
    by_contra hne
    obtain ⟨S, hS, eS, -⟩ := exists_nbw_of_dist h.conn α (G.dist α β) β rfl
    have hlt : G.dist α β < D := lt_of_le_of_ne (h.diam α β) hne
    have nSA : S ≠ A := ne_of_length_ne hS hA (by omega)
    have nSB : S ≠ B := ne_of_length_ne hS hB (by omega)
    have f1 := hg.firstStep_ne α hS hA hlt.le le_rfl (by rw [eS, eA]) nSA
    have f2 := hg.firstStep_ne α hS hB hlt.le le_rfl (by rw [eS, eB]) nSB
    rcases Nat.eq_zero_or_pos (G.dist α β) with h0 | hpos
    · rw [h0, mem_nbw_zero] at hS; rw [hS] at eS
      simp only [List.headD_cons] at eS
      have := hg.dist_pos α hA le_rfl
      have hdA := hg.no_closed α hA (by omega) le_rfl (by rw [eA, ← eS])
      exact hdA
    obtain ⟨c, fc, hc⟩ := firstStep_adj (show S ∈ nbw G α (G.dist α β - 1 + 1) by
      rwa [show G.dist α β - 1 + 1 = G.dist α β by omega])
    rcases hg.eq_of_adj_of_three haa hab hα₁ dab da1 db1 hc with rfl | rfl | rfl
    · exact f1 (by rw [fc, fa])
    · exact f2 (by rw [fc, fb])
    · exact noθ _ S hS hlt.le eS fc
  -- the predecessors of `β` on `A`, `B`, and its third neighbour
  have pdA := pred_end hA1
  have pdB := pred_end hB1
  set A' := pos α A (D - 1) with hA'
  set B' := pos α B (D - 1) with hB'
  have dA'B' : A' ≠ B' := by
    have := hg.pred_ne α hA hB le_rfl le_rfl (by rw [eA, eB]) nAB
    rw [pdA, pdB] at this; exact fun e => this (by rw [e])
  have aβA' : G.Adj β A' := by
    have := adj_pos hA (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hA, eA] at this; exact this.symm
  have aβB' : G.Adj β B' := by
    have := adj_pos hB (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hB, eB] at this; exact this.symm
  obtain ⟨β₁, aββ₁, d1A, d1B⟩ := third_nb hcub aβA' aβB' dA'B'
  -- prepending `α` to a walk from `α₁` that does not start with `α`
  have hα₁β : G.dist α₁ β = D := by
    obtain ⟨P, hP, eP, -⟩ := exists_nbw_of_dist h.conn α₁ (G.dist α₁ β) β rfl
    have hf : 1 ≤ G.dist α₁ β → firstStep P ≠ some α := by
      intro h1 hfx
      obtain ⟨s, hs, hPd, hPde⟩ := dropLast_mem_nbw (show P ∈ nbw G α₁ (G.dist α₁ β - 1 + 1) by
        rwa [show G.dist α₁ β - 1 + 1 = G.dist α₁ β by omega])
      rw [hfx, Option.some.injEq] at hs; subst hs
      have := dist_head_le h.conn hPd
      have := h.diam α₁ β
      rw [hPde, eP, dαβ] at *; omega
    obtain ⟨hW, eW, fW, -⟩ := prepend_step hα₁ hP hf
    have := h.diam α₁ β
    by_contra hne
    exact noθ _ _ hW (by omega) (by rw [eW, eP]) fW
  obtain ⟨P₁, hP₁, eP₁, -⟩ := exists_nbw_of_dist h.conn α₁ (G.dist α₁ β) β rfl
  rw [hα₁β] at hP₁
  have fP₁ : firstStep P₁ ≠ some α := by
    intro hfx
    obtain ⟨s, hs, hPd, hPde⟩ := dropLast_mem_nbw (show P₁ ∈ nbw G α₁ (D - 1 + 1) by
      rwa [show D - 1 + 1 = D by omega])
    rw [hfx, Option.some.injEq] at hs; subst hs
    have := dist_head_le h.conn hPd
    rw [hPde, eP₁, dαβ] at this; omega
  have hP₁1 : P₁ ∈ nbw G α₁ (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  have pdP₁ := pred_end hP₁1
  have aβp : G.Adj β (pos α₁ P₁ (D - 1)) := by
    have := adj_pos hP₁ (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hP₁, eP₁] at this; exact this.symm
  obtain ⟨hP₁', eP₁'⟩ := prefix_mem_nbw hP₁ (show D - 1 ≤ D by omega)
  have fP₁' : firstStep (P₁.drop (D - (D - 1))) = firstStep P₁ :=
    firstStep_prefix hP₁ (by omega) (by omega)
  -- the case where `P₁` arrives through `pos X (D - 1)`, for `X = A, B`
  have viaX : ∀ X, pos α₁ P₁ (D - 1) = pos α X (D - 1) →
      ∃ W, W ∈ nbw G α D ∧ firstStep W = some α₁ ∧ W.headD α = pos α X (D - 1) := by
    intro X hX
    obtain ⟨hW, eW, fW, -⟩ := prepend_step hα₁ hP₁' (fun _ => by rw [fP₁']; exact fP₁)
    rw [show D - 1 + 1 = D by omega] at hW
    exact ⟨_, hW, fW, by rw [eW, eP₁', hX]⟩
  rcases hg.eq_of_adj_of_three aβA' aβB' aββ₁ dA'B' (Ne.symm d1A) (Ne.symm d1B) aβp with ep | ep | ep
  · obtain ⟨W, hW, fW, eW⟩ := viaX A ep
    exact Or.inl ⟨W, hW, fW, Or.inl eW⟩
  · obtain ⟨W, hW, fW, eW⟩ := viaX B ep
    exact Or.inl ⟨W, hW, fW, Or.inr eW⟩
  -- `P₁` arrives through `β₁`: use the third neighbour `α'` of `α₁`
  obtain ⟨p₁, fp₁, hp₁⟩ := firstStep_adj hP₁1
  have dαp₁ : α ≠ p₁ := fun e => fP₁ (by rw [fp₁, e])
  obtain ⟨α', hα', dα'α, dα'p⟩ := third_nb hcub hα₁.symm hp₁ dαp₁
  obtain ⟨P₂, hP₂, eP₂, -⟩ := exists_nbw_of_dist h.conn α' (G.dist α' β) β rfl
  set d₂ := G.dist α' β with hd₂
  have fP₂ : 1 ≤ d₂ → firstStep P₂ ≠ some α₁ := by
    intro h1 hfx
    obtain ⟨s, hs, hPd, hPde⟩ := dropLast_mem_nbw (show P₂ ∈ nbw G α' (d₂ - 1 + 1) by
      rwa [show d₂ - 1 + 1 = d₂ by omega])
    rw [hfx, Option.some.injEq] at hs; subst hs
    have := dist_head_le h.conn hPd
    rw [hPde, eP₂, hα₁β] at this
    have := h.diam α' β
    omega
  obtain ⟨hW₂, eW₂, fW₂, pW₂⟩ := prepend_step hα' hP₂ fP₂
  -- `W₂` goes from `α₁` through `α'` to `β`, length `d₂ + 1`
  have hd₂D : D - 1 ≤ d₂ := by
    have := dist_head_le h.conn hW₂
    rw [eW₂, eP₂, hα₁β] at this; omega
  have hd₂le : d₂ ≤ D := h.diam α' β
  set q := pos α' P₂ (d₂ - 1) with hq
  have aβq : G.Adj β q := by
    have := adj_pos hP₂ (show d₂ - 1 < d₂ by omega)
    rw [show d₂ - 1 + 1 = d₂ by omega, pos_length hP₂, eP₂] at this; exact this.symm
  -- the walk `Y` from `α₁` through `α'` to `q`, of length `d₂`
  obtain ⟨Y, hY, eY, fY⟩ : ∃ Y, Y ∈ nbw G α₁ d₂ ∧ Y.headD α₁ = q ∧ firstStep Y = some α' := by
    obtain ⟨hW₂', eW₂'⟩ := prefix_mem_nbw hW₂ (show d₂ ≤ d₂ + 1 by omega)
    have eq' : pos α₁ (P₂.dropLast ++ [α', α₁]) d₂ = q := by
      have := pW₂ (d₂ - 1) (by omega); rwa [show d₂ - 1 + 1 = d₂ by omega] at this
    exact ⟨_, hW₂', by rw [eW₂', eq'], by rw [firstStep_prefix hW₂ (by omega) (by omega), fW₂]⟩
  -- the case where `P₂` arrives through `pos X (D - 1)`, for `X = A, B`
  have viaX2 : ∀ X, X ∈ nbw G α D → q = pos α X (D - 1) →
      (∃ W, W ∈ nbw G α D ∧ firstStep W = some α₁ ∧ W.headD α = pos α X (D - 1)) ∨
      (∃ W, W ∈ nbw G α D ∧ firstStep W = some α₁ ∧ G.Adj (W.headD α) (pos α X (D - 1)) ∧
        W.headD α ≠ β ∧ W.headD α ≠ pos α X (D - 2)) := by
    intro X hX hqX
    obtain ⟨hW₃, eW₃, fW₃, -⟩ := prepend_step hα₁ hY (fun _ => by rw [fY]; simpa using dα'α)
    rcases (show d₂ = D - 1 ∨ d₂ = D by omega) with hd | hd
    · left
      rw [show d₂ + 1 = D by omega] at hW₃
      exact ⟨_, hW₃, fW₃, by rw [eW₃, eY, hqX]⟩
    · right
      rw [show d₂ + 1 = D + 1 by omega] at hW₃
      obtain ⟨hW₄, eW₄⟩ := prefix_mem_nbw hW₃ (show D ≤ D + 1 by omega)
      have fW₄ := firstStep_prefix hW₃ (show 1 ≤ D by omega) (show D ≤ D + 1 by omega)
      rw [fW₃] at fW₄
      refine ⟨_, hW₄, fW₄, ?_, ?_, ?_⟩
      · have := adj_pos hW₃ (show D < D + 1 by omega)
        rw [pos_length hW₃, eW₃, eY, hqX] at this
        rw [eW₄]; exact this
      · intro e
        exact noθ _ _ hW₄ le_rfl e fW₄
      · intro e
        obtain ⟨hX2, eX2⟩ := prefix_mem_nbw hX (show D - 2 ≤ D by omega)
        obtain ⟨-, -, hsum⟩ := hg.repeat_lengths α hW₄ hX2 le_rfl (by omega) (by rw [e, eX2])
          (ne_of_length_ne hW₄ hX2 (by omega))
        omega
  rcases hg.eq_of_adj_of_three aβA' aβB' aββ₁ dA'B' (Ne.symm d1A) (Ne.symm d1B) aβq with
    eq | eq | eq
  · rcases viaX2 A hA eq with ⟨W, hW, fW, eW⟩ | ⟨W, hW, fW, hW1, hW2, hW3⟩
    · exact Or.inl ⟨W, hW, fW, Or.inl eW⟩
    · exact Or.inr (Or.inl ⟨W, hW, fW, Or.inl ⟨hW1, hW2, hW3⟩⟩)
  · rcases viaX2 B hB eq with ⟨W, hW, fW, eW⟩ | ⟨W, hW, fW, hW1, hW2, hW3⟩
    · exact Or.inl ⟨W, hW, fW, Or.inr eW⟩
    · exact Or.inr (Or.inl ⟨W, hW, fW, Or.inr ⟨hW1, hW2, hW3⟩⟩)
  -- both `P₁` and `P₂` arrive through `β₁`: a `(2D-1)`-cycle through `α₁` avoiding `α`
  right; right
  have nfp : firstStep (P₁.drop (D - (D - 1))) ≠ firstStep Y := by
    rw [fP₁', fp₁, fY]; simpa using dα'p.symm
  have eend : (P₁.drop (D - (D - 1))).headD α₁ = Y.headD α₁ := by rw [eP₁', eY, ep, eq]
  rcases (show d₂ = D - 1 ∨ d₂ = D by omega) with hd | hd
  · exfalso
    rw [hd] at hY
    exact nfp (by rw [hg.unique α₁ (mem_nbwLE (D := D - 1) hP₁' le_rfl)
      (mem_nbwLE (D := D - 1) hY le_rfl) eend])
  · rw [hd] at hY
    exact ⟨_, _, β₁, hP₁', hY, eend, nfp, by rw [fP₁', fp₁]; simpa using dαp₁.symm,
      by rw [fY]; simpa using dα'α, by rw [eP₁', ep], aββ₁, d1A, d1B, hα₁β⟩

/-- **Intersection Lemma**, walk form (see the module docstring). -/
theorem intersection {α α₁ β : V} {A B : List V} (hA : A ∈ nbw G α D) (hB : B ∈ nbw G α D)
    (eA : A.headD α = β) (eB : B.headD α = β) (fAB : firstStep A ≠ firstStep B)
    (hα₁ : G.Adj α α₁) (nA : firstStep A ≠ some α₁) (nB : firstStep B ≠ some α₁)
    (noθ : ∀ j W, W ∈ nbw G α j → j ≤ D → W.headD α = β → firstStep W ≠ some α₁) :
    (∃ W, W ∈ nbw G α D ∧ firstStep W = some α₁ ∧
      (W.headD α = pos α A (D - 1) ∨ W.headD α = pos α B (D - 1))) ∨
    (∃ W, W ∈ nbw G α D ∧ firstStep W = some α₁ ∧
      ((G.Adj (W.headD α) (pos α A (D - 1)) ∧ W.headD α ≠ β ∧ W.headD α ≠ pos α A (D - 2)) ∨
       (G.Adj (W.headD α) (pos α B (D - 1)) ∧ W.headD α ≠ β ∧ W.headD α ≠ pos α B (D - 2)))) ∨
    (∃ U U', U ∈ nbw G α₁ (D - 1) ∧ U' ∈ nbw G α₁ D ∧ U.headD α₁ = U'.headD α₁ ∧
      firstStep U ≠ firstStep U' ∧ firstStep U ≠ some α ∧ firstStep U' ≠ some α) := by
  rcases h.intersection' hA hB eA eB fAB hα₁ nA nB noθ with a | b | ⟨U, U', -, c1, c2, c3, c4, c5, c6, -⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr ⟨U, U', c1, c2, c3, c4, c5, c6⟩)

end Frame

end LeapsInBounds.Proofs.CubicDefectFour
