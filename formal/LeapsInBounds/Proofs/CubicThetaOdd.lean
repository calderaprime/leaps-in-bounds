module

public import LeapsInBounds.Proofs.CubicSat
import Mathlib.Tactic

/-!
# No `Θ'` in a defect-4 graph ([MPV] Lemma 3.1)

A `Θ'` is a pair of vertices `s, t` joined by three walks `I, J, K` of lengths `D - 1, D, D` that
leave `s` in three different directions (two `(2D-1)`-cycles sharing a path of length `D - 1`).
`theta_sat`: the repeats of `s` are then `t` (three walks), `f` (the vertex before `t` on `J`) and
`k` (the vertex before `t` on `K`). `no_theta`: there is no `Θ'`.

Proof of `no_theta`. Let `y'` be the third neighbour of `k` and `y₁, y₂` its other neighbours.
`y'` is reached from `s` only along `K` (length `D`). Each `yᵢ` is reached by a walk `Wᵢ` of length
exactly `D` starting along `J`: starting along `K` makes five repeats at `k₁` (the first vertex of
`K`), starting along `I` gives `i₁` a fifth repeat `y'`. Then the walks `y' :: Wᵢ` from `j₁` leave
it in different directions, so one of them goes through `j₂` (the second vertex of `J`). Then `t`
gets a repeat outside its saturation: from `j₂`, that walk and `J, k, y'` give two walks to `y'`
leaving `j₂` differently, and the cycle they close passes through `t` along `f` and `k`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma head?_of_mem_nbw {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x j) :
    l.head? = some (l.headD x) := by
  rcases l with _ | ⟨a, r⟩
  · exact absurd rfl (ne_nil_of_mem_nbw h)
  · rfl

/-- The vertex before the end of a walk. -/
lemma pred_end {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x (j + 1)) :
    l.tail.head? = some (pos x l j) := by
  have := pred_prefix h (show 1 ≤ j + 1 by omega) le_rfl
  rwa [Nat.sub_self, List.drop_zero, Nat.add_sub_cancel] at this

/-- Dropping the start of a walk: a walk from its second vertex `pos x l 1`. -/
lemma dropLast_mem_nbw' {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x (j + 1)) :
    l.dropLast ∈ nbw G (pos x l 1) j ∧ l.dropLast.headD (pos x l 1) = l.headD x := by
  obtain ⟨s, hs, hd, hde⟩ := dropLast_mem_nbw h
  rw [firstStep_pos_one h (by omega), Option.some.injEq] at hs
  subst hs
  exact ⟨hd, hde⟩

/-- The second step of a walk is its vertex at position `2`. -/
lemma firstStep_dropLast_eq {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x (j + 2)) :
    firstStep l.dropLast = some (pos x l 2) := by
  have hlen := length_of_mem_nbw h
  unfold firstStep pos
  rw [List.length_dropLast, List.getElem?_dropLast]
  split_ifs with hc
  · rw [headD_drop_eq x _ l (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · omega

/-- The vertex after the start, read on the reversed walk. -/
lemma reverse_tail_head? {l : List V} (hl : 2 ≤ l.length) : l.reverse.tail.head? = firstStep l := by
  have := firstStep_reverse (l := l.reverse) (by rw [List.length_reverse]; exact hl)
  rw [List.reverse_reverse] at this
  exact this.symm

lemma ne_of_length_ne {x y : V} {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G y j₂) (hj : j₁ ≠ j₂) : l₁ ≠ l₂ := by
  intro e
  have := congrArg List.length e
  rw [length_of_mem_nbw h₁, length_of_mem_nbw h₂] at this
  omega

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- **Saturation at the end of a `Θ'`.** The repeats of `s` are `t` (reached along `I, J, K`),
`f = pos s J (D - 1)` (along `J` and `I`) and `k = pos s K (D - 1)` (along `K` and `I`). -/
theorem theta_sat {s t : V} {I J K : List V} (hI : I ∈ nbw G s (D - 1)) (hJ : J ∈ nbw G s D)
    (hK : K ∈ nbw G s D) (eI : I.headD s = t) (eJ : J.headD s = t) (eK : K.headD s = t)
    (fIJ : firstStep I ≠ firstStep J) (fIK : firstStep I ≠ firstStep K)
    (fJK : firstStep J ≠ firstStep K) {U U' : List V} (hU : U ∈ nbwLE G s D)
    (hU' : U' ∈ nbwLE G s D) (he : U.headD s = U'.headD s) (hne : U ≠ U') :
    U.headD s = t ∨ (U.headD s = pos s J (D - 1) ∧ firstStep U ≠ firstStep K) ∨
      (U.headD s = pos s K (D - 1) ∧ firstStep U ≠ firstStep J) := by
  have hD := h.five_le
  have hg := h.gir
  have hJ1 : J ∈ nbw G s (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  have hK1 : K ∈ nbw G s (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  have hI1 : I ∈ nbw G s (D - 2 + 1) := by rwa [show D - 2 + 1 = D - 1 by omega]
  have pdI := pred_end hI1
  have pdJ := pred_end hJ1
  have pdK := pred_end hK1
  set f := pos s J (D - 1)
  set k := pos s K (D - 1)
  set p := pos s I (D - 2)
  have nIJ : I ≠ J := fun e => fIJ (by rw [e])
  have nIK : I ≠ K := fun e => fIK (by rw [e])
  have nJK : J ≠ K := fun e => fJK (by rw [e])
  have dpf : p ≠ f := by
    have := hg.pred_ne s hI hJ (by omega) le_rfl (by rw [eI, eJ]) nIJ
    rw [pdI, pdJ] at this; exact fun e => this (by rw [e])
  have dpk : p ≠ k := by
    have := hg.pred_ne s hI hK (by omega) le_rfl (by rw [eI, eK]) nIK
    rw [pdI, pdK] at this; exact fun e => this (by rw [e])
  have dfk : f ≠ k := by
    have := hg.pred_ne s hJ hK le_rfl le_rfl (by rw [eJ, eK]) nJK
    rw [pdJ, pdK] at this; exact fun e => this (by rw [e])
  have atf : G.Adj t f := by
    have := adj_pos hJ (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hJ, eJ] at this; exact this.symm
  have atk : G.Adj t k := by
    have := adj_pos hK (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hK, eK] at this; exact this.symm
  obtain ⟨hJ', eJ'⟩ := prefix_mem_nbw hJ (show D - 1 ≤ D by omega)
  obtain ⟨hK', eK'⟩ := prefix_mem_nbw hK (show D - 1 ≤ D by omega)
  have hfI : f :: I ∈ nbw G s (D - 1 + 1) :=
    step_cons hI (by rw [eI]; exact atf) (by rw [pdI]; simpa using dpf.symm)
  have hkI : k :: I ∈ nbw G s (D - 1 + 1) :=
    step_cons hI (by rw [eI]; exact atk) (by rw [pdI]; simpa using dpk.symm)
  have r := h.sat322 s atf.ne atk.ne dfk
    (mem_nbwLE hI (by omega)) (mem_nbwLE hJ le_rfl) (mem_nbwLE hK le_rfl) eI eJ eK nIJ nIK nJK
    (mem_nbwLE hJ' (by omega)) (mem_nbwLE hfI (by omega)) eJ' rfl
    (ne_of_length_ne hJ' hfI (by omega))
    (mem_nbwLE hK' (by omega)) (mem_nbwLE hkI (by omega)) eK' rfl
    (ne_of_length_ne hK' hkI (by omega))
    hU hU' he hne
  have fJ' := firstStep_prefix hJ (show 1 ≤ D - 1 by omega) (show D - 1 ≤ D by omega)
  have fK' := firstStep_prefix hK (show 1 ≤ D - 1 by omega) (show D - 1 ≤ D by omega)
  have ffI := firstStep_cons (u := f) hI (by omega)
  have fkI := firstStep_cons (u := k) hI (by omega)
  rcases r with h1 | ⟨h2, e | e⟩ | ⟨h3, e | e⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h2, by rw [e, fJ']; exact fJK⟩)
  · exact Or.inr (Or.inl ⟨h2, by rw [e, ffI]; exact fIK⟩)
  · exact Or.inr (Or.inr ⟨h3, by rw [e, fK']; exact fJK.symm⟩)
  · exact Or.inr (Or.inr ⟨h3, by rw [e, fkI]; exact fIJ⟩)

/-- **[MPV] Lemma 3.1: no `Θ'`.** No two vertices are joined by walks of lengths `D - 1, D, D`
leaving the first in three different directions. -/
theorem no_theta {s t : V} {I J K : List V} (hI : I ∈ nbw G s (D - 1)) (hJ : J ∈ nbw G s D)
    (hK : K ∈ nbw G s D) (eI : I.headD s = t) (eJ : J.headD s = t) (eK : K.headD s = t)
    (fIJ : firstStep I ≠ firstStep J) (fIK : firstStep I ≠ firstStep K)
    (fJK : firstStep J ≠ firstStep K) : False := by
  classical
  have hD := h.five_le
  have hg := h.gir
  have hcub := h.cubic
  have hJ1 : J ∈ nbw G s (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  have hK1 : K ∈ nbw G s (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  have hI1 : I ∈ nbw G s (D - 2 + 1) := by rwa [show D - 2 + 1 = D - 1 by omega]
  have pdI := pred_end hI1
  have pdJ := pred_end hJ1
  have pdK := pred_end hK1
  set f := pos s J (D - 1) with hf
  set k := pos s K (D - 1) with hk
  set p := pos s I (D - 2) with hp
  set pK := pos s K (D - 2) with hpK
  set f2 := pos s J (D - 2) with hf2
  have nIJ : I ≠ J := fun e => fIJ (by rw [e])
  have nIK : I ≠ K := fun e => fIK (by rw [e])
  have nJK : J ≠ K := fun e => fJK (by rw [e])
  have dpf : p ≠ f := by
    have := hg.pred_ne s hI hJ (by omega) le_rfl (by rw [eI, eJ]) nIJ
    rw [pdI, pdJ] at this; exact fun e => this (by rw [e])
  have dpk : p ≠ k := by
    have := hg.pred_ne s hI hK (by omega) le_rfl (by rw [eI, eK]) nIK
    rw [pdI, pdK] at this; exact fun e => this (by rw [e])
  have dfk : f ≠ k := by
    have := hg.pred_ne s hJ hK le_rfl le_rfl (by rw [eJ, eK]) nJK
    rw [pdJ, pdK] at this; exact fun e => this (by rw [e])
  have atf : G.Adj t f := by
    have := adj_pos hJ (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hJ, eJ] at this; exact this.symm
  have atk : G.Adj t k := by
    have := adj_pos hK (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hK, eK] at this; exact this.symm
  have atp : G.Adj t p := by
    have := adj_pos hI (show D - 2 < D - 1 by omega)
    rw [show D - 2 + 1 = D - 1 by omega, pos_length hI, eI] at this; exact this.symm
  have akpK : G.Adj k pK := by
    have := adj_pos hK (show D - 2 < D by omega)
    rw [show D - 2 + 1 = D - 1 by omega] at this; exact this.symm
  have aff2 : G.Adj f f2 := by
    have := adj_pos hJ (show D - 2 < D by omega)
    rw [show D - 2 + 1 = D - 1 by omega] at this; exact this.symm
  -- the first steps
  obtain ⟨i₁, fI, hsi⟩ := firstStep_adj hI1
  obtain ⟨j₁, fJ, hsj⟩ := firstStep_adj hJ1
  obtain ⟨k₁, fK, hsk⟩ := firstStep_adj hK1
  have dij : i₁ ≠ j₁ := fun e => fIJ (by rw [fI, fJ, e])
  have dik : i₁ ≠ k₁ := fun e => fIK (by rw [fI, fK, e])
  have djk : j₁ ≠ k₁ := fun e => fJK (by rw [fJ, fK, e])
  have pI1 : pos s I 1 = i₁ := by
    have := firstStep_pos_one hI (by omega); rw [fI] at this; exact (Option.some.inj this).symm
  have pJ1 : pos s J 1 = j₁ := by
    have := firstStep_pos_one hJ (by omega); rw [fJ] at this; exact (Option.some.inj this).symm
  have pK1 : pos s K 1 = k₁ := by
    have := firstStep_pos_one hK (by omega); rw [fK] at this; exact (Option.some.inj this).symm
  -- distances
  have distt : G.dist s t = D - 1 := by
    have := hg.dist_pos s hI le_rfl (by omega); rwa [pos_length hI, eI] at this
  have distf : G.dist s f = D - 1 := hg.dist_pos s hJ (by omega) (by omega)
  have distk : G.dist s k = D - 1 := hg.dist_pos s hK (by omega) (by omega)
  have distpK : G.dist s pK = D - 2 := hg.dist_pos s hK (by omega) (by omega)
  have distf2 : G.dist s f2 = D - 2 := hg.dist_pos s hJ (by omega) (by omega)
  -- prefixes
  obtain ⟨hJ', eJ'⟩ := prefix_mem_nbw hJ (show D - 1 ≤ D by omega)
  obtain ⟨hK', eK'⟩ := prefix_mem_nbw hK (show D - 1 ≤ D by omega)
  obtain ⟨hJ2, eJ2⟩ := prefix_mem_nbw hJ (show D - 2 ≤ D by omega)
  obtain ⟨hK2, eK2⟩ := prefix_mem_nbw hK (show D - 2 ≤ D by omega)
  obtain ⟨hI', eI'⟩ := prefix_mem_nbw hI (show D - 2 ≤ D - 1 by omega)
  have fJ' : firstStep (J.drop (D - (D - 1))) = some j₁ := by
    rw [firstStep_prefix hJ (by omega) (by omega), fJ]
  have fK' : firstStep (K.drop (D - (D - 1))) = some k₁ := by
    rw [firstStep_prefix hK (by omega) (by omega), fK]
  have fJ2 : firstStep (J.drop (D - (D - 2))) = some j₁ := by
    rw [firstStep_prefix hJ (by omega) (by omega), fJ]
  have fK2 : firstStep (K.drop (D - (D - 2))) = some k₁ := by
    rw [firstStep_prefix hK (by omega) (by omega), fK]
  have fI' : firstStep (I.drop (D - 1 - (D - 2))) = some i₁ := by
    rw [firstStep_prefix hI (by omega) (by omega), fI]
  have pdK' : (K.drop (D - (D - 1))).tail.head? = some pK := by
    have := pred_prefix hK (show 1 ≤ D - 1 by omega) (show D - 1 ≤ D by omega)
    rwa [show D - 1 - 1 = D - 2 by omega] at this
  -- `y'`, the third neighbour of `k`
  have dpKt : pK ≠ t := by intro e; have := distpK; rw [e, distt] at this; omega
  have df2t : f2 ≠ t := by intro e; have := distf2; rw [e, distt] at this; omega
  obtain ⟨y', hky, hy1, hy2⟩ := third_nb hcub akpK atk.symm dpKt
  have hKy : y' :: K.drop (D - (D - 1)) ∈ nbw G s (D - 1 + 1) :=
    step_cons hK' (by rw [eK']; exact hky) (by rw [pdK']; simpa using hy1)
  have fKy : firstStep (y' :: K.drop (D - (D - 1))) = some k₁ := by
    rw [firstStep_cons hK' (by omega), fK']
  set Ky := y' :: K.drop (D - (D - 1)) with hKydef
  have hKyD : Ky ∈ nbw G s D := by rwa [show D - 1 + 1 = D by omega] at hKy
  have dyk : y' ≠ k := (G.ne_of_adj hky).symm
  have dyf : y' ≠ f := fun e => hg.no_tri atf (by rw [← e]; exact hky.symm) atk.symm
  have dyp : y' ≠ p := fun e => hg.no_tri atp (by rw [← e]; exact hky.symm) atk.symm
  -- saturation at `s`
  have satS : ∀ U U', U ∈ nbwLE G s D → U' ∈ nbwLE G s D → U.headD s = U'.headD s → U ≠ U' →
      U.headD s = t ∨ (U.headD s = f ∧ firstStep U ≠ firstStep K) ∨
        (U.headD s = k ∧ firstStep U ≠ firstStep J) :=
    fun U U' hU hU' he hne => h.theta_sat hI hJ hK eI eJ eK fIJ fIK fJK hU hU' he hne
  -- `y'` is reached from `s` only along `K`
  have uniqY : ∀ j U, U ∈ nbw G s j → j ≤ D → U.headD s = y' → U = Ky := by
    intro j U hU hj hUe
    by_contra hne
    rcases satS U Ky (mem_nbwLE hU hj) (mem_nbwLE hKyD le_rfl) (by rw [hUe]; rfl) hne with
      e | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [hUe] at e
    · exact hy2 e
    · exact dyf e
    · exact dyk e
  -- the other neighbours of `y'` are at distance `D`, not reached through `y'`
  have nbW : ∀ w, G.Adj y' w → w ≠ k →
      ∃ W, W ∈ nbw G s D ∧ W.headD s = w ∧ W.tail.head? ≠ some y' := by
    intro w hyw hwk
    obtain ⟨W, hW, eW, -⟩ := exists_nbw_of_dist h.conn s (G.dist s w) w rfl
    have hdw : G.dist s w ≤ D := h.diam s w
    have npred : W.tail.head? ≠ some y' := by
      intro e
      rcases hd : G.dist s w with _ | d
      · rw [hd, mem_nbw_zero] at hW; rw [hW] at e; simp at e
      · rw [hd] at hW
        have hW1 := drop_mem_nbw hW (show 1 ≤ d + 1 by omega)
        have e1 : (W.drop 1).headD s = y' := by
          rw [List.drop_one, List.headD_eq_head?_getD, e]; rfl
        have := uniqY _ _ hW1 (by omega) e1
        have l1 := length_of_mem_nbw hW1
        rw [this, length_of_mem_nbw hKyD] at l1
        omega
    refine ⟨W, ?_, eW, npred⟩
    have hd : G.dist s w = D := by
      by_contra hlt
      have hext := step_cons hW (by rw [eW]; exact hyw.symm)
        (by intro v hv e; rw [Option.mem_def] at hv; exact npred (by rw [hv, e]))
      have := uniqY _ _ hext (by omega) rfl
      have := (List.cons.inj this).2
      apply hwk; rw [← eW, this, eK']
    rwa [hd] at hW
  -- walks from `k₁` and `i₁` used below
  obtain ⟨hKd, eKd⟩ := dropLast_mem_nbw' hK1
  rw [pK1, eK] at eKd
  rw [pK1] at hKd
  have tKd : K.dropLast.tail.head? = some k := by
    rw [tail_head?_dropLast (by rw [length_of_mem_nbw hK]; omega), pdK]
  obtain ⟨hId, eId⟩ := dropLast_mem_nbw' hI1
  rw [pI1, eI] at eId
  rw [pI1] at hId
  have tId : I.dropLast.tail.head? = some p := by
    rw [tail_head?_dropLast (by rw [length_of_mem_nbw hI]; omega), pdI]
  -- each other neighbour of `y'` is reached along `J`
  have dirJ : ∀ w W, G.Adj y' w → w ≠ k → W ∈ nbw G s D → W.headD s = w →
      W.tail.head? ≠ some y' → firstStep W = some j₁ := by
    intro w W hyw hwk hW eW npred
    have hW1 : W ∈ nbw G s (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    obtain ⟨c, fc, hsc⟩ := firstStep_adj hW1
    obtain ⟨hWd, eWd⟩ := dropLast_mem_nbw' hW1
    have pc : pos s W 1 = c := by
      have := firstStep_pos_one hW (by omega); rw [fc] at this; exact (Option.some.inj this).symm
    rw [pc, eW] at eWd
    rw [pc] at hWd
    have tWd : W.dropLast.tail.head? = W.tail.head? :=
      tail_head?_dropLast (by rw [length_of_mem_nbw hW]; omega)
    have hB : y' :: W.dropLast ∈ nbw G c (D - 1 + 1) :=
      step_cons hWd (by rw [eWd]; exact hyw.symm)
        (by intro v hv e; rw [tWd, Option.mem_def] at hv; exact npred (by rw [hv, e]))
    rcases hg.eq_of_adj_of_three hsi hsj hsk dij dik djk hsc with rfl | rfl | rfl
    · -- along `I`: `i₁` gets a fifth repeat `y'`
      exfalso
      have hA1 : f :: I.dropLast ∈ nbw G c (D - 2 + 1) :=
        step_cons hId (by rw [eId]; exact atf) (by rw [tId]; simpa using dpf.symm)
      obtain ⟨hB1, eB1, -, -⟩ := prepend_step hsc.symm hJ' (fun _ => by rw [fJ']; simpa using dij.symm)
      obtain ⟨hA2, eA2, -, -⟩ := prepend_step hsc.symm hJ2 (fun _ => by rw [fJ2]; simpa using dij.symm)
      have hB2 : f2 :: f :: I.dropLast ∈ nbw G c (D - 2 + 1 + 1) :=
        step_cons hA1 (by exact aff2) (by
          simp only [List.tail_cons]; rw [head?_of_mem_nbw hId, eId]; simpa using df2t)
      have hA3 : k :: I.dropLast ∈ nbw G c (D - 2 + 1) :=
        step_cons hId (by rw [eId]; exact atk) (by rw [tId]; simpa using dpk.symm)
      obtain ⟨hB3, eB3, -, -⟩ := prepend_step hsc.symm hK' (fun _ => by rw [fK']; simpa using dik.symm)
      obtain ⟨hA4, eA4, -, -⟩ := prepend_step hsc.symm hK2 (fun _ => by rw [fK2]; simpa using dik.symm)
      have hB4 : pK :: k :: I.dropLast ∈ nbw G c (D - 2 + 1 + 1) :=
        step_cons hA3 (by exact akpK) (by
          simp only [List.tail_cons]; rw [head?_of_mem_nbw hId, eId]; simpa using dpKt)
      have hP2 : y' :: k :: I.dropLast ∈ nbw G c (D - 2 + 1 + 1) :=
        step_cons hA3 (by exact hky) (by
          simp only [List.tail_cons]; rw [head?_of_mem_nbw hId, eId]; simpa using hy2)
      have nP : y' :: W.dropLast ≠ y' :: k :: I.dropLast := by
        intro e
        have := congrArg (fun l => List.headD l c) (List.cons.inj e).2
        simp only [List.headD_cons] at this
        rw [eWd] at this; exact hwk this
      have df2k : f2 ≠ k := by intro e; have := distf2; rw [e, distk] at this; omega
      have dfpK : f ≠ pK := by intro e; have := distf; rw [e, distpK] at this; omega
      have df2pK : f2 ≠ pK := by
        intro e
        have := hg.unique s (mem_nbwLE (D := D - 1) hJ2 (by omega)) (mem_nbwLE (D := D - 1) hK2 (by omega))
          (by rw [eJ2, eK2]; exact e)
        have := congrArg firstStep this
        rw [fJ2, fK2] at this
        exact djk (Option.some.inj this)
      rcases h.sat2222 c (e₁ := f) (e₂ := f2) (e₃ := k) (e₄ := pK) aff2.ne dfk dfpK df2k df2pK
          akpK.ne
          (mem_nbwLE hA1 (by omega)) (mem_nbwLE hB1 (by omega)) rfl (by rw [eB1, eJ'])
          (ne_of_length_ne hA1 hB1 (by omega))
          (mem_nbwLE hA2 (by omega)) (mem_nbwLE hB2 (by omega)) (by rw [eA2, eJ2]) rfl
          (ne_of_length_ne hA2 hB2 (by omega))
          (mem_nbwLE hA3 (by omega)) (mem_nbwLE hB3 (by omega)) rfl (by rw [eB3, eK'])
          (ne_of_length_ne hA3 hB3 (by omega))
          (mem_nbwLE hA4 (by omega)) (mem_nbwLE hB4 (by omega)) (by rw [eA4, eK2]) rfl
          (ne_of_length_ne hA4 hB4 (by omega))
          (mem_nbwLE hB (by omega)) (mem_nbwLE hP2 (by omega)) rfl nP with
        ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [List.headD_cons] at e
      · exact dyf e
      · exact hg.no_quad aff2.symm atf.symm atk (by rw [← e]; exact hky)
          (by intro e'; have := distf2; rw [e', distt] at this; omega) dfk
      · exact dyk e
      · exact hy1 e
    · exact fc
    · -- along `K`: `k₁` gets five repeats
      exfalso
      obtain ⟨hB1, eB1, fB1, -⟩ := prepend_step hsc.symm hI (fun _ => by rw [fI]; simpa using dik)
      obtain ⟨hA2, eA2, -, -⟩ := prepend_step hsc.symm hI' (fun _ => by rw [fI']; simpa using dik)
      have hB2 : p :: K.dropLast ∈ nbw G c (D - 1 + 1) :=
        step_cons hKd (by rw [eKd]; exact atp) (by rw [tKd]; simpa using dpk)
      obtain ⟨hA3, eA3, fA3, -⟩ := prepend_step hsc.symm hJ' (fun _ => by rw [fJ']; simpa using djk)
      have hB3 : f :: K.dropLast ∈ nbw G c (D - 1 + 1) :=
        step_cons hKd (by rw [eKd]; exact atf) (by rw [tKd]; simpa using dfk)
      have hKy1 : Ky ∈ nbw G s (D - 1 + 1) := hKy
      obtain ⟨hA4, eA4⟩ := dropLast_mem_nbw' hKy1
      have pKy1 : pos s Ky 1 = c := by
        have := firstStep_pos_one hKyD (by omega); rw [fKy] at this; exact (Option.some.inj this).symm
      rw [pKy1] at hA4 eA4
      have tA4 : Ky.dropLast.tail.head? = some k := by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw hKyD]; omega), hKydef, List.tail_cons,
          head?_of_mem_nbw hK', eK']
      have hP2 : w :: Ky.dropLast ∈ nbw G c (D - 1 + 1) :=
        step_cons hA4 (by rw [eA4]; exact hyw) (by rw [tA4]; simpa using hwk)
      have nB3 : (J.drop (D - (D - 1))).dropLast ++ [s, c] ≠ f :: K.dropLast := by
        intro e
        have := congrArg firstStep e
        rw [fA3, firstStep_cons hKd (by omega)] at this
        exact firstStep_dropLast_ne (show K ∈ nbw G s (D - 2 + 2) by
          rwa [show D - 2 + 2 = D by omega]) this.symm
      rcases h.sat2222 c (e₁ := t) (e₂ := p) (e₃ := f) (e₄ := y') atp.ne atf.ne hy2.symm dpf
          dyp.symm dyf.symm
          (mem_nbwLE hKd (by omega)) (mem_nbwLE hB1 (by omega)) eKd (by rw [eB1, eI])
          (ne_of_length_ne hKd hB1 (by omega))
          (mem_nbwLE hA2 (by omega)) (mem_nbwLE hB2 (by omega)) (by rw [eA2, eI']) rfl
          (ne_of_length_ne hA2 hB2 (by omega))
          (mem_nbwLE hA3 (by omega)) (mem_nbwLE hB3 (by omega)) (by rw [eA3, eJ']) rfl nB3
          (mem_nbwLE hA4 (by omega)) (mem_nbwLE hB (by omega)) eA4 rfl
          (ne_of_length_ne hA4 hB (by omega))
          (mem_nbwLE hWd (by omega)) (mem_nbwLE hP2 (by omega)) (by rw [eWd]; rfl)
          (ne_of_length_ne hWd hP2 (by omega)) with
        ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [eWd] at e
      · exact hg.no_tri atk hky (by rw [← e]; exact hyw)
      · exact hg.no_quad atp.symm atk hky (by rw [← e]; exact hyw) dpk hy2.symm
      · exact hg.no_quad atf.symm atk hky (by rw [← e]; exact hyw) dfk hy2.symm
      · rw [e] at hyw; exact hyw.ne rfl
  -- `j₁`, `j₂` and the third neighbour of `j₁`
  set j₂ := pos s J 2 with hj₂
  have aj12 : G.Adj j₁ j₂ := by
    have := adj_pos hJ (show 1 < D by omega); rwa [pJ1] at this
  have dsj2 : s ≠ j₂ := by
    intro e
    have := hg.dist_pos s hJ (show 2 ≤ D by omega) (by omega)
    rw [← hj₂, ← e, SimpleGraph.dist_self] at this; omega
  obtain ⟨j', hj', hj's, hj'2⟩ := third_nb hcub hsj.symm aj12 dsj2
  -- the reversed walks: saturation at `t`
  obtain ⟨hIr, eIr⟩ := reverse_mem_nbw hI
  obtain ⟨hJr, eJr⟩ := reverse_mem_nbw hJ
  obtain ⟨hKr, eKr⟩ := reverse_mem_nbw hK
  rw [eI] at hIr eIr
  rw [eJ] at hJr eJr
  rw [eK] at hKr eKr
  have fIr : firstStep I.reverse = some p := by
    rw [firstStep_reverse (by rw [length_of_mem_nbw hI]; omega), pdI]
  have fJr : firstStep J.reverse = some f := by
    rw [firstStep_reverse (by rw [length_of_mem_nbw hJ]; omega), pdJ]
  have fKr : firstStep K.reverse = some k := by
    rw [firstStep_reverse (by rw [length_of_mem_nbw hK]; omega), pdK]
  have rJ1 : pos t J.reverse (D - 1) = j₁ := by
    have := pos_reverse hJ (show D - 1 ≤ D by omega)
    rw [eJ, show D - (D - 1) = 1 by omega, pJ1] at this; exact this
  have rK1 : pos t K.reverse (D - 1) = k₁ := by
    have := pos_reverse hK (show D - 1 ≤ D by omega)
    rw [eK, show D - (D - 1) = 1 by omega, pK1] at this; exact this
  have satT : ∀ U U', U ∈ nbwLE G t D → U' ∈ nbwLE G t D → U.headD t = U'.headD t → U ≠ U' →
      U.headD t = s ∨ (U.headD t = j₁ ∧ firstStep U ≠ some k) ∨
        (U.headD t = k₁ ∧ firstStep U ≠ some f) := by
    intro U U' hU hU' he hne
    have := h.theta_sat hIr hJr hKr eIr eJr eKr (by rw [fIr, fJr]; simpa using dpf)
      (by rw [fIr, fKr]; simpa using dpk) (by rw [fJr, fKr]; simpa using dfk) hU hU' he hne
    rwa [rJ1, rK1, fJr, fKr] at this
  -- the walk `J` from `j₂` to `t`
  obtain ⟨hJd, eJd⟩ := dropLast_mem_nbw' hJ1
  rw [pJ1, eJ] at eJd
  rw [pJ1] at hJd
  have hJd' : J.dropLast ∈ nbw G j₁ (D - 2 + 1) := by rwa [show D - 2 + 1 = D - 1 by omega]
  obtain ⟨hJJ, eJJ⟩ := dropLast_mem_nbw' hJd'
  have pJJ : pos j₁ J.dropLast 1 = j₂ := by
    have e1 := firstStep_pos_one hJd (by omega)
    have e2 := firstStep_dropLast_eq (show J ∈ nbw G s (D - 2 + 2) by
      rwa [show D - 2 + 2 = D by omega])
    rw [e1] at e2; exact Option.some.inj e2
  rw [pJJ, eJd] at eJJ
  rw [pJJ] at hJJ
  set JJ := J.dropLast.dropLast with hJJdef
  have tJJ : JJ.tail.head? = some f := by
    rw [hJJdef, tail_head?_dropLast (by rw [length_of_mem_nbw hJd]; omega),
      tail_head?_dropLast (by rw [length_of_mem_nbw hJ]; omega), pdJ]
  -- no walk from `j₁` to `y'` along the other neighbours of `y'` passes through `j₂`
  have viaj2 : ∀ (Vw : List V) (w : V), Vw ∈ nbw G j₁ D → Vw.headD j₁ = y' →
      Vw.tail.head? = some w → w ≠ k → firstStep Vw ≠ some j₂ := by
    intro Vw w hV eV pV hwk fV
    have hV1 : Vw ∈ nbw G j₁ (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    obtain ⟨hVV, eVV⟩ := dropLast_mem_nbw' hV1
    have pV1 : pos j₁ Vw 1 = j₂ := by
      have := firstStep_pos_one hV (by omega); rw [fV] at this; exact (Option.some.inj this).symm
    rw [pV1, eV] at eVV
    rw [pV1] at hVV
    -- `T`: from `j₂` along `J` to `t`, then `k`, `y'`
    have hT1 : k :: JJ ∈ nbw G j₂ (D - 2 + 1) :=
      step_cons hJJ (by rw [eJJ]; exact atk) (by rw [tJJ]; simpa using dfk.symm)
    have hT : y' :: k :: JJ ∈ nbw G j₂ (D - 2 + 1 + 1) :=
      step_cons hT1 (by exact hky) (by
        simp only [List.tail_cons]; rw [head?_of_mem_nbw hJJ, eJJ]; simpa using hy2)
    have fT : firstStep (y' :: k :: JJ) = firstStep JJ := by
      rw [firstStep_cons hT1 (by omega), firstStep_cons hJJ (by omega)]
    obtain ⟨a, fa, hja⟩ := firstStep_adj (show Vw.dropLast ∈ nbw G j₂ (D - 2 + 1) by
      rwa [show D - 2 + 1 = D - 1 by omega])
    have naJJ : some a ≠ firstStep JJ := by
      rw [← fa, ← fT]
      exact hg.firstStep_ne j₂ hVV hT (by omega) (by omega) (by rw [eVV]; rfl)
        (ne_of_length_ne hVV hT (by omega))
    -- the walk from `t` along `f` to `a`
    obtain ⟨hJJr, eJJr⟩ := reverse_mem_nbw hJJ
    rw [eJJ] at hJJr eJJr
    have hWf : a :: JJ.reverse ∈ nbw G t (D - 2 + 1) :=
      step_cons hJJr (by rw [eJJr]; exact hja) (by
        rw [reverse_tail_head? (by rw [length_of_mem_nbw hJJ]; omega)]
        intro v hv e; subst e; exact naJJ (Option.mem_def.mp hv).symm)
    have fWf : firstStep (a :: JJ.reverse) = some f := by
      rw [firstStep_cons hJJr (by omega), firstStep_reverse (by rw [length_of_mem_nbw hJJ]; omega), tJJ]
    -- the walk from `t` along `k`, `y'`, then back along `Vw` to `a`
    have hB0 : [y', k, t] ∈ nbw G t 2 := step_cons (step1 atk) (by exact hky) (by simpa using hy2)
    obtain ⟨hVr, eVr⟩ := reverse_mem_nbw hVV
    rw [eVV] at hVr eVr
    obtain ⟨hpp, epp⟩ := prefix_mem_nbw hVr (show D - 2 ≤ D - 1 by omega)
    have epa : (Vw.dropLast.reverse.drop (D - 1 - (D - 2))).headD y' = a := by
      rw [epp]
      have := pos_reverse hVV (show D - 2 ≤ D - 1 by omega)
      rw [eVV, show D - 1 - (D - 2) = 1 by omega] at this
      rw [this]
      have := firstStep_pos_one hVV (by omega); rw [fa] at this; exact (Option.some.inj this).symm
    have fpp : firstStep (Vw.dropLast.reverse.drop (D - 1 - (D - 2))) = some w := by
      rw [firstStep_prefix hVr (by omega) (by omega),
        firstStep_reverse (by rw [length_of_mem_nbw hVV]; omega),
        tail_head?_dropLast (by rw [length_of_mem_nbw hV]; omega), pV]
    obtain ⟨hWk, eWk, -⟩ := append_mem_nbw hB0 hpp (by
      intro v hv
      rw [getLast?_dropLast_eq_firstStep (by rw [length_of_mem_nbw hpp]; omega), fpp,
        Option.mem_def, Option.some.injEq] at hv
      subst hv; simpa using hwk)
    have fWk : firstStep ((Vw.dropLast.reverse.drop (D - 1 - (D - 2))).dropLast ++ [y', k, t]) =
        some k := by
      rw [firstStep_append (by simp)]; rfl
    rcases satT _ _ (mem_nbwLE hWf (by omega)) (mem_nbwLE hWk (by omega))
        (by rw [eWk]; simp only [List.headD_cons]; exact epa.symm)
        (ne_of_length_ne hWf hWk (by omega)) with e₁ | ⟨e₁, -⟩ | ⟨-, e₁⟩
    · simp only [List.headD_cons] at e₁
      subst e₁
      exact hg.no_tri hsj aj12 hja
    · rcases satT _ _ (mem_nbwLE hWk (by omega)) (mem_nbwLE hWf (by omega))
          (by rw [eWk]; simp only [List.headD_cons]; exact epa)
          (ne_of_length_ne hWk hWf (by omega)) with e₂ | ⟨-, e₂⟩ | ⟨e₂, -⟩
      · rw [eWk] at e₂; simp only [List.headD_cons] at e₁ e₂; rw [epa] at e₂; subst e₂
        exact hg.no_tri hsj aj12 hja
      · exact e₂ fWk
      · rw [eWk] at e₂; simp only [List.headD_cons] at e₁ e₂; rw [epa] at e₂
        exact djk (e₁.symm.trans e₂)
    · exact e₁ fWf
  -- the two other neighbours of `y'`
  have hcard : #((G.neighborFinset y').erase k) = 2 := by
    rw [card_erase_of_mem (by simpa using hky.symm), card_neighborFinset_eq_degree, hcub y']
  obtain ⟨y₁, y₂, h12, hyy⟩ := card_eq_two.mp hcard
  have m1 : y₁ ∈ (G.neighborFinset y').erase k := by rw [hyy]; simp
  have m2 : y₂ ∈ (G.neighborFinset y').erase k := by rw [hyy]; simp
  rw [mem_erase, mem_neighborFinset] at m1 m2
  -- from `j₁`, the walks to `y'` through `y₁` and `y₂`
  have viaW : ∀ w, G.Adj y' w → w ≠ k → ∃ Vw, Vw ∈ nbw G j₁ D ∧ Vw.headD j₁ = y' ∧
      Vw.tail.head? = some w ∧ firstStep Vw ≠ some s ∧ firstStep Vw ≠ some j₂ := by
    intro w hyw hwk
    obtain ⟨W, hW, eW, np⟩ := nbW w hyw hwk
    have fW := dirJ w W hyw hwk hW eW np
    have hW1 : W ∈ nbw G s (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    obtain ⟨hWd, eWd⟩ := dropLast_mem_nbw' hW1
    have pc : pos s W 1 = j₁ := by
      have := firstStep_pos_one hW (by omega); rw [fW] at this; exact (Option.some.inj this).symm
    rw [pc, eW] at eWd
    rw [pc] at hWd
    have tWd : W.dropLast.tail.head? = W.tail.head? :=
      tail_head?_dropLast (by rw [length_of_mem_nbw hW]; omega)
    have hV : y' :: W.dropLast ∈ nbw G j₁ (D - 1 + 1) :=
      step_cons hWd (by rw [eWd]; exact hyw.symm)
        (by intro v hv e; rw [tWd, Option.mem_def] at hv; exact np (by rw [hv, e]))
    rw [show D - 1 + 1 = D by omega] at hV
    have fV : firstStep (y' :: W.dropLast) ≠ some s := by
      rw [firstStep_cons hWd (by omega)]
      exact firstStep_dropLast_ne (show W ∈ nbw G s (D - 2 + 2) by rwa [show D - 2 + 2 = D by omega])
    have pV : (y' :: W.dropLast).tail.head? = some w := by
      rw [List.tail_cons, head?_of_mem_nbw hWd, eWd]
    exact ⟨_, hV, rfl, pV, fV, viaj2 _ w hV rfl pV hwk⟩
  obtain ⟨V₁, hV₁, eV₁, pV₁, sV₁, jV₁⟩ := viaW y₁ m1.2 m1.1
  obtain ⟨V₂, hV₂, eV₂, pV₂, sV₂, jV₂⟩ := viaW y₂ m2.2 m2.1
  have hne : V₁ ≠ V₂ := by
    intro e; rw [e, pV₂, Option.some.injEq] at pV₁; exact h12 pV₁.symm
  have hfs := hg.firstStep_ne j₁ hV₁ hV₂ le_rfl le_rfl (by rw [eV₁, eV₂]) hne
  have third : ∀ (Vw : List V), Vw ∈ nbw G j₁ D → firstStep Vw ≠ some s → firstStep Vw ≠ some j₂ →
      firstStep Vw = some j' := by
    intro Vw hV hs h2
    obtain ⟨c, fc, hc⟩ := firstStep_adj (show Vw ∈ nbw G j₁ (D - 1 + 1) by
      rwa [show D - 1 + 1 = D by omega])
    rcases hg.eq_of_adj_of_three hsj.symm aj12 hj' dsj2 hj's.symm hj'2.symm hc with rfl | rfl | rfl
    · exact absurd fc hs
    · exact absurd fc h2
    · exact fc
  exact hfs (by rw [third V₁ hV₁ sV₁ jV₁, third V₂ hV₂ sV₂ jV₂])

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
