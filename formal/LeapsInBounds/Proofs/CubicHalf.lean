module

public import LeapsInBounds.Proofs.CubicMain
import Mathlib.Tactic

/-!
# An even cycle leaving an odd cycle contains a whole `(D-1)`-arc of it

`x` lies on an odd cycle `C` (arcs `Y` along `a`, `Z` along `b`) and two `2D`-cycles. If one of them,
`E1 = (A1, B1)`, leaves `x` along `a` and the third direction `c`, then `Y` is the `(D-1)`-prefix of `A1`
(`half_l33`). Proof: the Intersection Lemma at `x` with `E1` and `α₁ = b`; case (ii) along `c` is
`main_cfg`, case (ii) along `a` is `iia_kill`, case (iii) is `no_odd_nb`.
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

/-- An odd cycle and two even cycles with different ends saturate `x`. -/
theorem sat3 {x : V} {Y Z A1 B1 A2 B2 : List V} (o : OddAt G D x Y Z) (e1 : EvenAt G D x A1 B1)
    (e2 : EvenAt G D x A2 B2) (d12 : A1.headD x ≠ A2.headD x) :
    SatBy G D x [(Y, (Y.headD x) :: Z), ((Z.headD x) :: Y, Z), (A1, B1), (A2, B2)] := by
  have hg := h.gir
  have hD := h.five_le
  have d1 := h.even_odd_end e1 o
  have d2 := h.even_odd_end e1 o.symm
  have d3 := h.even_odd_end e2 o
  have d4 := h.even_odd_end e2 o.symm
  exact h.satBy_of_2222 x o.adj.ne (Ne.symm d1) (Ne.symm d3) (Ne.symm d2) (Ne.symm d4) d12
    (mem_nbwLE o.hY (by omega)) (mem_nbwLE (o.symm.long hg) le_rfl) rfl rfl
    (ne_of_length_ne o.hY (o.symm.long hg) (by omega))
    (mem_nbwLE (o.long hg) le_rfl) (mem_nbwLE o.hZ (by omega)) rfl rfl
    (ne_of_length_ne (o.long hg) o.hZ (by omega))
    (mem_nbwLE e1.hA le_rfl) (mem_nbwLE e1.hB le_rfl) rfl e1.he.symm (fun e => e1.fne (by rw [e]))
    (mem_nbwLE e2.hA le_rfl) (mem_nbwLE e2.hB le_rfl) rfl e2.he.symm (fun e => e2.fne (by rw [e]))

/-- The neighbour `pos Z 1` of `x` on an odd cycle lies on no odd cycle avoiding `x`. -/
theorem no_odd_nb {x : V} {Y Z U U' : List V} (o : OddAt G D x Y Z)
    (hU : U ∈ nbw G (pos x Z 1) (D - 1)) (hU' : U' ∈ nbw G (pos x Z 1) D)
    (eU : U.headD (pos x Z 1) = U'.headD (pos x Z 1)) (fUU : firstStep U ≠ firstStep U')
    (fU : firstStep U ≠ some x) (fU' : firstStep U' ≠ some x) : False := by
  have hg := h.gir
  obtain ⟨On, -, fO⟩ := oddAt_of_pair hg hU hU' eU fUU
  obtain ⟨oS, -, -, fB, -, -, -⟩ := o.shift hg
  exact h.two_odd On oS (fun hh => fU' (by rw [← fO, hh.2, fB])) (fun hh => fU (by rw [hh.1, fB]))

/-- **Case (ii) along `a` is impossible.** `E1 = (A1, B1)` along `a, c`; `E2 = (W, Q)` along `b, a`,
with `Q` agreeing with `A1` up to position `D - 1`. -/
theorem iia_kill {x : V} {Y Z A1 B1 W Q : List V} (o : OddAt G D x Y Z) (e1 : EvenAt G D x A1 B1)
    (e2 : EvenAt G D x W Q) (d12 : A1.headD x ≠ W.headD x) (fA1 : firstStep A1 = firstStep Y)
    (fB1 : firstStep B1 ≠ firstStep Z) (fW : firstStep W = firstStep Z)
    (agQ : ∀ i, i ≤ D - 1 → pos x Q i = pos x A1 i) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have ez1 := h.even_odd_end e1 o.symm
  have ez2 := h.even_odd_end e2 o.symm
  by_cases hall : ∀ i, i ≤ D - 1 → pos x A1 i = pos x Y i
  · -- `y` would have four neighbours
    set y := Y.headD x with hy
    have yA : pos x A1 (D - 1) = y := by rw [hall _ le_rfl, pos_length o.hY]
    have yQ : pos x Q (D - 1) = y := by rw [agQ _ le_rfl, yA]
    have ay1 : G.Adj y (pos x Y (D - 2)) := by
      have := adj_pos o.hY (show D - 2 < D - 1 by omega)
      rw [show D - 2 + 1 = D - 1 by omega, pos_length o.hY] at this; exact this.symm
    have ayz : G.Adj y (Z.headD x) := o.adj
    have ayω : G.Adj y (A1.headD x) := by
      have := adj_pos e1.hA (show D - 1 < D by omega)
      rwa [show D - 1 + 1 = D by omega, pos_length e1.hA, yA] at this
    have ayγ : G.Adj y (Q.headD x) := by
      have := adj_pos e2.hB (show D - 1 < D by omega)
      rwa [show D - 1 + 1 = D by omega, pos_length e2.hB, yQ] at this
    have d1 : pos x Y (D - 2) ≠ Z.headD x := (o.symm.end_ne_pred hg).symm
    have d2 : pos x Y (D - 2) ≠ A1.headD x := by
      rw [← hall _ (by omega), ← pos_length e1.hA]
      intro hh; have := hg.pos_inj x e1.hA le_rfl (by omega) le_rfl hh; omega
    have d3 : Z.headD x ≠ A1.headD x := Ne.symm ez1
    have dγ : Q.headD x = pos x Y (D - 2) ∨ Q.headD x = Z.headD x ∨ Q.headD x = A1.headD x :=
      hg.eq_of_adj_of_three ay1 ayz ayω d1 d2 d3 ayγ
    rcases dγ with e | e | e
    · rw [← hall _ (by omega), ← agQ _ (by omega), ← pos_length e2.hB] at e
      have := hg.pos_inj x e2.hB le_rfl le_rfl (by omega) e; omega
    · exact ez2 (by rw [e2.he, e])
    · exact d12 (by rw [e2.he, e])
  -- the vertex `u` where `C` leaves `A1`
  push Not at hall
  have hex : ∃ i, i ≤ D - 1 ∧ pos x A1 i ≠ pos x Y i := by
    obtain ⟨i, hi, hne⟩ := hall; exact ⟨i, hi, hne⟩
  set i0 := Nat.find hex with hi0
  obtain ⟨hi0D, hi0ne⟩ := Nat.find_spec hex
  have hmin : ∀ i, i < i0 → pos x A1 i = pos x Y i := by
    intro i hi; have := Nat.find_min hex hi; by_contra hc; exact this ⟨by omega, hc⟩
  have hi02 : 2 ≤ i0 := by
    by_contra hc
    rcases (show i0 = 0 ∨ i0 = 1 by omega) with e | e
    · rw [← hi0, e, pos_zero e1.hA, pos_zero o.hY] at hi0ne; exact hi0ne rfl
    · apply hi0ne; rw [← hi0, e]
      apply Option.some.inj
      rw [← firstStep_pos_one e1.hA (by omega), ← firstStep_pos_one o.hY (by omega), fA1]
  set j := i0 - 1 with hj
  have hj1 : 1 ≤ j := by omega
  have hjD : j ≤ D - 2 := by omega
  have agj : ∀ i, i ≤ j → pos x A1 i = pos x Y i := fun i hi => hmin i (by omega)
  have nj : pos x A1 (j + 1) ≠ pos x Y (j + 1) := by rw [show j + 1 = i0 by omega]; exact hi0ne
  set u := pos x Y j with hu
  -- the three cycles seen from `u`
  obtain ⟨Fc, Bc, oc, pFc, fBc, -, pBc1⟩ := o.symm.shiftN hg j hj1 (by omega)
  obtain ⟨F1, Bk1, ev1, -, -, -, pBkA1, fF1, fBk1⟩ := e1.symm.shiftN hg j hj1 (by omega)
  obtain ⟨F2, Bk2, ev2, -, -, -, pBkA2, fF2, fBk2⟩ := e2.shiftN hg j hj1 (by omega)
  have bu1 : pos x A1 j = u := agj j le_rfl
  have bu2 : pos x Q j = u := by rw [agQ j (by omega), bu1]
  rw [bu1] at ev1 pBkA1
  rw [bu2] at ev2 pBkA2
  have hp1 : pos x A1 (j - 1) = pos x Y (j - 1) := agj _ (by omega)
  have hp2 : pos x Q (j - 1) = pos x Y (j - 1) := by rw [agQ _ (by omega), hp1]
  rw [hp1] at fBk1
  rw [hp2] at fBk2
  rw [agQ _ (by omega)] at fF2
  have hn : pos u Fc 1 = pos x Y (j + 1) := by rw [pFc 1 (by omega), add_comm]
  have fFc : firstStep Fc = some (pos x Y (j + 1)) := by rw [firstStep_pos_one oc.hY (by omega), hn]
  have npn : pos x Y (j - 1) ≠ pos x Y (j + 1) := Gir.pos_pred_ne_succ o.hY hj1 (by omega)
  -- the ends of `E1, E2` at `u` differ
  have eB1 : Bk1.headD u = pos x B1 (D - j) := by
    rw [← pos_length ev1.hB, show D = j + (D - j) by omega, pBkA1 _ (by omega),
      show j + (D - j) - j = D - j by omega]
  have eB2 : Bk2.headD u = pos x W (D - j) := by
    rw [← pos_length ev2.hB, show D = j + (D - j) by omega, pBkA2 _ (by omega),
      show j + (D - j) - j = D - j by omega]
  have d12u : F1.headD u ≠ F2.headD u := by
    rw [ev1.he, ev2.he, eB1, eB2]
    intro hh
    obtain ⟨h1, e1'⟩ := prefix_mem_nbw e1.hB (show D - j ≤ D by omega)
    obtain ⟨h2, e2'⟩ := prefix_mem_nbw e2.hA (show D - j ≤ D by omega)
    have := hg.unique x (mem_nbwLE h1 (by omega)) (mem_nbwLE h2 (by omega)) (by rw [e1', e2', hh])
    have hf := congrArg firstStep this
    rw [firstStep_prefix e1.hB (by omega) (by omega), firstStep_prefix e2.hA (by omega) (by omega),
      fW] at hf
    exact fB1 hf
  have hsu := h.sat3 oc ev1 ev2 d12u
  have eo1 := h.even_odd_end ev1 oc
  have eo1' := h.even_odd_end ev1 oc.symm
  have flc := oc.symm.firstStep_long hg
  have aun : G.Adj u (pos x Y (j + 1)) := adj_pos o.hY (by omega)
  have nA : firstStep F1 ≠ some (pos x Y (j + 1)) := by rw [fF1]; simpa using nj
  have nB : firstStep Bk1 ≠ some (pos x Y (j + 1)) := by rw [fBk1]; simpa using npn
  have noθ : ∀ j' W', W' ∈ nbw G u j' → j' ≤ D → W'.headD u = F1.headD u →
      firstStep W' ≠ some (pos x Y (j + 1)) := by
    intro j' W' hW' hj' eW' fW'
    have hK := hsu W' F1 (mem_nbwLE hW' hj') (mem_nbwLE ev1.hA le_rfl) eW'
      (fun e => nA (by rw [← e]; exact fW'))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨-, a⟩ | ⟨-, a⟩ | ⟨a, -⟩ | ⟨-, a⟩) | (⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩)
    · exact eo1 (by rw [a]; rfl)
    · exact eo1' (by rw [a])
    · rw [a, fF1] at fW'; exact nj (Option.some.inj fW')
    · exact d12u (by rw [a, ev2.he])
    · exact eo1 (by rw [a])
    · exact eo1' (by rw [a]; rfl)
    · rw [a, fBk1] at fW'; exact npn (Option.some.inj fW')
    · exact d12u (by rw [a])
  -- no pair of two walks of length `D` with one along `pos Y (j+1)`
  have noII : ∀ W' Q', W' ∈ nbw G u D → firstStep W' = some (pos x Y (j + 1)) →
      Q' ∈ nbw G u D → Q'.headD u = W'.headD u → firstStep Q' ≠ firstStep W' → False := by
    intro W' Q' hW' fW' hQ' eQ' fQ'
    have hK := hsu W' Q' (mem_nbwLE hW' le_rfl) (mem_nbwLE hQ' le_rfl) eQ'.symm
      (fun e => fQ' (by rw [e]))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨a, -⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩)
    · exact ne_of_length_ne hW' oc.hY (by omega) a
    · exact ne_of_length_ne hQ' oc.hZ (by omega) a
    · rw [a, fF1] at fW'; exact nj (Option.some.inj fW')
    · rw [a, fF2] at fW'; exact nj (Option.some.inj fW')
    · exact ne_of_length_ne hQ' oc.hY (by omega) a
    · exact ne_of_length_ne hW' oc.hZ (by omega) a
    · rw [a, fBk1] at fW'; exact npn (Option.some.inj fW')
    · rw [a, fBk2] at fW'; exact npn (Option.some.inj fW')
  rcases h.frame.intersection' ev1.hA ev1.hB rfl ev1.he.symm ev1.fne aun nA nB noθ with
    ⟨W', hW', fW', eW' | eW'⟩ | ⟨W', hW', fW', ⟨aW, nβ, nW2⟩ | ⟨aW, nβ, nW2⟩⟩ |
      ⟨U, U', -, hU, hU', eU, fUU, fU, fU', -⟩
  · -- (i) along `F1`
    obtain ⟨hP, eP⟩ := prefix_mem_nbw ev1.hA (show D - 1 ≤ D by omega)
    have hK := hsu _ W' (mem_nbwLE hP (by omega)) (mem_nbwLE hW' le_rfl) (by rw [eP, eW'])
      (ne_of_length_ne hP hW' (by omega))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩)
    · rw [a, flc, fBc, show j - 1 = j - 1 from rfl] at fW'
      exact npn (Option.some.inj fW')
    · exact ne_of_length_ne hP (oc.long hg) (by omega) a
    · exact ne_of_length_ne hP ev1.hA (by omega) a
    · exact ne_of_length_ne hP ev2.hA (by omega) a
    · exact ne_of_length_ne hW' oc.hY (by omega) a
    · have hf := congrArg firstStep a
      rw [firstStep_prefix ev1.hA (by omega) (by omega), fF1, fBc] at hf
      exact Gir.pos_pred_ne_succ e1.hA hj1 (by omega) (by rw [hp1, ← Option.some.inj hf])
    · rw [a, fF1] at fW'; exact nj (Option.some.inj fW')
    · rw [a, fF2] at fW'; exact nj (Option.some.inj fW')
  · -- (i) along `Bk1`
    obtain ⟨hP, eP⟩ := prefix_mem_nbw ev1.hB (show D - 1 ≤ D by omega)
    have hK := hsu _ W' (mem_nbwLE hP (by omega)) (mem_nbwLE hW' le_rfl) (by rw [eP, eW'])
      (ne_of_length_ne hP hW' (by omega))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩)
    · rw [a, flc, fBc] at fW'
      exact npn (Option.some.inj fW')
    · exact ne_of_length_ne hP (oc.long hg) (by omega) a
    · exact ne_of_length_ne hP ev1.hA (by omega) a
    · exact ne_of_length_ne hP ev2.hA (by omega) a
    · exact ne_of_length_ne hW' oc.hY (by omega) a
    · -- the back arcs of `E1` and `C` would agree up to `D - 1`
      have p1 : pos u (Bk1.drop (D - (D - 1))) (j + 1) = pos u Bc (j + 1) := by rw [a]
      rw [pos_prefix ev1.hB (by omega) (by omega), pBc1 hjD] at p1
      have p2 := pBkA1 1 (by omega)
      rw [p1] at p2
      apply fB1
      rw [firstStep_pos_one e1.hB (by omega), firstStep_pos_one o.hZ (by omega), ← p2]
    · rw [a, fF1] at fW'; exact nj (Option.some.inj fW')
    · rw [a, fF2] at fW'; exact nj (Option.some.inj fW')
  · -- (ii) along `F1`
    obtain ⟨hP, eP⟩ := prefix_mem_nbw ev1.hA (show D - 1 ≤ D by omega)
    have hQ' := step_cons hP (u := W'.headD u) (by rw [eP]; exact aW.symm) (by
      rw [pred_prefix ev1.hA (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
      simpa using nW2)
    rw [show D - 1 + 1 = D by omega] at hQ'
    exact noII W' _ hW' fW' hQ' rfl (by
      rw [firstStep_cons hP (by omega), firstStep_prefix ev1.hA (by omega) (by omega), fF1, fW']
      simpa using nj)
  · -- (ii) along `Bk1`
    obtain ⟨hP, eP⟩ := prefix_mem_nbw ev1.hB (show D - 1 ≤ D by omega)
    have hQ' := step_cons hP (u := W'.headD u) (by rw [eP]; exact aW.symm) (by
      rw [pred_prefix ev1.hB (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
      simpa using nW2)
    rw [show D - 1 + 1 = D by omega] at hQ'
    exact noII W' _ hW' fW' hQ' rfl (by
      rw [firstStep_cons hP (by omega), firstStep_prefix ev1.hB (by omega) (by omega), fBk1, fW']
      simpa using npn)
  · -- (iii): `pos Y (j+1)` is on `C`
    rw [← hn] at hU hU' eU
    exact h.no_odd_nb oc.symm hU hU' eU fUU fU fU'

/-- **An even cycle leaving `x` along `a` and the third direction contains the arc `Y`.** -/
theorem half_l33 {x : V} {Y Z A1 B1 A2 B2 : List V} (o : OddAt G D x Y Z) (e1 : EvenAt G D x A1 B1)
    (e2 : EvenAt G D x A2 B2) (d12 : A1.headD x ≠ A2.headD x) (fA1 : firstStep A1 = firstStep Y)
    (fB1 : firstStep B1 ≠ firstStep Z) : ∀ i, i ≤ D - 1 → pos x A1 i = pos x Y i := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have hs := h.sat3 o e1 e2 d12
  have ey1 := h.even_odd_end e1 o
  have ez1 := h.even_odd_end e1 o.symm
  have fl := o.firstStep_long hg
  have fl' := o.symm.firstStep_long hg
  set b := pos x Z 1 with hb
  have fZ : firstStep Z = some b := firstStep_pos_one o.hZ (by omega)
  have axb : G.Adj x b := by
    have := adj_pos o.hZ (show 0 < D - 1 by omega); rwa [pos_zero o.hZ] at this
  have nA : firstStep A1 ≠ some b := by rw [fA1, ← fZ]; exact o.fne
  have nB : firstStep B1 ≠ some b := by rw [← fZ]; exact fB1
  have nY : firstStep Y ≠ some b := by rw [← fZ]; exact o.fne
  have noθ : ∀ j W, W ∈ nbw G x j → j ≤ D → W.headD x = A1.headD x → firstStep W ≠ some b := by
    intro j W hW hj eW fW
    have hK := hs W A1 (mem_nbwLE hW hj) (mem_nbwLE e1.hA le_rfl) eW
      (fun e => nA (by rw [← e]; exact fW))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩) | (⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩)
    · exact ey1 (by rw [a]; rfl)
    · exact ez1 (by rw [a])
    · exact e1.fne (by rw [a])
    · exact d12 (by rw [a, e2.he])
    · exact ey1 (by rw [a])
    · exact ez1 (by rw [a]; rfl)
    · rw [a] at fW; exact nB fW
    · exact d12 (by rw [a])
  -- case (i): the `(D-1)`-walk is `Y`
  have caseI : ∀ P W, P ∈ nbw G x (D - 1) → W ∈ nbw G x D → P.headD x = W.headD x →
      firstStep W = some b → P = Y := by
    intro P W hP hW eP fW
    have hK := hs P W (mem_nbwLE hP (by omega)) (mem_nbwLE hW le_rfl) eP
      (ne_of_length_ne hP hW (by omega))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a⟩)
    · exact a
    · exact absurd a (ne_of_length_ne hP (o.long hg) (by omega))
    · exact absurd a (ne_of_length_ne hP e1.hA (by omega))
    · exact absurd a (ne_of_length_ne hP e2.hA (by omega))
    · exact absurd a (ne_of_length_ne hW o.hY (by omega))
    · rw [a, fl] at fW; exact absurd fW nY
    · rw [a] at fW; exact absurd fW nA
    · exact absurd a (ne_of_length_ne hP e2.hB (by omega))
  rcases h.frame.intersection' e1.hA e1.hB rfl e1.he.symm e1.fne axb nA nB noθ with
    ⟨W, hW, fW, eW | eW⟩ | ⟨W, hW, fW, ⟨aW, nβ, nW2⟩ | ⟨aW, nβ, nW2⟩⟩ |
      ⟨U, U', -, hU, hU', eU, fUU, fU, fU', -⟩
  · obtain ⟨hP, eP⟩ := prefix_mem_nbw e1.hA (show D - 1 ≤ D by omega)
    have := caseI _ W hP hW (by rw [eP, eW]) fW
    intro i hi
    rw [← this, pos_prefix e1.hA (by omega) hi]
  · exfalso
    obtain ⟨hP, eP⟩ := prefix_mem_nbw e1.hB (show D - 1 ≤ D by omega)
    have := caseI _ W hP hW (by rw [eP, eW]) fW
    have hf := congrArg firstStep this
    rw [firstStep_prefix e1.hB (by omega) (by omega)] at hf
    exact e1.fne (by rw [hf, fA1])
  · -- (ii) along `A1`
    exfalso
    obtain ⟨hP, eP⟩ := prefix_mem_nbw e1.hA (show D - 1 ≤ D by omega)
    have hQ := step_cons hP (u := W.headD x) (by rw [eP]; exact aW.symm) (by
      rw [pred_prefix e1.hA (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
      simpa using nW2)
    rw [show D - 1 + 1 = D by omega] at hQ
    have eWQ : EvenAt G D x W (W.headD x :: A1.drop (D - (D - 1))) := ⟨hW, hQ, rfl, by
      rw [firstStep_cons hP (by omega), firstStep_prefix e1.hA (by omega) (by omega), fW]
      exact fun e => nA e.symm⟩
    exact h.iia_kill o e1 eWQ (Ne.symm nβ) fA1 fB1 (by rw [fW, fZ]) (fun i hi => by
      rw [pos_cons hP hi, pos_prefix e1.hA (by omega) hi])
  · -- (ii) along `B1`: the main configuration
    exfalso
    obtain ⟨hP, eP⟩ := prefix_mem_nbw e1.hB (show D - 1 ≤ D by omega)
    have hQ := step_cons hP (u := W.headD x) (by rw [eP]; exact aW.symm) (by
      rw [pred_prefix e1.hB (show 1 ≤ D - 1 by omega) (by omega), show D - 1 - 1 = D - 2 by omega]
      simpa using nW2)
    rw [show D - 1 + 1 = D by omega] at hQ
    have fQ : firstStep (W.headD x :: B1.drop (D - (D - 1))) = firstStep B1 := by
      rw [firstStep_cons hP (by omega), firstStep_prefix e1.hB (by omega) (by omega)]
    have eWQ : EvenAt G D x W (W.headD x :: B1.drop (D - (D - 1))) := ⟨hW, hQ, rfl, by
      rw [fQ, fW]; exact fun e => nB e.symm⟩
    have hs' := h.sat3 o e1 eWQ (Ne.symm nβ)
    refine h.main_cfg e1 eWQ (fun i hi => by rw [pos_cons hP hi, pos_prefix e1.hB (by omega) hi])
      (by rw [fW]; exact nA) (Ne.symm nβ) ?_ ?_
    · intro U U' hU hU' he f1 f2
      have hK := hs' U U' hU hU' he (fun e => e1.fne (by rw [← f1, ← f2, e]))
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
      rcases hK with (⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨a, -⟩)
      · rw [a, ← fA1] at f1; exact absurd f1 e1.fne
      · rw [a, fA1] at f2; exact absurd f2.symm o.fne
      · rw [a] at f1; exact absurd f1 e1.fne
      · rw [a, fW] at f1; exact absurd f1.symm nB
      · rw [a, fl'] at f1; exact absurd f1.symm fB1
      · rw [a] at f1; exact absurd f1.symm fB1
      · exact a
      · rw [a, fW] at f2; exact absurd f2.symm nA
    · intro U U' hU hU' he f1 f2
      rw [fQ] at f1
      have hK := hs' U U' hU hU' he (fun e => nB (by rw [← f1, e, f2, fW]))
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
      rcases hK with (⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a⟩)
      · rw [a, ← fA1] at f1; exact absurd f1 e1.fne
      · rw [a, fl, ← fA1] at f1; exact absurd f1 e1.fne
      · rw [a] at f1; exact absurd f1 e1.fne
      · rw [a, fW] at f1; exact absurd f1.symm nB
      · rw [a, fW] at f2; exact absurd f2 nY
      · rw [a, fl, fW] at f2; exact absurd f2 nY
      · rw [a, fW] at f2; exact absurd f2 nA
      · exact a
  · exact (h.no_odd_nb o hU hU' eU fUU fU fU').elim

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
