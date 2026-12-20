module

public import LeapsInBounds.Proofs.CubicHalf
import Mathlib.Tactic

/-!
# No `(2D-1)`-cycles ([MPV] Theorem 3.1)

Every vertex `x` of an odd cycle `C` is saturated by `C` and two `2D`-cycles (`classify`). An even
cycle using exactly one direction of `C` at `x` contains a whole `(D-1)`-arc of `C` (`half_l33`).
Types at such an `x` (directions `a, b` of `C`, `c` off `C`):
* RL: `E1 = {a,c} ⊇ Y`, `E2 = {b,c} ⊇ Z`. At `a` the other even cycle `K` leaves `a` off `C` and
  contains `a … y z` (`side`); likewise `K'` at `b` contains `b … z y`; then `y` lies on `E1, K, K'`
  with three different ends (`rl`).
* CR: `E1 = {a,c} ⊇ Y`, `E2 = {a,b}`. At `b` the other even cycle contains `b … z y`, and `y` is of
  type RL (`cr`).
* RR (`E2 = {a,c}` too): `y` would have four neighbours.
If both even cycles at `x` use the directions of `C`, move to where one leaves `C` (`no_odd`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The odd cycle seen from the end `y` of `Y`: arcs `Y` reversed and `y z … b`. -/
theorem OddAt.atEnd {D : ℕ} {x : V} {Y Z : List V}
    (o : OddAt G D x Y Z) (hg : Gir G D) : ∃ Z', OddAt G D (Y.headD x) Y.reverse Z' ∧
      (∀ i, i ≤ D - 1 → pos (Y.headD x) Y.reverse i = pos x Y (D - 1 - i)) ∧
      (∀ i, 1 ≤ i → i ≤ D - 1 → pos (Y.headD x) Z' i = pos x Z (D - i)) := by
  have hD := hg.four_le
  obtain ⟨hYr, eYr⟩ := reverse_mem_nbw o.hY
  have hL := o.symm.long hg
  obtain ⟨hLr, -⟩ := reverse_mem_nbw hL
  simp only [List.headD_cons] at hLr
  obtain ⟨hZ', eZ'⟩ := prefix_mem_nbw hLr (show D - 1 ≤ D by omega)
  have pL : ∀ i, i ≤ D → pos (Y.headD x) ((Y.headD x) :: Z).reverse i =
      pos x ((Y.headD x) :: Z) (D - i) := by
    intro i hi; have := pos_reverse hL hi; simpa using this
  have pZ' : ∀ i, 1 ≤ i → i ≤ D - 1 →
      pos (Y.headD x) (((Y.headD x) :: Z).reverse.drop (D - (D - 1))) i = pos x Z (D - i) := by
    intro i hi1 hi
    rw [pos_prefix hLr (by omega) hi, pL i (by omega), pos_cons o.hZ (by omega)]
  have pYr : ∀ i, i ≤ D - 1 → pos (Y.headD x) Y.reverse i = pos x Y (D - 1 - i) :=
    fun i hi => pos_reverse o.hY hi
  refine ⟨_, ⟨hYr, hZ', ?_, ?_⟩, pYr, pZ'⟩
  · rw [firstStep_pos_one hYr (by omega), firstStep_pos_one hZ' (by omega), pYr 1 (by omega),
      pZ' 1 le_rfl (by omega), show D - 1 - 1 = D - 2 by omega, show D - 1 = D - 1 from rfl,
      pos_length o.hZ]
    simpa using (o.symm.end_ne_pred hg).symm
  · rw [eYr, eZ', pL _ (by omega), show D - (D - 1) = 1 by omega, pos_cons o.hZ (by omega)]
    have := adj_pos o.hZ (show 0 < D - 1 by omega); rwa [pos_zero o.hZ] at this

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- A vertex on an odd cycle has a second even cycle besides a given one. -/
theorem other_even {v : V} {Y Z A B : List V} (o : OddAt G D v Y Z) (e : EvenAt G D v A B) :
    ∃ A' B', EvenAt G D v A' B' ∧ A'.headD v ≠ A.headD v := by
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨P1, Q1, P2, Q2, ev1, ev2, d12, -, -, -, -, hs⟩ := h.classify o
  have hK := hs A B (mem_nbwLE e.hA le_rfl) (mem_nbwLE e.hB le_rfl) e.he
    (fun h' => e.fne (by rw [h']))
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
  rcases hK with (⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨a, -⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩)
  · exact absurd a (ne_of_length_ne e.hA o.hY (by omega))
  · exact absurd a (ne_of_length_ne e.hB o.hZ (by omega))
  · exact ⟨P2, Q2, ev2, by rw [a]; exact Ne.symm d12⟩
  · exact ⟨P1, Q1, ev1, by rw [a]; exact d12⟩
  · exact absurd a (ne_of_length_ne e.hB o.hY (by omega))
  · exact absurd a (ne_of_length_ne e.hA o.hZ (by omega))
  · exact ⟨P2, Q2, ev2, by rw [a, ← ev1.he]; exact Ne.symm d12⟩
  · exact ⟨P1, Q1, ev1, by rw [a, ← ev2.he]; exact d12⟩

/-- A vertex on an odd cycle lies on no three even cycles with different ends. -/
theorem three_ends {v : V} {Y Z A1 B1 A2 B2 A3 B3 : List V} (o : OddAt G D v Y Z)
    (e1 : EvenAt G D v A1 B1) (e2 : EvenAt G D v A2 B2) (e3 : EvenAt G D v A3 B3)
    (d12 : A1.headD v ≠ A2.headD v) (d13 : A1.headD v ≠ A3.headD v)
    (d23 : A2.headD v ≠ A3.headD v) : False := by
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨P1, Q1, P2, Q2, ev1, ev2, -, -, -, -, -, hs⟩ := h.classify o
  have endOf : ∀ {A B : List V}, EvenAt G D v A B →
      A.headD v = P1.headD v ∨ A.headD v = P2.headD v := by
    intro A B e
    have hK := hs A B (mem_nbwLE e.hA le_rfl) (mem_nbwLE e.hB le_rfl) e.he
      (fun h' => e.fne (by rw [h']))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨a, -⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩)
    · exact absurd a (ne_of_length_ne e.hA o.hY (by omega))
    · exact absurd a (ne_of_length_ne e.hB o.hZ (by omega))
    · exact Or.inl (by rw [a])
    · exact Or.inr (by rw [a])
    · exact absurd a (ne_of_length_ne e.hB o.hY (by omega))
    · exact absurd a (ne_of_length_ne e.hA o.hZ (by omega))
    · exact Or.inl (by rw [a]; exact ev1.he.symm)
    · exact Or.inr (by rw [a]; exact ev2.he.symm)
  rcases endOf e1 with h1 | h1 <;> rcases endOf e2 with h2 | h2 <;> rcases endOf e3 with h3 | h3 <;>
  first
  | exact d12 (h1.trans h2.symm) | exact d13 (h1.trans h3.symm) | exact d23 (h2.trans h3.symm)

/-- **The other even cycle at the neighbour `a = pos Y 1`.** `E1 = (A1, B1)` leaves `x` along `a`, and
`E2` has no walk along `a`. Then the second even cycle at `a` (besides `E1`) leaves `a` along `C`
away from `x` and off `C`, and contains the arc of `C` from `a` to `z`. -/
theorem side {x : V} {Y Z A1 B1 A2 B2 : List V} (o : OddAt G D x Y Z) (e1 : EvenAt G D x A1 B1)
    (e2 : EvenAt G D x A2 B2) (d12 : A1.headD x ≠ A2.headD x) (fA1 : firstStep A1 = firstStep Y)
    (nA2 : firstStep A2 ≠ firstStep Y) (nB2 : firstStep B2 ≠ firstStep Y) :
    ∃ Kt Ka, EvenAt G D (pos x Y 1) Kt Ka ∧
      (∀ i, i ≤ D - 2 → pos (pos x Y 1) Ka i = pos x Y (i + 1)) ∧
      pos (pos x Y 1) Ka (D - 1) = Z.headD x ∧ firstStep Kt ≠ some x ∧
      firstStep Kt ≠ some (pos x Y 2) := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have hs := h.sat3 o e1 e2 d12
  set a := pos x Y 1 with ha
  have fY : firstStep Y = some a := firstStep_pos_one o.hY (by omega)
  have pA1 : pos x A1 1 = a := by
    apply Option.some.inj; rw [← firstStep_pos_one e1.hA (by omega), fA1, fY]
  obtain ⟨oa, -, -, fPa, fQa, -, pQa⟩ := o.symm.shift hg
  obtain ⟨ea, -, -, -, -, -⟩ := e1.symm.shift hg
  rw [pA1] at ea
  obtain ⟨K1, K2, eK, dK⟩ := h.other_even oa ea
  -- no walk of the other cycle at `a` goes back to `x`
  have noX : ∀ {P Q : List V}, EvenAt G D a P Q → P.headD a ≠ pos x B1 (D - 1) →
      firstStep Q ≠ some x := by
    intro P Q eK' dP fQ
    have q1 : pos a Q 1 = x := by
      apply Option.some.inj; rw [← firstStep_pos_one eK'.hB (by omega), fQ]
    obtain ⟨es, -, fB', -, -, -⟩ := eK'.shift hg
    rw [q1] at es fB'
    have hK := hs _ _ (mem_nbwLE es.hA le_rfl) (mem_nbwLE es.hB le_rfl) es.he
      (fun e => es.fne (by rw [e]))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with (⟨a', -⟩ | ⟨-, a'⟩ | ⟨-, a'⟩ | ⟨-, a'⟩) | (⟨a', -⟩ | ⟨-, a'⟩ | ⟨-, a'⟩ | ⟨a', -⟩)
    · exact ne_of_length_ne es.hA o.hY (by omega) a'
    · exact ne_of_length_ne es.hB o.hZ (by omega) a'
    · rw [a'] at fB'; exact e1.fne (by rw [fB', fA1, fY])
    · rw [a'] at fB'; exact nB2 (by rw [fB', fY])
    · exact ne_of_length_ne es.hB o.hY (by omega) a'
    · exact ne_of_length_ne es.hA o.hZ (by omega) a'
    · -- the shifted pair is `E1`: then the end of `P` is that of `E1` at `a`
      have hQ1 : Q ∈ nbw G a (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact eK'.hB
      obtain ⟨hQd, eQd⟩ := dropLast_mem_nbw' hQ1
      rw [q1] at hQd eQd
      have p : pos x (pos a P (D - 1) :: Q.dropLast) (D - 1) = pos x B1 (D - 1) := by rw [a']
      rw [pos_cons hQd le_rfl, pos_length hQd, eQd] at p
      exact dP (by rw [eK'.he, p])
    · rw [a'] at fB'; exact nA2 (by rw [fB', fY])
  have ea' : ((pos x B1 (D - 1)) :: A1.dropLast).headD a = pos x B1 (D - 1) := rfl
  rw [ea'] at dK
  have n2 : firstStep K2 ≠ some x := noX eK dK
  have n1 : firstStep K1 ≠ some x := noX eK.symm (by rw [← eK.he]; exact dK)
  -- the neighbours of `a`
  have aax : G.Adj a x := by
    have := adj_pos o.hY (show 0 < D - 1 by omega); rw [pos_zero o.hY] at this; exact this.symm
  have aay : G.Adj a (pos x Y 2) := adj_pos o.hY (show 1 < D - 1 by omega)
  have dxy : x ≠ pos x Y 2 := by
    intro hh
    have := hg.pos_inj x o.hY (a := 0) (b := 2) (by omega) (by omega) (by omega)
      (by rw [pos_zero o.hY]; exact hh)
    omega
  have hK1 : K1 ∈ nbw G a (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact eK.hA
  have hK2 : K2 ∈ nbw G a (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact eK.hB
  obtain ⟨w1, fw1, aw1⟩ := firstStep_adj hK1
  obtain ⟨w2, fw2, aw2⟩ := firstStep_adj hK2
  obtain ⟨t, at', dtx, dty⟩ := third_nb h.cubic aax aay dxy
  have nb : ∀ w, G.Adj a w → w = x ∨ w = pos x Y 2 ∨ w = t :=
    fun w hw => hg.eq_of_adj_of_three aax aay at' dxy (Ne.symm dtx) (Ne.symm dty) hw
  -- `K` along `pos Y 2` and `t`; `half_l33` at `a`
  have fin : ∀ {Ka Kt : List V}, EvenAt G D a Ka Kt → firstStep Ka = some (pos x Y 2) →
      firstStep Kt ≠ some x → firstStep Kt ≠ some (pos x Y 2) → Ka.headD a ≠ pos x B1 (D - 1) →
      ∃ Kt Ka, EvenAt G D (pos x Y 1) Kt Ka ∧
        (∀ i, i ≤ D - 2 → pos (pos x Y 1) Ka i = pos x Y (i + 1)) ∧
        pos (pos x Y 1) Ka (D - 1) = Z.headD x ∧ firstStep Kt ≠ some x ∧
        firstStep Kt ≠ some (pos x Y 2) := by
    intro Ka Kt eKa fKa fKt fKt' dKa
    have ag := h.half_l33 oa eKa ea (by rw [ea']; exact dKa) (by rw [fKa, fQa])
      (by rw [fPa]; exact fKt)
    refine ⟨Kt, Ka, eKa.symm, fun i hi => by rw [ag i (by omega), pQa i hi], ?_, fKt, fKt'⟩
    rw [ag _ le_rfl, pos_length oa.hY]; rfl
  rcases nb w1 aw1 with e1' | e1' | e1' <;> rcases nb w2 aw2 with e2' | e2' | e2'
  · exact absurd (by rw [fw1, e1']) n1
  · exact absurd (by rw [fw1, e1']) n1
  · exact absurd (by rw [fw1, e1']) n1
  · exact absurd (by rw [fw2, e2']) n2
  · exact absurd (by rw [fw1, fw2, e1', e2']) eK.fne
  · exact fin eK (by rw [fw1, e1']) n2 (by rw [fw2, e2']; simpa using dty) dK
  · exact absurd (by rw [fw2, e2']) n2
  · exact fin eK.symm (by rw [fw2, e2']) n1 (by rw [fw1, e1']; simpa using dty)
      (by rw [← eK.he]; exact dK)
  · exact absurd (by rw [fw1, fw2, e1', e2']) eK.fne

/-- **Type RL is impossible**: `E1 ⊇ Y` along `a, c` and `E2 ⊇ Z` along `b, c`. -/
theorem rl {x : V} {Y Z A1 B1 A2 B2 : List V} (o : OddAt G D x Y Z) (e1 : EvenAt G D x A1 B1)
    (e2 : EvenAt G D x A2 B2) (ag1 : ∀ i, i ≤ D - 1 → pos x A1 i = pos x Y i)
    (ag2 : ∀ i, i ≤ D - 1 → pos x A2 i = pos x Z i) (fB1 : firstStep B1 ≠ firstStep Z)
    (fB2 : firstStep B2 ≠ firstStep Y) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have fA1 : firstStep A1 = firstStep Y := by
    rw [firstStep_pos_one e1.hA (by omega), firstStep_pos_one o.hY (by omega), ag1 1 (by omega)]
  have fA2 : firstStep A2 = firstStep Z := by
    rw [firstStep_pos_one e2.hA (by omega), firstStep_pos_one o.hZ (by omega), ag2 1 (by omega)]
  have yA1 : pos x A1 (D - 1) = Y.headD x := by rw [ag1 _ le_rfl, pos_length o.hY]
  have zA2 : pos x A2 (D - 1) = Z.headD x := by rw [ag2 _ le_rfl, pos_length o.hZ]
  have ayω1 : G.Adj (Y.headD x) (A1.headD x) := by
    have := adj_pos e1.hA (show D - 1 < D by omega)
    rwa [show D - 1 + 1 = D by omega, pos_length e1.hA, yA1] at this
  have azω2 : G.Adj (Z.headD x) (A2.headD x) := by
    have := adj_pos e2.hA (show D - 1 < D by omega)
    rwa [show D - 1 + 1 = D by omega, pos_length e2.hA, zA2] at this
  have d12 : A1.headD x ≠ A2.headD x := by
    intro e; rw [← e] at azω2
    exact hg.no_tri o.adj azω2 ayω1.symm
  obtain ⟨Kt, Ka, eK, pKa, -, fKt, -⟩ := h.side o e1 e2 d12 fA1
    (by rw [fA2]; exact fun e => o.fne e.symm) fB2
  obtain ⟨Kt', Ka', eK', -, pKa1', fKt', -⟩ := h.side o.symm e2 e1 (Ne.symm d12) fA2
    (by rw [fA1]; exact o.fne) fB1
  -- the three even cycles at `y`
  obtain ⟨F1, Bk1, ev1, -, -, -, pB1, -, -⟩ := e1.symm.shiftN hg (D - 1) (by omega) le_rfl
  obtain ⟨F2, Bk2, ev2, -, -, -, pB2, -, -⟩ := eK.shiftN hg (D - 2) (by omega) (by omega)
  obtain ⟨F3, Bk3, ev3, -, -, -, pB3, -, -⟩ := eK'.shiftN hg (D - 1) (by omega) le_rfl
  obtain ⟨Fy, By, oy, -, -, -, -⟩ := o.symm.shiftN hg (D - 1) (by omega) le_rfl
  have b2 : pos (pos x Y 1) Ka (D - 2) = Y.headD x := by
    rw [pKa _ le_rfl, show D - 2 + 1 = D - 1 by omega, pos_length o.hY]
  rw [yA1] at ev1 pB1
  rw [b2] at ev2 pB2
  rw [pKa1'] at ev3 pB3
  rw [pos_length o.hY] at oy
  have en1 : Bk1.headD (Y.headD x) = pos x B1 1 := by
    rw [← pos_length ev1.hB]; have := pB1 1 (by omega); rwa [show D - 1 + 1 = D by omega] at this
  have en2 : Bk2.headD (Y.headD x) = pos (pos x Y 1) Kt 2 := by
    rw [← pos_length ev2.hB]; have := pB2 2 (by omega); rwa [show D - 2 + 2 = D by omega] at this
  have en3 : Bk3.headD (Y.headD x) = pos (pos x Z 1) Kt' 1 := by
    rw [← pos_length ev3.hB]; have := pB3 1 (by omega); rwa [show D - 1 + 1 = D by omega] at this
  -- three walks from `x` to the three ends
  have axa : G.Adj x (pos x Y 1) := by
    have := adj_pos o.hY (show 0 < D - 1 by omega); rwa [pos_zero o.hY] at this
  have axb : G.Adj x (pos x Z 1) := by
    have := adj_pos o.hZ (show 0 < D - 1 by omega); rwa [pos_zero o.hZ] at this
  obtain ⟨hW1, eW1⟩ := prefix_mem_nbw e1.hB (show 1 ≤ D by omega)
  obtain ⟨hT2, eT2⟩ := prefix_mem_nbw eK.hA (show 2 ≤ D by omega)
  obtain ⟨hT1, eT1⟩ := prefix_mem_nbw eK'.hA (show 1 ≤ D by omega)
  obtain ⟨W3, hW3, eW3, -, -⟩ := pre axa hT2 (fun _ => by
    rw [firstStep_prefix eK.hA (by omega) (by omega)]; exact fKt)
  obtain ⟨W2, hW2, eW2, -, -⟩ := pre axb hT1 (fun _ => by
    rw [firstStep_prefix eK'.hA (by omega) (by omega)]; exact fKt')
  rw [eT2] at eW3
  rw [eT1] at eW2
  have uq : ∀ {P Q : List V} {j1 j2 : ℕ}, P ∈ nbw G x j1 → Q ∈ nbw G x j2 → j1 ≤ D - 1 →
      j2 ≤ D - 1 → j1 ≠ j2 → P.headD x ≠ Q.headD x :=
    fun hP hQ h1 h2 hne he => ne_of_length_ne hP hQ hne
      (hg.unique x (mem_nbwLE hP h1) (mem_nbwLE hQ h2) he)
  exact h.three_ends oy ev1.symm ev2.symm ev3.symm
    (by rw [en1, en2, ← eW1, ← eW3]; exact uq hW1 hW3 (by omega) (by omega) (by omega))
    (by rw [en1, en3, ← eW1, ← eW2]; exact uq hW1 hW2 (by omega) (by omega) (by omega))
    (by rw [en2, en3, ← eW3, ← eW2]; exact uq hW3 hW2 (by omega) (by omega) (by omega))

/-- **Type CR is impossible**: `E1 ⊇ Y` along `a, c` and `E2` along `a, b`. -/
theorem cr {x : V} {Y Z A1 B1 A2 B2 : List V} (o : OddAt G D x Y Z) (e1 : EvenAt G D x A1 B1)
    (e2 : EvenAt G D x A2 B2) (d12 : A1.headD x ≠ A2.headD x)
    (ag1 : ∀ i, i ≤ D - 1 → pos x A1 i = pos x Y i) (fB1 : firstStep B1 ≠ firstStep Z)
    (_fA2 : firstStep A2 = firstStep Y) (fB2 : firstStep B2 = firstStep Z) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have fA1 : firstStep A1 = firstStep Y := by
    rw [firstStep_pos_one e1.hA (by omega), firstStep_pos_one o.hY (by omega), ag1 1 (by omega)]
  obtain ⟨Mt, Ma, eM, pMa, pMa1, -, -⟩ := h.side o.symm e2.symm e1
    (by rw [← e2.he]; exact Ne.symm d12) fB2 (by rw [fA1]; exact o.fne) fB1
  obtain ⟨Z', oy, pYr, pZ'⟩ := o.atEnd hg
  -- `E1` and `M` seen from `y`
  obtain ⟨F1, Bk1, ev1, -, -, pBk1, -, fF1, -⟩ := e1.symm.shiftN hg (D - 1) (by omega) le_rfl
  obtain ⟨F, Bk, evM, -, -, pBk, -, fF, -⟩ := eM.shiftN hg (D - 1) (by omega) le_rfl
  rw [ag1 _ le_rfl, pos_length o.hY] at ev1 pBk1
  rw [pMa1] at evM pBk
  rw [show D - 1 + 1 = D by omega, pos_length e1.hA] at fF1
  rw [show D - 1 + 1 = D by omega, pos_length eM.hB] at fF
  -- the end of `M` is not `pos Y (D-2)`
  obtain ⟨ob, -, eb2, -, -, -, -⟩ := o.shift hg
  have nM := h.even_odd_end eM.symm ob.symm
  rw [eb2] at nM
  refine h.rl oy ev1.symm evM.symm (fun i hi => by rw [pBk1 i hi, ag1 _ (by omega), pYr i hi])
    (fun i hi => ?_) ?_ ?_
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [pos_zero evM.hB, pos_zero oy.hZ]
    · rw [pBk i hi, pMa _ (by omega), show D - 1 - i + 1 = D - i by omega, pZ' i hi0 hi]
  · rw [fF1, firstStep_pos_one oy.hZ (by omega), pZ' 1 le_rfl (by omega),
      show D - 1 = D - 1 from rfl, pos_length o.hZ]
    simpa using h.even_odd_end e1 o.symm
  · rw [fF, firstStep_pos_one oy.hY (by omega), pYr 1 (by omega), show D - 1 - 1 = D - 2 by omega]
    simpa using nM

/-- **Type RR is impossible**: two even cycles with different ends both containing `Y`. -/
theorem rr {x : V} {Y Z A1 B1 A2 B2 : List V} (o : OddAt G D x Y Z) (e1 : EvenAt G D x A1 B1)
    (e2 : EvenAt G D x A2 B2) (d12 : A1.headD x ≠ A2.headD x)
    (ag1 : ∀ i, i ≤ D - 1 → pos x A1 i = pos x Y i)
    (ag2 : ∀ i, i ≤ D - 1 → pos x A2 i = pos x Y i) : False := by
  have hg := h.gir
  have hD := h.five_le
  have ay1 : G.Adj (Y.headD x) (pos x Y (D - 2)) := by
    have := adj_pos o.hY (show D - 2 < D - 1 by omega)
    rw [show D - 2 + 1 = D - 1 by omega, pos_length o.hY] at this; exact this.symm
  have aω : ∀ {A B : List V}, EvenAt G D x A B → (∀ i, i ≤ D - 1 → pos x A i = pos x Y i) →
      G.Adj (Y.headD x) (A.headD x) ∧ pos x Y (D - 2) ≠ A.headD x := by
    intro A B e ag
    refine ⟨?_, ?_⟩
    · have := adj_pos e.hA (show D - 1 < D by omega)
      rwa [show D - 1 + 1 = D by omega, pos_length e.hA, ag _ le_rfl, pos_length o.hY] at this
    · rw [← ag _ (by omega), ← pos_length e.hA]
      intro hh; have := hg.pos_inj x e.hA le_rfl (by omega) le_rfl hh; omega
  obtain ⟨a1, n1⟩ := aω e1 ag1
  obtain ⟨a2, n2⟩ := aω e2 ag2
  rcases hg.eq_of_adj_of_three ay1 o.adj a1 (o.symm.end_ne_pred hg).symm n1
      (Ne.symm (h.even_odd_end e1 o.symm)) a2 with e | e | e
  · exact n2 e.symm
  · exact h.even_odd_end e2 o.symm e
  · exact d12 e.symm

/-- **No even cycle at a vertex of an odd cycle uses exactly one direction of it.** -/
theorem no_half {x : V} {Y Z A1 B1 : List V} (o : OddAt G D x Y Z) (e1 : EvenAt G D x A1 B1)
    (fA1 : firstStep A1 = firstStep Y) (fB1 : firstStep B1 ≠ firstStep Z) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨A2, B2, e2, d21⟩ := h.other_even o e1
  have d12 := Ne.symm d21
  have ag1 := h.half_l33 o e1 e2 d12 fA1 fB1
  have hY1 : Y ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hY
  have hZ1 : Z ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hZ
  have hB1 : B1 ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact e1.hB
  have hA2 : A2 ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact e2.hA
  have hB2 : B2 ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact e2.hB
  obtain ⟨a, fa, ha⟩ := firstStep_adj hY1
  obtain ⟨b, fb, hb⟩ := firstStep_adj hZ1
  obtain ⟨c, fc, hc⟩ := firstStep_adj hB1
  obtain ⟨w, fw, hw⟩ := firstStep_adj hA2
  obtain ⟨v, fv, hv⟩ := firstStep_adj hB2
  have dab : a ≠ b := fun e => o.fne (by rw [fa, fb, e])
  have dac : a ≠ c := fun e => e1.fne (by rw [fA1, fa, fc, e])
  have dbc : b ≠ c := fun e => fB1 (by rw [fc, fb, e])
  rcases hg.eq_of_adj_of_three ha hb hc dab dac dbc hw with ew | ew | ew <;>
  rcases hg.eq_of_adj_of_three ha hb hc dab dac dbc hv with ev | ev | ev
  · exact e2.fne (by rw [fw, fv, ew, ev])
  · exact h.cr o e1 e2 d12 ag1 fB1 (by rw [fw, fa, ew]) (by rw [fv, fb, ev])
  · exact h.rr o e1 e2 d12 ag1 (h.half_l33 o e2 e1 d21 (by rw [fw, fa, ew])
      (by rw [fv, fb, ev]; simpa using dbc.symm))
  · exact h.cr o e1 e2.symm (by rw [← e2.he]; exact d12) ag1 fB1 (by rw [fv, fa, ev])
      (by rw [fw, fb, ew])
  · exact e2.fne (by rw [fw, fv, ew, ev])
  · exact h.rl o e1 e2 ag1 (h.half_l33 o.symm e2 e1 d21 (by rw [fw, fb, ew])
      (by rw [fv, fa, ev]; simpa using dac.symm)) fB1 (by rw [fv, fa, ev]; simpa using dac.symm)
  · exact h.rr o e1 e2.symm (by rw [← e2.he]; exact d12) ag1
      (h.half_l33 o e2.symm e1 (by rw [← e2.he]; exact d21) (by rw [fv, fa, ev])
        (by rw [fw, fb, ew]; simpa using dbc.symm))
  · exact h.rl o e1 e2.symm ag1 (h.half_l33 o.symm e2.symm e1 (by rw [← e2.he]; exact d21)
      (by rw [fv, fb, ev]) (by rw [fw, fa, ew]; simpa using dac.symm)) fB1
      (by rw [fw, fa, ew]; simpa using dac.symm)
  · exact e2.fne (by rw [fw, fv, ew, ev])

/-- An even cycle along both directions of an odd cycle leaves it somewhere: there it uses exactly
one direction of it. -/
theorem diverge {x : V} {Y Z A B : List V} (o : OddAt G D x Y Z) (e : EvenAt G D x A B)
    (fA : firstStep A = firstStep Y) (hne : ∃ i, i ≤ D - 1 ∧ pos x A i ≠ pos x Y i) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  set i0 := Nat.find hne with hi0
  obtain ⟨hi0D, hi0ne⟩ := Nat.find_spec hne
  have hmin : ∀ i, i < i0 → pos x A i = pos x Y i := by
    intro i hi; have := Nat.find_min hne hi; by_contra hc; exact this ⟨by omega, hc⟩
  have hi02 : 2 ≤ i0 := by
    by_contra hc
    rcases (show i0 = 0 ∨ i0 = 1 by omega) with e' | e'
    · rw [← hi0, e', pos_zero e.hA, pos_zero o.hY] at hi0ne; exact hi0ne rfl
    · apply hi0ne; rw [← hi0, e']
      apply Option.some.inj
      rw [← firstStep_pos_one e.hA (by omega), ← firstStep_pos_one o.hY (by omega), fA]
  set j := i0 - 1 with hj
  have nj : pos x A (j + 1) ≠ pos x Y (j + 1) := by rw [show j + 1 = i0 by omega]; exact hi0ne
  obtain ⟨Fc, Bc, oc, pFc, fBc, -, -⟩ := o.symm.shiftN hg j (by omega) (by omega)
  obtain ⟨F1, Bk1, ev, -, -, -, -, fF1, fBk1⟩ := e.symm.shiftN hg j (by omega) (by omega)
  rw [hmin j (by omega)] at ev
  rw [hmin (j - 1) (by omega)] at fBk1
  exact h.no_half oc.symm ev.symm (by rw [fBk1, fBc]) (by
    rw [fF1, firstStep_pos_one oc.hY (by omega), pFc 1 (by omega)]
    simpa using nj)

/-- **[MPV] Theorem 3.1: a `Def4` graph has no `(2D-1)`-cycle.** -/
theorem no_odd {x : V} {Y Z : List V} (o : OddAt G D x Y Z) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨A1, B1, -, -, e1, -, -, -, -, -, -, -⟩ := h.classify o
  have hY1 : Y ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hY
  have hZ1 : Z ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hZ
  have hA1 : A1 ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact e1.hA
  have hB1 : B1 ∈ nbw G x (D - 1 + 1) := by rw [show D - 1 + 1 = D by omega]; exact e1.hB
  obtain ⟨a, fa, ha⟩ := firstStep_adj hY1
  obtain ⟨b, fb, hb⟩ := firstStep_adj hZ1
  have dab : a ≠ b := fun e => o.fne (by rw [fa, fb, e])
  obtain ⟨c, hc, dca, dcb⟩ := third_nb h.cubic ha hb dab
  obtain ⟨w, fw, hw⟩ := firstStep_adj hA1
  obtain ⟨v, fv, hv⟩ := firstStep_adj hB1
  -- both directions of `C`: `E1` leaves `C` on one side
  have cpair : ∀ {A B : List V}, EvenAt G D x A B → firstStep A = firstStep Y →
      firstStep B = firstStep Z → False := by
    intro A B e fA fB
    by_cases hall : ∀ i, i ≤ D - 1 → pos x A i = pos x Y i
    · by_cases hall2 : ∀ i, i ≤ D - 1 → pos x B i = pos x Z i
      · have ay : G.Adj (Y.headD x) (A.headD x) := by
          have := adj_pos e.hA (show D - 1 < D by omega)
          rwa [show D - 1 + 1 = D by omega, pos_length e.hA, hall _ le_rfl, pos_length o.hY] at this
        have az : G.Adj (Z.headD x) (B.headD x) := by
          have := adj_pos e.hB (show D - 1 < D by omega)
          rwa [show D - 1 + 1 = D by omega, pos_length e.hB, hall2 _ le_rfl, pos_length o.hZ] at this
        rw [← e.he] at az
        exact hg.no_tri o.adj az ay.symm
      · push Not at hall2
        obtain ⟨i, hi, hne⟩ := hall2
        exact h.diverge o.symm e.symm fB ⟨i, hi, hne⟩
    · push Not at hall
      obtain ⟨i, hi, hne⟩ := hall
      exact h.diverge o e fA ⟨i, hi, hne⟩
  rcases hg.eq_of_adj_of_three ha hb hc dab (Ne.symm dca) (Ne.symm dcb) hw with ew | ew | ew <;>
  rcases hg.eq_of_adj_of_three ha hb hc dab (Ne.symm dca) (Ne.symm dcb) hv with ev | ev | ev
  · exact e1.fne (by rw [fw, fv, ew, ev])
  · exact cpair e1 (by rw [fw, fa, ew]) (by rw [fv, fb, ev])
  · exact h.no_half o e1 (by rw [fw, fa, ew]) (by rw [fv, fb, ev]; simpa using dcb)
  · exact cpair e1.symm (by rw [fv, fa, ev]) (by rw [fw, fb, ew])
  · exact e1.fne (by rw [fw, fv, ew, ev])
  · exact h.no_half o.symm e1 (by rw [fw, fb, ew]) (by rw [fv, fa, ev]; simpa using dca)
  · exact h.no_half o e1.symm (by rw [fv, fa, ev]) (by rw [fw, fb, ew]; simpa using dcb)
  · exact h.no_half o.symm e1.symm (by rw [fv, fb, ev]) (by rw [fw, fa, ew]; simpa using dca)
  · exact e1.fne (by rw [fw, fv, ew, ev])

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
