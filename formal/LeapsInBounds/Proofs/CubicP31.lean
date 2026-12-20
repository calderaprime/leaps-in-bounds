module

public import LeapsInBounds.Proofs.CubicL32
import Mathlib.Tactic

/-!
# [MPV] Prop 3.1: no two `(2D-1)`-cycles share a path of length `D - 2`

See ROADMAP.md ("Prop 3.1 PLAN"). Generic tool here: `odd_odd_even` (two different odd cycles and one
even cycle through a vertex are too many).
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

/-- **Two odd cycles and an even cycle.** A vertex does not lie on two different `(2D-1)`-cycles
(different pairs of directions) and a `2D`-cycle. -/
theorem odd_odd_even {x : V} {Y Z Y' Z' A B : List V} (o : OddAt G D x Y Z) (o' : OddAt G D x Y' Z')
    (e : EvenAt G D x A B)
    (hd : ¬ (firstStep Y = firstStep Y' ∧ firstStep Z = firstStep Z'))
    (hd' : ¬ (firstStep Y = firstStep Z' ∧ firstStep Z = firstStep Y')) : False := by
  have hg := h.gir
  have hD := h.five_le
  have d1 : Y.headD x ≠ Y'.headD x := by
    intro he; obtain ⟨a, b⟩ := h.odd_pair_unique o o' he; exact hd ⟨by rw [a], by rw [b]⟩
  have d2 : Y.headD x ≠ Z'.headD x := by
    intro he; obtain ⟨a, b⟩ := h.odd_pair_unique o o'.symm he; exact hd' ⟨by rw [a], by rw [b]⟩
  have d3 : Z.headD x ≠ Y'.headD x := by
    intro he; obtain ⟨a, b⟩ := h.odd_pair_unique o.symm o' he; exact hd' ⟨by rw [b], by rw [a]⟩
  have d4 : Z.headD x ≠ Z'.headD x := by
    intro he; obtain ⟨a, b⟩ := h.odd_pair_unique o.symm o'.symm he; exact hd ⟨by rw [b], by rw [a]⟩
  have hs := h.satBy_of_2222 x o.adj.ne d1 d2 d3 d4 o'.adj.ne
    (mem_nbwLE o.hY (by omega)) (mem_nbwLE (o.symm.long hg) le_rfl) rfl rfl
    (ne_of_length_ne o.hY (o.symm.long hg) (by omega))
    (mem_nbwLE (o.long hg) le_rfl) (mem_nbwLE o.hZ (by omega)) rfl rfl
    (ne_of_length_ne (o.long hg) o.hZ (by omega))
    (mem_nbwLE o'.hY (by omega)) (mem_nbwLE (o'.symm.long hg) le_rfl) rfl rfl
    (ne_of_length_ne o'.hY (o'.symm.long hg) (by omega))
    (mem_nbwLE (o'.long hg) le_rfl) (mem_nbwLE o'.hZ (by omega)) rfl rfl
    (ne_of_length_ne (o'.long hg) o'.hZ (by omega))
  have hK := hs A B (mem_nbwLE e.hA le_rfl) (mem_nbwLE e.hB le_rfl) e.he (fun h' => e.fne (by rw [h']))
  have eo := h.even_odd_end e o
  have eo' := h.even_odd_end e o.symm
  have eo2 := h.even_odd_end e o'
  have eo2' := h.even_odd_end e o'.symm
  have eB : A.headD x = B.headD x := e.he
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
  rcases hK with (⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩) | (⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩) <;>
    rw [a] at eo eo' eo2 eo2' <;> simp_all

end Def4

/-- The configuration of [MPV] Prop 3.1 at `x`: two odd cycles sharing a path of length `D - 2`. -/
structure P31 (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (x : V) (Y Zq E Fr : List V) : Prop where
  o1 : OddAt G D x Y Zq
  o2 : OddAt G D x E Fr
  fu : firstStep Y = firstStep E
  fqr : firstStep Zq ≠ firstStep Fr
  ag : pos x Y (D - 2) = pos x E (D - 2)
  ne : Y.headD x ≠ E.headD x

/-- The odd cycle `(Y, Zq)` seen from `y = pos Y (D - 2)`: arcs `x1 :: (reverse of Y up to y)` (along
`pos Y (D - 3)`) and `y s … v` (along `s`), ending at `x1 = pos Zq 1` and `v = pos Zq 2`. -/
theorem odd_at_far {D : ℕ} (hg : Gir G D) {x : V} {Y Z : List V} (o : OddAt G D x Y Z) :
    ∃ A₁ A₂, OddAt G D (pos x Y (D - 2)) A₁ A₂ ∧ firstStep A₁ = some (pos x Y (D - 3)) ∧
      firstStep A₂ = some (Y.headD x) ∧ A₁.headD (pos x Y (D - 2)) = pos x Z 1 ∧
      A₂.headD (pos x Y (D - 2)) = pos x Z 2 := by
  have hD := hg.four_le
  obtain ⟨hY', eY'⟩ := prefix_mem_nbw o.hY (show D - 2 ≤ D - 1 by omega)
  obtain ⟨hr, er⟩ := reverse_mem_nbw hY'
  rw [eY'] at hr er
  have fY' : firstStep (Y.drop (D - 1 - (D - 2))) = firstStep Y :=
    firstStep_prefix o.hY (by omega) (by omega)
  have hZ1 : Z ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hZ
  have fZ : firstStep Z = some (pos x Z 1) := firstStep_pos_one o.hZ (by omega)
  have ax1 : G.Adj x (pos x Z 1) := by
    have := adj_pos o.hZ (show 0 < D - 1 by omega); rwa [pos_zero o.hZ] at this
  -- `A₁ = x1 :: (Y up to y, reversed)`
  have hA₁ : pos x Z 1 :: (Y.drop (D - 1 - (D - 2))).reverse ∈ nbw G (pos x Y (D - 2)) (D - 2 + 1) :=
    step_cons hr (by rw [er]; exact ax1) (by
      rw [reverse_tail_head? (by rw [length_of_mem_nbw hY']; omega), fY']
      intro v hv e; rw [Option.mem_def] at hv; exact o.fne (by rw [hv, fZ, e]))
  have fA₁ : firstStep (pos x Z 1 :: (Y.drop (D - 1 - (D - 2))).reverse) = some (pos x Y (D - 3)) := by
    rw [firstStep_cons hr (by omega), firstStep_reverse (by rw [length_of_mem_nbw hY']; omega)]
    have := pred_end (show Y.drop (D - 1 - (D - 2)) ∈ nbw G x (D - 3 + 1) by
      rw [show D - 3 + 1 = D - 2 by omega]; exact hY')
    rw [this, pos_prefix o.hY (show D - 2 ≤ D - 1 by omega) (by omega)]
  -- `A₂ = y s … v`, from the long arc `s :: Z` reversed
  have hL := o.symm.long hg
  obtain ⟨hLr, eLr⟩ := reverse_mem_nbw hL
  simp only [List.headD_cons] at hLr eLr
  obtain ⟨hp, ep⟩ := prefix_mem_nbw hLr (show D - 2 ≤ D by omega)
  have ep' : (((Y.headD x) :: Z).reverse.drop (D - (D - 2))).headD (Y.headD x) = pos x Z 2 := by
    rw [ep]
    have := pos_reverse hL (show D - 2 ≤ D by omega)
    simp only [List.headD_cons] at this
    rw [this, show D - (D - 2) = 2 by omega, pos_cons o.hZ (by omega)]
  have fp : firstStep (((Y.headD x) :: Z).reverse.drop (D - (D - 2))) = some (Z.headD x) := by
    rw [firstStep_prefix hLr (by omega) (by omega), firstStep_reverse (by rw [length_of_mem_nbw hL]; omega),
      List.tail_cons, head?_of_mem_nbw o.hZ]
  have ays : G.Adj (pos x Y (D - 2)) (Y.headD x) := by
    have := adj_pos o.hY (show D - 2 < D - 1 by omega)
    rwa [show D - 2 + 1 = D - 1 by omega, pos_length o.hY] at this
  have nyz : Z.headD x ≠ pos x Y (D - 2) := o.symm.end_ne_pred hg
  obtain ⟨hA₂, eA₂, fA₂, -⟩ := prepend_step ays hp (fun _ => by rw [fp]; simpa using nyz)
  have fne : some (pos x Y (D - 3)) ≠ some (Y.headD x) := by
    intro e
    have := hg.pos_inj x o.hY (by omega) (show D - 3 ≤ D - 1 by omega) le_rfl
      (by rw [Option.some.inj e, pos_length o.hY])
    omega
  rw [show D - 2 + 1 = D - 1 by omega] at hA₁ hA₂
  refine ⟨_, _, ⟨hA₁, hA₂, by rw [fA₁, fA₂]; exact fne, by
      rw [eA₂, ep']; simp only [List.headD_cons]; exact adj_pos o.hZ (show 1 < D - 1 by omega)⟩,
    fA₁, fA₂, rfl, by rw [eA₂, ep']⟩

/-- Walking back along `W` from its end to position `k`. -/
lemma back {x : V} {L k : ℕ} {W : List V} (hW : W ∈ nbw G x L) (hk : k ≤ L) :
    W.reverse.drop k ∈ nbw G (W.headD x) (L - k) ∧ (W.reverse.drop k).headD (W.headD x) = pos x W k ∧
      (k < L → firstStep (W.reverse.drop k) = W.tail.head?) := by
  obtain ⟨hr, -⟩ := reverse_mem_nbw hW
  obtain ⟨hp, ep⟩ := prefix_mem_nbw hr (show L - k ≤ L by omega)
  rw [show L - (L - k) = k by omega] at hp ep
  refine ⟨hp, ?_, fun hkL => ?_⟩
  · rw [ep, pos_reverse hW (show L - k ≤ L by omega), show L - (L - k) = k by omega]
  · have := firstStep_prefix hr (show 1 ≤ L - k by omega) (show L - k ≤ L by omega)
    rw [show L - (L - k) = k by omega] at this
    rw [this, firstStep_reverse (by rw [length_of_mem_nbw hW]; omega)]

/-- Prepending one vertex to a walk (simplified interface). -/
lemma pre {a b : V} {k : ℕ} {l : List V} (hab : G.Adj a b) (hl : l ∈ nbw G b k)
    (hf : 1 ≤ k → firstStep l ≠ some a) :
    ∃ l', l' ∈ nbw G a (k + 1) ∧ l'.headD a = l.headD b ∧ firstStep l' = some b ∧
      (∀ i, i ≤ k → pos a l' (i + 1) = pos b l i) := by
  obtain ⟨h1, h2, h3, h4⟩ := prepend_step hab hl hf
  exact ⟨_, h1, h2, h3, h4⟩

namespace P31

variable {D : ℕ} {x : V} {Y Zq E Fr : List V} (c : P31 G D x Y Zq E Fr)
include c

/-- The arcs `Y`, `E` agree up to position `D - 2`. -/
theorem agree (hg : Gir G D) {i : ℕ} (hi : i ≤ D - 2) : pos x Y i = pos x E i := by
  have hD := hg.four_le
  obtain ⟨hY', eY'⟩ := prefix_mem_nbw c.o1.hY (show D - 2 ≤ D - 1 by omega)
  obtain ⟨hE', eE'⟩ := prefix_mem_nbw c.o2.hY (show D - 2 ≤ D - 1 by omega)
  have := hg.unique x (mem_nbwLE (D := D - 1) hY' (by omega)) (mem_nbwLE (D := D - 1) hE' (by omega))
    (by rw [eY', eE', c.ag])
  rw [← pos_prefix c.o1.hY (show D - 2 ≤ D - 1 by omega) hi, this,
    pos_prefix c.o2.hY (show D - 2 ≤ D - 1 by omega) hi]

abbrev K (x : V) (Y Zq E Fr : List V) : List (List V × List V) :=
  [(Y, (Y.headD x) :: Zq), ((Zq.headD x) :: Y, Zq), (E, (E.headD x) :: Fr), ((Fr.headD x) :: E, Fr)]

/-- Every known pair at `x` has a walk along the common direction. -/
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
    have := hg.eq_of_firstStep_eq x l1 l2 le_rfl le_rfl (by simp only [List.headD_cons]; exact e)
      (by rw [fl1, fl2, c.fu])
    exact c.ne (by rw [(List.cons.inj this).2])
  exact h.satBy_of_2222 x c.o1.adj.ne c.ne dyf dze dzf c.o2.adj.ne
    (mem_nbwLE c.o1.hY (by omega)) (mem_nbwLE l1' le_rfl) rfl rfl (ne_of_length_ne c.o1.hY l1' (by omega))
    (mem_nbwLE l1 le_rfl) (mem_nbwLE c.o1.hZ (by omega)) rfl rfl (ne_of_length_ne l1 c.o1.hZ (by omega))
    (mem_nbwLE c.o2.hY (by omega)) (mem_nbwLE l2' le_rfl) rfl rfl (ne_of_length_ne c.o2.hY l2' (by omega))
    (mem_nbwLE l2 le_rfl) (mem_nbwLE c.o2.hZ (by omega)) rfl rfl (ne_of_length_ne l2 c.o2.hZ (by omega))

/-- **No `{x1, x3}` cycle at `x`**: walks along `Zq`'s and `Fr`'s first steps never meet with total
length at most `2D`. -/
theorem no13 (h : Def4 G D) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂) (hsum : L₁ + L₂ ≤ 2 * D)
    (he : W₁.headD x = W₂.headD x) (f₁ : firstStep W₁ = firstStep Zq) (f₂ : firstStep W₂ = firstStep Fr) :
    False := by
  have hg := h.gir
  have hf : firstStep W₁ ≠ firstStep W₂ := by rw [f₁, f₂]; exact c.fqr
  obtain ⟨U₁, U₂, -, -, hK, fU₁, fU₂, -⟩ := Def4.SatBy.meet h (c.sat h) h₁ h₂ h1 h2 hsum he hf
  have n1 : firstStep Zq ≠ firstStep Y := c.o1.fne.symm
  have n3 : firstStep Fr ≠ firstStep Y := by rw [c.fu]; exact c.o2.fne.symm
  rcases hK with hK | hK <;> rcases c.K_fs hg hK with e | e
  · exact n1 (by rw [← f₁, ← fU₁, e])
  · exact n3 (by rw [← f₂, ← fU₂, e])
  · exact n3 (by rw [← f₂, ← fU₂, e])
  · exact n1 (by rw [← f₁, ← fU₁, e])

/-- **No `{s, t}` cycle at `y`**: walks from `y = pos Y (D - 2)` along `s` and along `t` never meet with
total length at most `2D`. -/
theorem yST (h : Def4 G D) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G (pos x Y (D - 2)) L₁)
    (h₂ : W₂ ∈ nbw G (pos x Y (D - 2)) L₂) (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂) (hsum : L₁ + L₂ ≤ 2 * D)
    (he : W₁.headD (pos x Y (D - 2)) = W₂.headD (pos x Y (D - 2)))
    (f₁ : firstStep W₁ = some (Y.headD x)) (f₂ : firstStep W₂ = some (E.headD x)) : False := by
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨A1, A2, oA, fA1, fA2, eA1, eA2⟩ := odd_at_far hg c.o1
  obtain ⟨B1, B2, oB, fB1, fB2, eB1, eB2⟩ := odd_at_far hg c.o2
  rw [← c.ag] at oB eB1 eB2
  rw [← c.agree hg (show D - 3 ≤ D - 2 by omega)] at fB1
  have pZ1 : pos x Zq 1 ≠ pos x Fr 1 := by
    intro e; apply c.fqr
    rw [firstStep_pos_one c.o1.hZ (by omega), firstStep_pos_one c.o2.hZ (by omega), e]
  obtain ⟨hZ2, eZ2⟩ := prefix_mem_nbw c.o1.hZ (show 2 ≤ D - 1 by omega)
  obtain ⟨hF2, eF2⟩ := prefix_mem_nbw c.o2.hZ (show 2 ≤ D - 1 by omega)
  obtain ⟨hZ1, eZ1⟩ := prefix_mem_nbw c.o1.hZ (show 1 ≤ D - 1 by omega)
  obtain ⟨hF1, eF1⟩ := prefix_mem_nbw c.o2.hZ (show 1 ≤ D - 1 by omega)
  have d14 : pos x Zq 1 ≠ pos x Fr 2 := by
    intro e
    have := hg.unique x (mem_nbwLE (D := D - 1) hZ1 (by omega)) (mem_nbwLE (D := D - 1) hF2 (by omega))
      (by rw [eZ1, eF2, e])
    exact ne_of_length_ne hZ1 hF2 (by omega) this
  have d23 : pos x Zq 2 ≠ pos x Fr 1 := by
    intro e
    have := hg.unique x (mem_nbwLE (D := D - 1) hZ2 (by omega)) (mem_nbwLE (D := D - 1) hF1 (by omega))
      (by rw [eZ2, eF1, e])
    exact ne_of_length_ne hZ2 hF1 (by omega) this
  have d24 : pos x Zq 2 ≠ pos x Fr 2 := by
    intro e
    have := hg.unique x (mem_nbwLE (D := D - 1) hZ2 (by omega)) (mem_nbwLE (D := D - 1) hF2 (by omega))
      (by rw [eZ2, eF2, e])
    apply c.fqr
    rw [← firstStep_prefix c.o1.hZ (show 1 ≤ 2 by omega) (show 2 ≤ D - 1 by omega), this,
      firstStep_prefix c.o2.hZ (show 1 ≤ 2 by omega) (show 2 ≤ D - 1 by omega)]
  have hs := h.satBy_of_2222 (pos x Y (D - 2)) (e₁ := pos x Zq 1) (e₂ := pos x Zq 2) (e₃ := pos x Fr 1)
    (e₄ := pos x Fr 2) (by rw [← eA1, ← eA2]; exact oA.adj.ne) pZ1 d14 d23 d24
    (by rw [← eB1, ← eB2]; exact oB.adj.ne)
    (mem_nbwLE oA.hY (by omega)) (mem_nbwLE (oA.symm.long hg) le_rfl) eA1 eA1
    (ne_of_length_ne oA.hY (oA.symm.long hg) (by omega))
    (mem_nbwLE (oA.long hg) le_rfl) (mem_nbwLE oA.hZ (by omega)) eA2 eA2
    (ne_of_length_ne (oA.long hg) oA.hZ (by omega))
    (mem_nbwLE oB.hY (by omega)) (mem_nbwLE (oB.symm.long hg) le_rfl) eB1 eB1
    (ne_of_length_ne oB.hY (oB.symm.long hg) (by omega))
    (mem_nbwLE (oB.long hg) le_rfl) (mem_nbwLE oB.hZ (by omega)) eB2 eB2
    (ne_of_length_ne (oB.long hg) oB.hZ (by omega))
  have hf : firstStep W₁ ≠ firstStep W₂ := by
    rw [f₁, f₂]; intro e; exact c.ne (Option.some.inj e)
  obtain ⟨U₁, U₂, -, -, hK, fU₁, fU₂, -⟩ := Def4.SatBy.meet h hs h₁ h₂ h1 h2 hsum he hf
  have ns : some (Y.headD x) ≠ some (pos x Y (D - 3)) := by
    intro e
    have := hg.pos_inj x c.o1.hY (by omega) le_rfl (show D - 3 ≤ D - 1 by omega)
      (by rw [pos_length c.o1.hY, Option.some.inj e])
    omega
  have nt : some (E.headD x) ≠ some (pos x Y (D - 3)) := by
    rw [c.agree hg (show D - 3 ≤ D - 2 by omega)]
    intro e
    have := hg.pos_inj x c.o2.hY (by omega) le_rfl (show D - 3 ≤ D - 1 by omega)
      (by rw [pos_length c.o2.hY, Option.some.inj e])
    omega
  have first : ∀ P Q, (P, Q) ∈ [(A1, (A1.headD (pos x Y (D - 2))) :: A2),
      ((A2.headD (pos x Y (D - 2))) :: A1, A2), (B1, (B1.headD (pos x Y (D - 2))) :: B2),
      ((B2.headD (pos x Y (D - 2))) :: B1, B2)] → firstStep P = some (pos x Y (D - 3)) := by
    intro P Q hK
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
    rcases hK with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]
    · exact fA1
    · rw [oA.firstStep_long hg, fA1]
    · exact fB1
    · rw [oB.firstStep_long hg, fB1]
  rcases hK with hK | hK
  · exact ns (by rw [← f₁, ← fU₁, first _ _ hK])
  · exact nt (by rw [← f₂, ← fU₂, first _ _ hK])

/-- **Saturation at `x2 = pos Y 1`**: every pair at `x2` ends at `S`, `pos Zq (D-2)`, `T` or
`pos Fr (D-2)`. -/
theorem x2end (h : Def4 G D) {U U' : List V} (hU : U ∈ nbwLE G (pos x Y 1) D)
    (hU' : U' ∈ nbwLE G (pos x Y 1) D) (he : U.headD (pos x Y 1) = U'.headD (pos x Y 1)) (hne : U ≠ U') :
    U.headD (pos x Y 1) = Zq.headD x ∨ U.headD (pos x Y 1) = pos x Zq (D - 2) ∨
      U.headD (pos x Y 1) = Fr.headD x ∨ U.headD (pos x Y 1) = pos x Fr (D - 2) := by
  have hg := h.gir
  have hD := h.five_le
  obtain ⟨oA, eA1, eA2, -, -, -, -⟩ := c.o1.symm.shift hg
  obtain ⟨oB, eB1, eB2, -, -, -, -⟩ := c.o2.symm.shift hg
  rw [← c.agree hg (show 1 ≤ D - 2 by omega)] at oB eB1 eB2
  obtain ⟨hZ', eZ'⟩ := prefix_mem_nbw c.o1.hZ (show D - 2 ≤ D - 1 by omega)
  obtain ⟨hF', eF'⟩ := prefix_mem_nbw c.o2.hZ (show D - 2 ≤ D - 1 by omega)
  have fZ' := firstStep_prefix c.o1.hZ (show 1 ≤ D - 2 by omega) (show D - 2 ≤ D - 1 by omega)
  have fF' := firstStep_prefix c.o2.hZ (show 1 ≤ D - 2 by omega) (show D - 2 ≤ D - 1 by omega)
  have n13 : ∀ j₁ j₂ (P Q : List V), P ∈ nbw G x j₁ → Q ∈ nbw G x j₂ → 1 ≤ j₁ → 1 ≤ j₂ →
      j₁ ≤ D - 1 → j₂ ≤ D - 1 → firstStep P = firstStep Zq → firstStep Q = firstStep Fr →
      P.headD x ≠ Q.headD x :=
    fun j₁ j₂ P Q hP hQ h1 h2 l1 l2 fP fQ e => c.no13 h hP hQ h1 h2 (by omega) e fP fQ
  have d1 := n13 _ _ _ _ c.o1.hZ c.o2.hZ (by omega) (by omega) le_rfl le_rfl rfl rfl
  have d2 := n13 _ _ _ _ c.o1.hZ hF' (by omega) (by omega) le_rfl (by omega) rfl fF'
  have d3 := n13 _ _ _ _ hZ' c.o2.hZ (by omega) (by omega) (by omega) le_rfl fZ' rfl
  have d4 := n13 _ _ _ _ hZ' hF' (by omega) (by omega) (by omega) (by omega) fZ' fF'
  rw [eZ'] at d3 d4
  rw [eF'] at d2 d4
  have r := h.sat2222 (pos x Y 1) (e₁ := Zq.headD x) (e₂ := pos x Zq (D - 2)) (e₃ := Fr.headD x)
    (e₄ := pos x Fr (D - 2)) (by rw [← eA2]; exact oA.adj.ne) d1 d2 d3 d4 (by rw [← eB2]; exact oB.adj.ne)
    (mem_nbwLE oA.hY (by omega)) (mem_nbwLE (oA.symm.long hg) le_rfl) eA1 eA1
    (ne_of_length_ne oA.hY (oA.symm.long hg) (by omega))
    (mem_nbwLE (oA.long hg) le_rfl) (mem_nbwLE oA.hZ (by omega)) eA2 eA2
    (ne_of_length_ne (oA.long hg) oA.hZ (by omega))
    (mem_nbwLE oB.hY (by omega)) (mem_nbwLE (oB.symm.long hg) le_rfl) eB1 eB1
    (ne_of_length_ne oB.hY (oB.symm.long hg) (by omega))
    (mem_nbwLE (oB.long hg) le_rfl) (mem_nbwLE oB.hZ (by omega)) eB2 eB2
    (ne_of_length_ne (oB.long hg) oB.hZ (by omega)) hU hU' he hne
  rcases r with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))

theorem symm' : P31 G D x E Fr Y Zq :=
  ⟨c.o2, c.o1, c.fu.symm, c.fqr.symm, c.ag.symm, c.ne.symm⟩

/-- The ends of the known pairs at `x`. -/
theorem K_end {P Q : List V} (hK : (P, Q) ∈ K x Y Zq E Fr ∨ (Q, P) ∈ K x Y Zq E Fr) :
    Q.headD x = Y.headD x ∨ Q.headD x = Zq.headD x ∨ Q.headD x = E.headD x ∨ Q.headD x = Fr.headD x := by
  simp only [K, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hK
  rcases hK with (⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩) | (⟨b, -⟩ | ⟨b, -⟩ | ⟨b, -⟩ | ⟨b, -⟩) <;>
    rw [b] <;> simp

/-- A vertex other than the four known ends is reached from `x` by at most one walk of length `≤ D`. -/
theorem uniq (h : Def4 G D) {w : V} (hw1 : w ≠ Y.headD x) (hw2 : w ≠ Zq.headD x) (hw3 : w ≠ E.headD x)
    (hw4 : w ≠ Fr.headD x) {j₁ j₂ : ℕ} {U₁ U₂ : List V} (h₁ : U₁ ∈ nbw G x j₁) (h₂ : U₂ ∈ nbw G x j₂)
    (hj₁ : j₁ ≤ D) (hj₂ : j₂ ≤ D) (e₁ : U₁.headD x = w) (e₂ : U₂.headD x = w) : U₁ = U₂ := by
  by_contra hne
  have hK := c.sat h U₁ U₂ (mem_nbwLE h₁ hj₁) (mem_nbwLE h₂ hj₂) (by rw [e₁, e₂]) hne
  rcases c.K_end hK with e | e | e | e <;> rw [e₂] at e
  · exact hw1 e
  · exact hw2 e
  · exact hw3 e
  · exact hw4 e

/-- **Step A ([MPV] Prop 3.1).** Let `t'` be the neighbour of `t = E.headD x` off `C2`. Its other two
neighbours are reached from `x` by walks of length `D`, one along `x3 = pos Fr 1` not through
`u = pos Fr 2`, the other along `x1 = pos Zq 1` not through `v = pos Zq 2`. -/
theorem children (h : Def4 G D) {t' : V} (htt : G.Adj (E.headD x) t') (ht1 : t' ≠ pos x E (D - 2))
    (ht2 : t' ≠ Fr.headD x) :
    ∃ na nb Wa Wb, G.Adj t' na ∧ G.Adj t' nb ∧ na ≠ E.headD x ∧ nb ≠ E.headD x ∧
      Wa ∈ nbw G x D ∧ Wa.headD x = na ∧ firstStep Wa = firstStep Fr ∧ pos x Wa 2 ≠ pos x Fr 2 ∧
      Wa.tail.head? ≠ some t' ∧
      Wb ∈ nbw G x D ∧ Wb.headD x = nb ∧ firstStep Wb = firstStep Zq ∧ pos x Wb 2 ≠ pos x Zq 2 ∧
      Wb.tail.head? ≠ some t' := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have hcub := h.cubic
  set t := E.headD x with ht
  set y := pos x Y (D - 2) with hy
  have hyE : pos x E (D - 2) = y := c.ag.symm
  rw [hyE] at ht1
  have hE1 : E ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact c.o2.hY
  have ayt : G.Adj y t := by
    have := adj_pos c.o2.hY (show D - 2 < D - 1 by omega)
    rwa [show D - 2 + 1 = D - 1 by omega, pos_length c.o2.hY, hyE] at this
  have ays : G.Adj y (Y.headD x) := by
    have := adj_pos c.o1.hY (show D - 2 < D - 1 by omega)
    rwa [show D - 2 + 1 = D - 1 by omega, pos_length c.o1.hY] at this
  -- the walk `t' :: E`
  have hEt : t' :: E ∈ nbw G x D := by
    have := step_cons c.o2.hY htt (by rw [pred_end hE1, hyE]; simpa using ht1)
    rwa [show D - 1 + 1 = D by omega] at this
  -- `t'` is not a known end
  have nS : t' ≠ Y.headD x := by
    intro e; exact hg.no_tri ays (show G.Adj (Y.headD x) t by rw [← e]; exact htt.symm) ayt.symm
  have dSy : Zq.headD x ≠ y := by
    intro e
    have := hg.dist_pos x c.o1.hZ le_rfl (by omega)
    rw [pos_length c.o1.hZ, e, hy, hg.dist_pos x c.o1.hY (show D - 2 ≤ D - 1 by omega) (by omega)] at this
    omega
  have nZ : t' ≠ Zq.headD x := by
    intro e
    exact hg.no_quad c.o1.adj.symm ays.symm ayt (show G.Adj t (Zq.headD x) by rw [← e]; exact htt)
      dSy c.ne
  have nt : t' ≠ t := htt.ne.symm
  have uq : ∀ j U, U ∈ nbw G x j → j ≤ D → U.headD x = t' → U = t' :: E :=
    fun j U hU hj eU => c.uniq h nS nZ nt ht2 hU hEt hj le_rfl eU rfl
  -- neighbours of `t'` other than `t`, reached in exactly `D` steps
  have reach : ∀ n, G.Adj t' n → n ≠ t → ∃ W, W ∈ nbw G x D ∧ W.headD x = n ∧ W.tail.head? ≠ some t' := by
    intro n hn hnt
    obtain ⟨W, hW, eW, -⟩ := exists_nbw_of_dist h.conn x (G.dist x n) n rfl
    have hdn : G.dist x n ≤ D := h.diam x n
    have npred : W.tail.head? ≠ some t' := by
      intro e
      rcases hd : G.dist x n with _ | d
      · rw [hd, mem_nbw_zero] at hW; rw [hW] at e; simp at e
      · rw [hd] at hW
        have hW1 := drop_mem_nbw hW (show 1 ≤ d + 1 by omega)
        have e1 : (W.drop 1).headD x = t' := by rw [List.drop_one, List.headD_eq_head?_getD, e]; rfl
        have := uq _ _ hW1 (by omega) e1
        exact ne_of_length_ne hW1 hEt (by omega) this
    refine ⟨W, ?_, eW, npred⟩
    have hd : G.dist x n = D := by
      by_contra hlt
      have hext := step_cons hW (by rw [eW]; exact hn.symm)
        (by intro v hv e; rw [Option.mem_def] at hv; exact npred (by rw [hv, e]))
      have := (List.cons.inj (uq _ _ hext (by omega) rfl)).2
      apply hnt; rw [← eW, this]
    rwa [hd] at hW
  -- the three directions at `x`
  have hY1 : Y ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact c.o1.hY
  have hZ1 : Zq ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact c.o1.hZ
  have hF1 : Fr ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact c.o2.hZ
  obtain ⟨x2, f2, a2⟩ := firstStep_adj hY1
  obtain ⟨x1, f1, a1⟩ := firstStep_adj hZ1
  obtain ⟨x3, f3, a3⟩ := firstStep_adj hF1
  have d21 : x2 ≠ x1 := fun e => c.o1.fne (by rw [f2, f1, e])
  have d23 : x2 ≠ x3 := fun e => c.o2.fne (by rw [← c.fu, f2, f3, e])
  have d13 : x1 ≠ x3 := fun e => c.fqr (by rw [f1, f3, e])
  -- not along `x2`
  have noX2 : ∀ n W, G.Adj t' n → W ∈ nbw G x D → W.headD x = n → W.tail.head? ≠ some t' →
      firstStep W ≠ some x2 := by
    intro n W hn hW eW np fW
    have hW1 : W ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    obtain ⟨hWd, eWd⟩ := dropLast_mem_nbw' hW1
    have p1 : pos x W 1 = pos x Y 1 := by
      rw [← Option.some.injEq, ← firstStep_pos_one hW (by omega), ← firstStep_pos_one c.o1.hY (by omega),
        fW, f2]
    rw [p1, eW] at eWd; rw [p1] at hWd
    have hV : t' :: W.dropLast ∈ nbw G (pos x Y 1) (D - 1 + 1) :=
      step_cons hWd (by rw [eWd]; exact hn.symm) (by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw hW]; omega)]
        intro v hv e; rw [Option.mem_def] at hv; exact np (by rw [hv, e]))
    obtain ⟨hEd, eEd⟩ := dropLast_mem_nbw' hE1
    rw [← c.agree hg (show 1 ≤ D - 2 by omega)] at hEd eEd
    have hV' : t' :: E.dropLast ∈ nbw G (pos x Y 1) (D - 2 + 1) :=
      step_cons hEd (by rw [eEd]; exact htt) (by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw c.o2.hY]; omega), pred_end hE1, hyE]
        simpa using ht1)
    rcases c.x2end h (mem_nbwLE hV (by omega)) (mem_nbwLE hV' (by omega)) rfl
      (ne_of_length_ne hV hV' (by omega)) with e | e | e | e <;> simp only [List.headD_cons] at e
    · exact nZ e
    · obtain ⟨hZ', eZ'⟩ := prefix_mem_nbw c.o1.hZ (show D - 2 ≤ D - 1 by omega)
      exact ne_of_length_ne hZ' hEt (by omega) (uq _ _ hZ' (by omega) (by rw [eZ', e]))
    · exact ht2 e
    · obtain ⟨hF', eF'⟩ := prefix_mem_nbw c.o2.hZ (show D - 2 ≤ D - 1 by omega)
      exact ne_of_length_ne hF' hEt (by omega) (uq _ _ hF' (by omega) (by rw [eF', e]))
  -- along `x3`, not through `u`
  have noU : ∀ n W, G.Adj t' n → n ≠ t → W ∈ nbw G x D → W.headD x = n → W.tail.head? ≠ some t' →
      firstStep W = some x3 → pos x W 2 ≠ pos x Fr 2 := by
    intro n W hn hnt hW eW np fW hu
    have hW2 : W ∈ nbw G x (D - 2 + 2) := by rwa [show D - 2 + 2 = D by omega]
    have hW1 : W ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    obtain ⟨hWd, eWd⟩ := dropLast_mem_nbw' hW1
    have hWd1 : W.dropLast ∈ nbw G (pos x W 1) (D - 2 + 1) := by rwa [show D - 2 + 1 = D - 1 by omega]
    obtain ⟨hWdd, eWdd⟩ := dropLast_mem_nbw' hWd1
    rw [pos_dropLast hW1 (show 1 ≤ D - 1 by omega), hu, eWd, eW] at eWdd
    rw [pos_dropLast hW1 (show 1 ≤ D - 1 by omega), hu] at hWdd
    have tW : W.dropLast.dropLast.tail.head? = W.tail.head? := by
      rw [tail_head?_dropLast (by rw [List.length_dropLast, length_of_mem_nbw hW]; omega),
        tail_head?_dropLast (by rw [length_of_mem_nbw hW]; omega)]
    have hA1 : t' :: W.dropLast.dropLast ∈ nbw G (pos x Fr 2) (D - 2 + 1) :=
      step_cons hWdd (by rw [eWdd]; exact hn.symm) (by
        rw [tW]; intro v hv e; rw [Option.mem_def] at hv; exact np (by rw [hv, e]))
    have hA : t :: t' :: W.dropLast.dropLast ∈ nbw G (pos x Fr 2) (D - 2 + 1 + 1) :=
      step_cons hA1 htt.symm (by
        simp only [List.tail_cons]; rw [head?_of_mem_nbw hWdd, eWdd]; simpa using hnt.symm)
    obtain ⟨hFd, eFd⟩ := dropLast_mem_nbw' hF1
    have hFd1 : Fr.dropLast ∈ nbw G (pos x Fr 1) (D - 3 + 1) := by rwa [show D - 3 + 1 = D - 2 by omega]
    obtain ⟨hFdd, eFdd⟩ := dropLast_mem_nbw' hFd1
    rw [pos_dropLast hF1 (show 1 ≤ D - 2 by omega), eFd] at eFdd
    rw [pos_dropLast hF1 (show 1 ≤ D - 2 by omega)] at hFdd
    have tF : Fr.dropLast.dropLast.tail.head? = some (pos x Fr (D - 2)) := by
      rw [tail_head?_dropLast (by rw [List.length_dropLast, length_of_mem_nbw c.o2.hZ]; omega),
        tail_head?_dropLast (by rw [length_of_mem_nbw c.o2.hZ]; omega), pred_end hF1]
    have tnF : t ≠ pos x Fr (D - 2) := by
      intro e
      obtain ⟨hF', eF'⟩ := prefix_mem_nbw c.o2.hZ (show D - 2 ≤ D - 1 by omega)
      have := hg.unique x (mem_nbwLE c.o2.hY le_rfl) (mem_nbwLE (D := D - 1) hF' (by omega))
        (by rw [eF', ← e])
      exact ne_of_length_ne c.o2.hY hF' (by omega) this
    have hB : t :: Fr.dropLast.dropLast ∈ nbw G (pos x Fr 2) (D - 3 + 1) :=
      step_cons hFdd (by rw [eFdd]; exact c.o2.adj.symm) (by rw [tF]; simpa using tnF)
    have := hg.meet_lengths (pos x Fr 2) hA hB rfl (by
      simp only [List.tail_cons]; rw [head?_of_mem_nbw hFdd, eFdd]
      intro e; exact ht2 (Option.some.inj e)) (by omega)
    omega
  -- along `x1`, not through `v`
  have noV : ∀ n W, G.Adj t' n → n ≠ t → W ∈ nbw G x D → W.headD x = n → W.tail.head? ≠ some t' →
      firstStep W = some x1 → pos x W 2 ≠ pos x Zq 2 := by
    intro n W hn hnt hW eW np fW hv
    obtain ⟨hr, er⟩ := reverse_mem_nbw hW
    rw [eW] at hr er
    obtain ⟨hp, ep⟩ := prefix_mem_nbw hr (show D - 2 ≤ D by omega)
    have ep' : (W.reverse.drop (D - (D - 2))).headD n = pos x Zq 2 := by
      rw [ep]
      have := pos_reverse hW (show D - 2 ≤ D by omega)
      rw [eW, show D - (D - 2) = 2 by omega] at this
      rw [this, hv]
    have fp : firstStep (W.reverse.drop (D - (D - 2))) = W.tail.head? := by
      rw [firstStep_prefix hr (by omega) (by omega), firstStep_reverse (by rw [length_of_mem_nbw hW]; omega)]
    obtain ⟨h1, e1, f1', -⟩ := prepend_step hn hp (fun _ => by rw [fp]; exact np)
    obtain ⟨h2, e2, f2', -⟩ := prepend_step htt h1 (fun _ => by rw [f1']; simpa using hnt)
    obtain ⟨h3, e3, f3', -⟩ := prepend_step ayt h2 (fun _ => by rw [f2']; simpa using ht1)
    obtain ⟨A1, A2, oA, -, fA2, -, eA2⟩ := odd_at_far hg c.o1
    exact c.yST h oA.hZ h3 (by omega) (by omega) (by omega) (by rw [e3, e2, e1, ep', eA2]) fA2 f3'
  -- the two other neighbours of `t'`
  have hcard : #((G.neighborFinset t').erase t) = 2 := by
    rw [card_erase_of_mem (by simpa using htt.symm), card_neighborFinset_eq_degree, hcub t']
  obtain ⟨n₁, n₂, h12, hnn⟩ := card_eq_two.mp hcard
  have m1 : n₁ ∈ (G.neighborFinset t').erase t := by rw [hnn]; simp
  have m2 : n₂ ∈ (G.neighborFinset t').erase t := by rw [hnn]; simp
  rw [mem_erase, mem_neighborFinset] at m1 m2
  obtain ⟨W₁, hW₁, eW₁, np₁⟩ := reach n₁ m1.2 m1.1
  obtain ⟨W₂, hW₂, eW₂, np₂⟩ := reach n₂ m2.2 m2.1
  have dirOf : ∀ n W, G.Adj t' n → W ∈ nbw G x D → W.headD x = n → W.tail.head? ≠ some t' →
      firstStep W = some x1 ∨ firstStep W = some x3 := by
    intro n W hn hW eW np
    obtain ⟨c', fc', ac'⟩ := firstStep_adj (show W ∈ nbw G x (D - 1 + 1) by
      rwa [show D - 1 + 1 = D by omega])
    rcases hg.eq_of_adj_of_three a2 a1 a3 d21 d23 d13 ac' with e | e | e
    · exact absurd (by rw [fc', e]) (noX2 n W hn hW eW np)
    · exact Or.inl (by rw [fc', e])
    · exact Or.inr (by rw [fc', e])
  -- the same side twice is impossible
  have twice : ∀ (a b : V) (W W' : List V), G.Adj x a → G.Adj a b → x ≠ b →
      W ∈ nbw G x D → W' ∈ nbw G x D → W.headD x = n₁ → W'.headD x = n₂ →
      W.tail.head? ≠ some t' → W'.tail.head? ≠ some t' →
      firstStep W = some a → firstStep W' = some a → pos x W 2 ≠ b → pos x W' 2 ≠ b → False := by
    intro a b W W' hxa hab hxb hW hW' eW eW' np np' fW fW' nb nb'
    obtain ⟨z3, az3, dz3x, dz3b⟩ := third_nb hcub hxa.symm hab hxb
    have hW2 : W ∈ nbw G x (D - 2 + 2) := by rwa [show D - 2 + 2 = D by omega]
    have hW2' : W' ∈ nbw G x (D - 2 + 2) := by rwa [show D - 2 + 2 = D by omega]
    have p1 : pos x W 1 = a := by
      have := firstStep_pos_one hW (by omega); rw [fW] at this; exact (Option.some.inj this).symm
    have p1' : pos x W' 1 = a := by
      have := firstStep_pos_one hW' (by omega); rw [fW'] at this; exact (Option.some.inj this).symm
    have third : ∀ (U : List V), U ∈ nbw G x D → pos x U 1 = a → pos x U 2 ≠ b → pos x U 2 = z3 := by
      intro U hU pU nU
      have hadj := adj_pos hU (show 1 < D by omega)
      rw [pU] at hadj
      rcases hg.eq_of_adj_of_three hxa.symm hab az3 hxb (Ne.symm dz3x) (Ne.symm dz3b) hadj with
        e | e | e
      · exfalso
        exact Gir.pos_pred_ne_succ hU (show 1 ≤ 1 by omega) (by omega) (by rw [pos_zero hU, e])
      · exact absurd e nU
      · exact e
    have hWd := (dropLast_mem_nbw' (show W ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega]))
    have hWd' := (dropLast_mem_nbw' (show W' ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega]))
    rw [p1, eW] at hWd; rw [p1', eW'] at hWd'
    have hV : t' :: W.dropLast ∈ nbw G a (D - 1 + 1) :=
      step_cons hWd.1 (by rw [hWd.2]; exact m1.2.symm) (by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw hW]; omega)]
        intro v hv e; rw [Option.mem_def] at hv; exact np (by rw [hv, e]))
    have hV' : t' :: W'.dropLast ∈ nbw G a (D - 1 + 1) :=
      step_cons hWd'.1 (by rw [hWd'.2]; exact m2.2.symm) (by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw hW']; omega)]
        intro v hv e; rw [Option.mem_def] at hv; exact np' (by rw [hv, e]))
    have := hg.eq_of_firstStep_eq a hV hV' (by omega) (by omega) rfl (by
      rw [firstStep_cons hWd.1 (by omega), firstStep_cons hWd'.1 (by omega),
        firstStep_dropLast_eq hW2, firstStep_dropLast_eq hW2', third W hW p1 nb, third W' hW' p1' nb'])
    have := congrArg (fun l => List.headD l a) (List.cons.inj this).2
    rw [hWd.2, hWd'.2] at this
    exact h12 this
  have p3 : pos x Fr 1 = x3 := Option.some.inj (by rw [← firstStep_pos_one c.o2.hZ (by omega), f3])
  have p1 : pos x Zq 1 = x1 := Option.some.inj (by rw [← firstStep_pos_one c.o1.hZ (by omega), f1])
  have u3 : G.Adj x3 (pos x Fr 2) := by
    have := adj_pos c.o2.hZ (show 1 < D - 1 by omega); rwa [p3] at this
  have v1 : G.Adj x1 (pos x Zq 2) := by
    have := adj_pos c.o1.hZ (show 1 < D - 1 by omega); rwa [p1] at this
  have xu : x ≠ pos x Fr 2 := fun e => Gir.pos_pred_ne_succ c.o2.hZ (show 1 ≤ 1 by omega) (by omega)
    (by rw [pos_zero c.o2.hZ]; exact e)
  have xv : x ≠ pos x Zq 2 := fun e => Gir.pos_pred_ne_succ c.o1.hZ (show 1 ≤ 1 by omega) (by omega)
    (by rw [pos_zero c.o1.hZ]; exact e)
  rcases dirOf n₁ W₁ m1.2 hW₁ eW₁ np₁ with g1 | g1 <;> rcases dirOf n₂ W₂ m2.2 hW₂ eW₂ np₂ with g2 | g2
  · exact (twice x1 _ W₁ W₂ a1 v1 xv hW₁ hW₂ eW₁ eW₂ np₁ np₂ g1 g2
      (noV n₁ W₁ m1.2 m1.1 hW₁ eW₁ np₁ g1) (noV n₂ W₂ m2.2 m2.1 hW₂ eW₂ np₂ g2)).elim
  · exact ⟨n₂, n₁, W₂, W₁, m2.2, m1.2, m2.1, m1.1, hW₂, eW₂, by rw [g2, f3], noU n₂ W₂ m2.2 m2.1 hW₂ eW₂ np₂ g2,
      np₂, hW₁, eW₁, by rw [g1, f1], noV n₁ W₁ m1.2 m1.1 hW₁ eW₁ np₁ g1, np₁⟩
  · exact ⟨n₁, n₂, W₁, W₂, m1.2, m2.2, m1.1, m2.1, hW₁, eW₁, by rw [g1, f3], noU n₁ W₁ m1.2 m1.1 hW₁ eW₁ np₁ g1,
      np₁, hW₂, eW₂, by rw [g2, f1], noV n₂ W₂ m2.2 m2.1 hW₂ eW₂ np₂ g2, np₂⟩
  · exact (twice x3 _ W₁ W₂ a3 u3 xu hW₁ hW₂ eW₁ eW₂ np₁ np₂ g1 g2
      (noU n₁ W₁ m1.2 m1.1 hW₁ eW₁ np₁ g1) (noU n₂ W₂ m2.2 m2.1 hW₂ eW₂ np₂ g2)).elim

/-- **[MPV] Prop 3.1.** The configuration `P31` is impossible. -/
theorem false_ (h : Def4 G D) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have hcub := h.cubic
  set y := pos x Y (D - 2) with hy
  set s := Y.headD x with hs
  set t := E.headD x with ht
  set S := Zq.headD x with hS
  set T := Fr.headD x with hT
  have hyE : pos x E (D - 2) = y := c.ag.symm
  have ays : G.Adj y s := by
    have := adj_pos c.o1.hY (show D - 2 < D - 1 by omega)
    rwa [show D - 2 + 1 = D - 1 by omega, pos_length c.o1.hY] at this
  have ayt : G.Adj y t := by
    have := adj_pos c.o2.hY (show D - 2 < D - 1 by omega)
    rwa [show D - 2 + 1 = D - 1 by omega, pos_length c.o2.hY, hyE] at this
  have dy1 : G.dist x y = D - 2 := hg.dist_pos x c.o1.hY (show D - 2 ≤ D - 1 by omega) (by omega)
  have dS1 : G.dist x S = D - 1 := by
    have := hg.dist_pos x c.o1.hZ le_rfl (by omega); rwa [pos_length c.o1.hZ] at this
  have dT1 : G.dist x T = D - 1 := by
    have := hg.dist_pos x c.o2.hZ le_rfl (by omega); rwa [pos_length c.o2.hZ] at this
  have dyS : y ≠ S := by intro e; rw [e, dS1] at dy1; omega
  have dyT : y ≠ T := by intro e; rw [e, dT1] at dy1; omega
  -- the children of `t` and `s`
  obtain ⟨t', htt, ht'y, ht'T⟩ := third_nb hcub ayt.symm c.o2.adj dyT
  obtain ⟨s', hss, hs'y, hs'S⟩ := third_nb hcub ays.symm c.o1.adj dyS
  obtain ⟨t1, t2, Wt1, Wt2, at1, at2, nt1, nt2, hWt1, eWt1, fWt1, pWt1, npt1,
    hWt2, eWt2, fWt2, pWt2, npt2⟩ := c.children h htt (by rw [hyE]; exact ht'y) ht'T
  obtain ⟨s1, s2, Ws1, Ws2, as1, as2, ns1, ns2, hWs1, eWs1, fWs1, pWs1, nps1,
    hWs2, eWs2, fWs2, pWs2, nps2⟩ := c.symm'.children h hss hs'y hs'S
  -- the directions at `x`
  set x1 := pos x Zq 1 with hx1
  set x3 := pos x Fr 1 with hx3
  have f1 : firstStep Zq = some x1 := firstStep_pos_one c.o1.hZ (by omega)
  have f3 : firstStep Fr = some x3 := firstStep_pos_one c.o2.hZ (by omega)
  have ax1 : G.Adj x x1 := by have := adj_pos c.o1.hZ (show 0 < D - 1 by omega); rwa [pos_zero c.o1.hZ] at this
  have ax3 : G.Adj x x3 := by have := adj_pos c.o2.hZ (show 0 < D - 1 by omega); rwa [pos_zero c.o2.hZ] at this
  -- a walk `y → a → b → n → (back along W to position k)`
  have fromY : ∀ (a b n : V) (W : List V) (k : ℕ), G.Adj y a → G.Adj a b → G.Adj b n → b ≠ y →
      n ≠ a → W ∈ nbw G x D → W.headD x = n → W.tail.head? ≠ some b → k < D →
      ∃ U, U ∈ nbw G y (D - k + 3) ∧ U.headD y = pos x W k ∧ firstStep U = some a := by
    intro a b n W k hya hab hbn hby hna hW eW np hk
    obtain ⟨hp, ep, fp⟩ := back hW hk.le
    rw [eW] at hp ep
    obtain ⟨l1, h1, e1, f1', -⟩ := pre hbn hp (fun _ => by rw [fp hk]; exact np)
    obtain ⟨l2, h2, e2, f2', -⟩ := pre hab h1 (fun _ => by rw [f1']; simpa using hna)
    obtain ⟨l3, h3, e3, f3', -⟩ := pre hya h2 (fun _ => by rw [f2']; simpa using hby)
    exact ⟨l3, by rwa [show D - k + 1 + 1 + 1 = D - k + 3 by omega] at h3, by rw [e3, e2, e1, ep], f3'⟩
  -- `x6 ≠ x7`: `Ws1` and `Wt2` part at position 3
  have d67 : pos x Ws1 3 ≠ pos x Wt2 3 := by
    intro e
    obtain ⟨U₁, hU₁, eU₁, fU₁⟩ := fromY s s' s1 Ws1 3 ays hss as1 hs'y ns1 hWs1 eWs1 nps1 (by omega)
    obtain ⟨U₂, hU₂, eU₂, fU₂⟩ := fromY t t' t2 Wt2 3 ayt htt at2 ht'y nt2 hWt2 eWt2 npt2 (by omega)
    exact c.yST h hU₁ hU₂ (by omega) (by omega) (by omega) (by rw [eU₁, eU₂, e]) fU₁ fU₂
  -- `D2`: an even cycle at `x1` through `s'`; `D1`: an even cycle at `x3` through `t'`
  have evenAt : ∀ (a e e' n : V) (W L : List V), G.Adj x a → W ∈ nbw G x D → W.headD x = n →
      G.Adj e' n → W.tail.head? ≠ some e' → firstStep W = some a →
      L ∈ nbw G x D → L.headD x = e → G.Adj e e' → L.tail.head? ≠ some e' → firstStep L = some a →
      pos x W 2 ≠ pos x L 2 →
      EvenAt G D a (e' :: W.dropLast) (e' :: L.dropLast) ∧
        (∀ i, i ≤ D - 1 → pos a (e' :: W.dropLast) i = pos x W (i + 1)) ∧
        (∀ i, i ≤ D - 1 → pos a (e' :: L.dropLast) i = pos x L (i + 1)) := by
    intro a e e' n W L hxa hW eW hn npW fW hL eL hee npL fL p2
    have hW1 : W ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    have hL1 : L ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    obtain ⟨hWd, eWd⟩ := dropLast_mem_nbw' hW1
    obtain ⟨hLd, eLd⟩ := dropLast_mem_nbw' hL1
    have pW1 : pos x W 1 = a := Option.some.inj (by rw [← firstStep_pos_one hW (by omega), fW])
    have pL1 : pos x L 1 = a := Option.some.inj (by rw [← firstStep_pos_one hL (by omega), fL])
    have pWd := fun i (hi : i ≤ D - 1) => pos_dropLast hW1 hi
    have pLd := fun i (hi : i ≤ D - 1) => pos_dropLast hL1 hi
    rw [pW1] at hWd eWd pWd; rw [pL1] at hLd eLd pLd
    have hA : e' :: W.dropLast ∈ nbw G a (D - 1 + 1) :=
      step_cons hWd (by rw [eWd, eW]; exact hn.symm) (by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw hW]; omega)]
        intro v hv e; rw [Option.mem_def] at hv; exact npW (by rw [hv, e]))
    have hB : e' :: L.dropLast ∈ nbw G a (D - 1 + 1) :=
      step_cons hLd (by rw [eLd, eL]; exact hee) (by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw hL]; omega)]
        intro v hv e; rw [Option.mem_def] at hv; exact npL (by rw [hv, e]))
    rw [show D - 1 + 1 = D by omega] at hA hB
    refine ⟨⟨hA, hB, rfl, ?_⟩, fun i hi => by rw [pos_cons hWd hi, pWd i hi],
      fun i hi => by rw [pos_cons hLd hi, pLd i hi]⟩
    rw [firstStep_cons hWd (by omega), firstStep_cons hLd (by omega),
      firstStep_dropLast_eq (show W ∈ nbw G x (D - 2 + 2) by rwa [show D - 2 + 2 = D by omega]),
      firstStep_dropLast_eq (show L ∈ nbw G x (D - 2 + 2) by rwa [show D - 2 + 2 = D by omega])]
    simpa using p2
  have lsZ := c.o1.symm.long hg
  have ltF := c.o2.symm.long hg
  have p2sZ : pos x (s :: Zq) 2 = pos x Zq 2 := pos_cons c.o1.hZ (by omega)
  have p2tF : pos x (t :: Fr) 2 = pos x Fr 2 := pos_cons c.o2.hZ (by omega)
  obtain ⟨eD2, pA2, pB2⟩ := evenAt x1 s s' s1 Ws1 (s :: Zq) ax1 hWs1 eWs1 as1 nps1 (by rw [fWs1, f1]) lsZ rfl hss
    (by simp only [List.tail_cons]; rw [head?_of_mem_nbw c.o1.hZ]; simpa using hs'S.symm)
    (by rw [c.o1.symm.firstStep_long hg, f1]) (by rw [p2sZ]; exact pWs1)
  obtain ⟨eD1, pA1, pB1⟩ := evenAt x3 t t' t1 Wt1 (t :: Fr) ax3 hWt1 eWt1 at1 npt1 (by rw [fWt1, f3]) ltF rfl htt
    (by simp only [List.tail_cons]; rw [head?_of_mem_nbw c.o2.hZ]; simpa using ht'T.symm)
    (by rw [c.o2.symm.firstStep_long hg, f3]) (by rw [p2tF]; exact pWt1)
  -- `w`, the neighbour of `T` off `C2`
  set Tm := pos x Fr (D - 2) with hTm
  have hF1 : Fr ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact c.o2.hZ
  have aTTm : G.Adj T Tm := by
    have := adj_pos c.o2.hZ (show D - 2 < D - 1 by omega)
    rw [show D - 2 + 1 = D - 1 by omega, pos_length c.o2.hZ] at this; exact this.symm
  have dtTm : t ≠ Tm := by
    intro e
    obtain ⟨hF', eF'⟩ := prefix_mem_nbw c.o2.hZ (show D - 2 ≤ D - 1 by omega)
    exact ne_of_length_ne c.o2.hY hF' (by omega)
      (hg.unique x (mem_nbwLE c.o2.hY le_rfl) (mem_nbwLE (D := D - 1) hF' (by omega)) (by rw [eF']; exact e))
  obtain ⟨w, aTw, dwt, dwTm⟩ := third_nb hcub c.o2.adj.symm aTTm dtTm
  have hFw : w :: Fr ∈ nbw G x D := by
    have := step_cons c.o2.hZ aTw (by rw [pred_end hF1]; simpa using dwTm)
    rwa [show D - 1 + 1 = D by omega] at this
  have fFw : firstStep (w :: Fr) = some x3 := by rw [firstStep_cons c.o2.hZ (by omega), f3]
  have n13 : ∀ j₁ j₂ (P Q : List V), P ∈ nbw G x j₁ → Q ∈ nbw G x j₂ → 1 ≤ j₁ → 1 ≤ j₂ →
      j₁ + j₂ ≤ 2 * D → firstStep P = some x1 → firstStep Q = some x3 → P.headD x ≠ Q.headD x :=
    fun j₁ j₂ P Q hP hQ h1 h2 hs fP fQ e => c.no13 h hP hQ h1 h2 hs e (by rw [fP, f1]) (by rw [fQ, f3])
  obtain ⟨hZ', eZ'⟩ := prefix_mem_nbw c.o1.hZ (show D - 2 ≤ D - 1 by omega)
  have fZ' : firstStep (Zq.drop (D - 1 - (D - 2))) = some x1 := by
    rw [firstStep_prefix c.o1.hZ (by omega) (by omega), f1]
  have dwS : w ≠ S := fun e => n13 _ _ _ _ c.o1.hZ hFw (by omega) (by omega) (by omega) f1 fFw (by rw [e]; rfl)
  have dws : w ≠ s := fun e => n13 _ _ _ _ lsZ hFw (by omega) (by omega) (by omega)
    (by rw [c.o1.symm.firstStep_long hg, f1]) fFw (by rw [e]; rfl)
  have dwSm : w ≠ pos x Zq (D - 2) := fun e => n13 _ _ _ _ hZ' hFw (by omega) (by omega) (by omega) fZ' fFw
    (by rw [eZ', e]; rfl)
  have uqw : ∀ j U, U ∈ nbw G x j → j ≤ D → U.headD x = w → U = w :: Fr :=
    fun j U hU hj eU => c.uniq h dws dwS dwt aTw.ne.symm hU hFw hj le_rfl eU rfl
  -- the other neighbours of `w` are reached in exactly `D` steps, not through `w`
  have reachW : ∀ n, G.Adj w n → n ≠ T → ∃ W, W ∈ nbw G x D ∧ W.headD x = n ∧ W.tail.head? ≠ some w := by
    intro n hn hnT
    obtain ⟨W, hW, eW, -⟩ := exists_nbw_of_dist h.conn x (G.dist x n) n rfl
    have npred : W.tail.head? ≠ some w := by
      intro e
      rcases hd : G.dist x n with _ | d
      · rw [hd, mem_nbw_zero] at hW; rw [hW] at e; simp at e
      · rw [hd] at hW
        have hW1 := drop_mem_nbw hW (show 1 ≤ d + 1 by omega)
        have e1 : (W.drop 1).headD x = w := by rw [List.drop_one, List.headD_eq_head?_getD, e]; rfl
        have hdn := h.diam x n
        exact ne_of_length_ne hW1 hFw (by omega) (uqw _ _ hW1 (by omega) e1)
    refine ⟨W, ?_, eW, npred⟩
    have hd : G.dist x n = D := by
      by_contra hlt
      have hdn := h.diam x n
      have hext := step_cons hW (by rw [eW]; exact hn.symm)
        (by intro v hv e; rw [Option.mem_def] at hv; exact npred (by rw [hv, e]))
      have := (List.cons.inj (uqw _ _ hext (by omega) rfl)).2
      apply hnT; rw [← eW, this]
    rwa [hd] at hW
  -- the neighbourhoods of `x1`, `y1`, `x6`, `v`
  set x2 := pos x Y 1 with hx2
  set v := pos x Zq 2 with hv
  set u := pos x Fr 2 with hu
  set r := pos x Zq 3 with hr
  have f2 : firstStep Y = some x2 := firstStep_pos_one c.o1.hY (by omega)
  have ax2 : G.Adj x x2 := by have := adj_pos c.o1.hY (show 0 < D - 1 by omega); rwa [pos_zero c.o1.hY] at this
  have d21 : x2 ≠ x1 := fun e => c.o1.fne (by rw [f2, f1, e])
  have d23 : x2 ≠ x3 := fun e => c.o2.fne (by rw [← c.fu, f2, f3, e])
  have d13 : x1 ≠ x3 := fun e => c.fqr (by rw [f1, f3, e])
  have ax1v : G.Adj x1 v := adj_pos c.o1.hZ (show 1 < D - 1 by omega)
  have avr : G.Adj v r := adj_pos c.o1.hZ (show 2 < D - 1 by omega)
  have ax3u : G.Adj x3 u := adj_pos c.o2.hZ (show 1 < D - 1 by omega)
  have dxv : x ≠ v := fun e => Gir.pos_pred_ne_succ c.o1.hZ (show 1 ≤ 1 by omega) (by omega)
    (by rw [pos_zero c.o1.hZ]; exact e)
  have dxu : x ≠ u := fun e => Gir.pos_pred_ne_succ c.o2.hZ (show 1 ≤ 1 by omega) (by omega)
    (by rw [pos_zero c.o2.hZ]; exact e)
  have d1r : x1 ≠ r := Gir.pos_pred_ne_succ c.o1.hZ (show 1 ≤ 2 by omega) (by omega)
  obtain ⟨y1, ax1y1, dy1x, dy1v⟩ := third_nb hcub ax1.symm ax1v dxv
  obtain ⟨vo, avvo, dvox1, dvor⟩ := third_nb hcub ax1v.symm avr d1r
  -- a walk from `x` along `x1` has position `2` in `{v, y1}`
  have pos2 : ∀ (W : List V) (L : ℕ), W ∈ nbw G x L → 2 ≤ L → firstStep W = some x1 →
      pos x W 2 = v ∨ pos x W 2 = y1 := by
    intro W L hW hL fW
    have p1 : pos x W 1 = x1 := Option.some.inj (by rw [← firstStep_pos_one hW (by omega), fW])
    have hadj := adj_pos hW (show 1 < L by omega); rw [p1] at hadj
    rcases hg.eq_of_adj_of_three ax1.symm ax1v ax1y1 dxv (Ne.symm dy1x) (Ne.symm dy1v) hadj with
      e | e | e
    · exfalso
      apply Gir.pos_pred_ne_succ hW (show 1 ≤ 1 by omega) (show 1 + 1 ≤ L by omega)
      rw [show 1 - 1 = 0 from rfl, pos_zero hW, e]
    · exact Or.inl e
    · exact Or.inr e
  have fs1 : firstStep Ws1 = some x1 := by rw [fWs1, f1]
  have ft2 : firstStep Wt2 = some x1 := by rw [fWt2, f1]
  have ps1 : pos x Ws1 2 = y1 := (pos2 Ws1 D hWs1 (by omega) fs1).resolve_left pWs1
  have pt2 : pos x Wt2 2 = y1 := (pos2 Wt2 D hWt2 (by omega) ft2).resolve_left pWt2
  set x6 := pos x Ws1 3 with hx6
  set x7 := pos x Wt2 3 with hx7
  set x8 := pos x Ws1 4 with hx8
  have ay16 : G.Adj y1 x6 := by have := adj_pos hWs1 (show 2 < D by omega); rwa [ps1] at this
  have ay17 : G.Adj y1 x7 := by have := adj_pos hWt2 (show 2 < D by omega); rwa [pt2] at this
  have a68 : G.Adj x6 x8 := adj_pos hWs1 (show 3 < D by omega)
  have p1s1 : pos x Ws1 1 = x1 := Option.some.inj (by rw [← firstStep_pos_one hWs1 (by omega), fs1])
  have p1t2 : pos x Wt2 1 = x1 := Option.some.inj (by rw [← firstStep_pos_one hWt2 (by omega), ft2])
  have d16 : x1 ≠ x6 := by rw [← p1s1]; exact Gir.pos_pred_ne_succ hWs1 (show 1 ≤ 2 by omega) (by omega)
  have d17 : x1 ≠ x7 := by rw [← p1t2]; exact Gir.pos_pred_ne_succ hWt2 (show 1 ≤ 2 by omega) (by omega)
  have d18 : y1 ≠ x8 := by rw [← ps1]; exact Gir.pos_pred_ne_succ hWs1 (show 1 ≤ 3 by omega) (by omega)
  obtain ⟨x9, a69, d9y1, d98⟩ := third_nb hcub ay16.symm a68 d18
  -- walks from `y` along `t`, `T`, `w`
  have fromY4 : ∀ n W k, G.Adj w n → n ≠ T → W ∈ nbw G x D → W.headD x = n → W.tail.head? ≠ some w →
      k < D → ∃ U, U ∈ nbw G y (D - k + 4) ∧ U.headD y = pos x W k ∧ firstStep U = some t := by
    intro n W k hn hnT hW eW np hk
    obtain ⟨hp, ep, fp⟩ := back hW hk.le
    rw [eW] at hp ep
    obtain ⟨l1, h1, e1, f1', -⟩ := pre hn hp (fun _ => by rw [fp hk]; exact np)
    obtain ⟨l2, h2, e2, f2', -⟩ := pre aTw h1 (fun _ => by rw [f1']; exact fun e => hnT (Option.some.inj e))
    obtain ⟨l3, h3, e3, f3', -⟩ := pre c.o2.adj h2 (fun _ => by rw [f2']; simpa using dwt)
    obtain ⟨l4, h4, e4, f4', -⟩ := pre ayt h3 (fun _ => by rw [f3']; exact fun e => dyT (Option.some.inj e).symm)
    exact ⟨l4, by rwa [show D - k + 1 + 1 + 1 + 1 = D - k + 4 by omega] at h4,
      by rw [e4, e3, e2, e1, ep], f4'⟩
  have hE1 : E ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact c.o2.hY
  have hFd := dropLast_mem_nbw' hF1
  have tFd : Fr.dropLast.tail.head? = some Tm := by
    rw [tail_head?_dropLast (by rw [length_of_mem_nbw c.o2.hZ]; omega), pred_end hF1]
  -- the cycle `C2` seen from `t`
  obtain ⟨hEr, eEr⟩ := reverse_mem_nbw c.o2.hY
  obtain ⟨hB0, eB0, fB0⟩ := back ltF (show 1 ≤ D by omega)
  simp only [List.headD_cons] at hB0 eB0
  have fB0' : firstStep ((t :: Fr).reverse.drop 1) = some T := by
    rw [fB0 (by omega), List.tail_cons, head?_of_mem_nbw c.o2.hZ]
  have fEr : firstStep E.reverse = some y := by
    rw [firstStep_reverse (by rw [length_of_mem_nbw c.o2.hY]; omega), pred_end hE1, hyE]
  have oC2t : OddAt G D t E.reverse ((t :: Fr).reverse.drop 1) :=
    ⟨hEr, by rwa [show D - 1 = D - 1 from rfl] at hB0, by rw [fEr, fB0']; exact fun e => dyT (Option.some.inj e),
      by rw [eEr, eB0, pos_cons c.o2.hZ (by omega)]; exact ax3⟩
  -- the cycle `D1` seen from `t`
  have pB0 : ((t :: Fr).reverse.drop 1).tail.head? = some u := by
    rw [pred_end (show (t :: Fr).reverse.drop 1 ∈ nbw G t (D - 2 + 1) by
      rw [show D - 2 + 1 = D - 1 by omega]; exact hB0)]
    have := pos_prefix (show (t :: Fr).reverse ∈ nbw G t D from by
      have hr := (reverse_mem_nbw ltF).1; simp only [List.headD_cons] at hr; exact hr) (show D - 1 ≤ D by omega)
      (show D - 2 ≤ D - 1 by omega)
    rw [show D - (D - 1) = 1 by omega] at this
    rw [this]
    have := pos_reverse ltF (show D - 2 ≤ D by omega)
    simp only [List.headD_cons] at this
    rw [this, show D - (D - 2) = 2 by omega, pos_cons c.o2.hZ (by omega)]
  set y2 := pos x Wt1 2 with hy2
  have p1t1 : pos x Wt1 1 = x3 := Option.some.inj (by rw [← firstStep_pos_one hWt1 (by omega), fWt1, f3])
  have ax3y2 : G.Adj x3 y2 := by have := adj_pos hWt1 (show 1 < D by omega); rwa [p1t1] at this
  have hA1t : y2 :: (t :: Fr).reverse.drop 1 ∈ nbw G t (D - 1 + 1) :=
    step_cons hB0 (by rw [eB0, pos_cons c.o2.hZ (by omega)]; exact ax3y2) (by
      rw [pB0]; intro v hv e; rw [Option.mem_def, Option.some.injEq] at hv; exact pWt1 (by rw [e, ← hv]))
  rw [show D - 1 + 1 = D by omega] at hA1t
  obtain ⟨hb1, eb1, fb1⟩ := back hWt1 (show 2 ≤ D by omega)
  rw [eWt1] at hb1 eb1
  obtain ⟨l1, hl1, el1, fl1, -⟩ := pre at1 hb1 (fun _ => by rw [fb1 (by omega)]; exact npt1)
  obtain ⟨Ut1, hUt1, eUt1, fUt1, -⟩ := pre htt hl1 (fun _ => by rw [fl1]; exact fun e => nt1 (Option.some.inj e))
  rw [show D - 2 + 1 + 1 = D by omega] at hUt1
  have eD1t : EvenAt G D t (y2 :: (t :: Fr).reverse.drop 1) Ut1 :=
    ⟨hA1t, hUt1, by rw [eUt1, el1, eb1]; rfl, by
      rw [firstStep_cons hB0 (by omega), fB0', fUt1]; exact fun e => ht'T (Option.some.inj e).symm⟩
  -- the cycle `C2` seen from `x3`, and `D1` at `x3`
  obtain ⟨oC2, -, -, fZ2, fY2, -, -⟩ := c.o2.shift hg
  -- direction analysis for the walks to the other neighbours of `w`
  have wdir : ∀ n W, G.Adj w n → n ≠ T → W ∈ nbw G x D → W.headD x = n → W.tail.head? ≠ some w →
      firstStep W = some x1 ∧ ((pos x W 2 = v ∧ pos x W 3 = vo) ∨
        (pos x W 2 = y1 ∧ pos x W 3 = x6 ∧ pos x W 4 = x9)) := by
    intro n W hn hnT hW eW np
    have hW1 : W ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    have hW2 : W ∈ nbw G x (D - 2 + 2) := by rwa [show D - 2 + 2 = D by omega]
    obtain ⟨hWd, eWd⟩ := dropLast_mem_nbw' hW1
    rw [eW] at eWd
    have tWd : W.dropLast.tail.head? = W.tail.head? :=
      tail_head?_dropLast (by rw [length_of_mem_nbw hW]; omega)
    have hV : w :: W.dropLast ∈ nbw G (pos x W 1) (D - 1 + 1) :=
      step_cons hWd (by rw [eWd]; exact hn.symm) (by
        rw [tWd]; intro v hv e; rw [Option.mem_def] at hv; exact np (by rw [hv, e]))
    obtain ⟨c', fc', ac'⟩ := firstStep_adj hW1
    have pc' : pos x W 1 = c' := Option.some.inj (by rw [← firstStep_pos_one hW (by omega), fc'])
    rcases hg.eq_of_adj_of_three ax2 ax1 ax3 d21 d23 d13 ac' with e | e | e
    · -- along `x2`: a pair at `x2` ending at `w`
      exfalso
      obtain ⟨hTEd, eTEd⟩ := dropLast_mem_nbw' (show (T :: E) ∈ nbw G x (D - 1 + 1) by
        rw [show D - 1 + 1 = D by omega]; exact c.o2.long hg)
      rw [pos_cons c.o2.hY (by omega), ← c.agree hg (show 1 ≤ D - 2 by omega)] at hTEd eTEd
      have hV' : w :: (T :: E).dropLast ∈ nbw G x2 (D - 1 + 1) :=
        step_cons hTEd (by rw [eTEd]; exact aTw) (by
          rw [tail_head?_dropLast (by rw [List.length_cons, length_of_mem_nbw c.o2.hY]; omega),
            List.tail_cons, head?_of_mem_nbw c.o2.hY]
          intro v hv e; rw [Option.mem_def, Option.some.injEq] at hv; exact dwt (e.trans hv.symm))
      rw [pc', e] at hV eWd
      rw [show D - 1 + 1 = D by omega] at hV hV'
      rcases c.x2end h (mem_nbwLE hV le_rfl) (mem_nbwLE hV' le_rfl) rfl (by
        intro e'; have := congrArg (fun l => List.headD l x2) (List.cons.inj e').2
        rw [eWd] at this
        rw [this, show (T :: E).dropLast = T :: E.dropLast from
          List.dropLast_cons_of_ne_nil (ne_nil_of_mem_nbw c.o2.hY)] at hnT
        exact hnT rfl) with e' | e' | e' | e' <;> simp only [List.headD_cons] at e'
      · exact dwS e'
      · exact dwSm e'
      · exact aTw.ne e'.symm
      · exact dwTm e'
    · have fW1 : firstStep W = some x1 := by rw [fc', e]
      refine ⟨fW1, ?_⟩
      have p1 : pos x W 1 = x1 := by rw [pc', e]
      rcases pos2 W D hW (by omega) fW1 with h2 | h2
      · left
        refine ⟨h2, ?_⟩
        have hadj := adj_pos hW (show 2 < D by omega); rw [h2] at hadj
        rcases hg.eq_of_adj_of_three ax1v.symm avr avvo d1r (Ne.symm dvox1) (Ne.symm dvor) hadj with
          e3 | e3 | e3
        · exfalso
          exact Gir.pos_pred_ne_succ hW (show 1 ≤ 2 by omega) (by omega) (by rw [p1, e3])
        · exfalso
          obtain ⟨hp, ep, fp⟩ := back lsZ (show 3 ≤ D by omega)
          simp only [List.headD_cons] at hp ep
          obtain ⟨UA, hUA, eUA, fUA, -⟩ := pre ays hp (fun _ => by
            rw [fp (by omega), List.tail_cons, head?_of_mem_nbw c.o1.hZ]
            exact fun e' => dyS (Option.some.inj e').symm)
          obtain ⟨UB, hUB, eUB, fUB⟩ := fromY4 n W 3 hn hnT hW eW np (by omega)
          exact c.yST h hUA hUB (by omega) (by omega) (by omega)
            (by rw [eUA, ep, eUB, e3, pos_cons c.o1.hZ (by omega)]) fUA fUB
        · exact e3
      · right
        refine ⟨h2, ?_⟩
        have hadj := adj_pos hW (show 2 < D by omega); rw [h2] at hadj
        rcases hg.eq_of_adj_of_three ax1y1.symm ay16 ay17 d16 d17 d67 hadj with e3 | e3 | e3
        · exfalso
          exact Gir.pos_pred_ne_succ hW (show 1 ≤ 2 by omega) (by omega) (by rw [p1, e3])
        · refine ⟨e3, ?_⟩
          have hadj4 := adj_pos hW (show 3 < D by omega); rw [e3] at hadj4
          rcases hg.eq_of_adj_of_three ay16.symm a68 a69 d18 (Ne.symm d9y1) (Ne.symm d98) hadj4 with
            e4 | e4 | e4
          · exfalso
            exact Gir.pos_pred_ne_succ hW (show 1 ≤ 3 by omega) (by omega) (by rw [h2, e4])
          · exfalso
            obtain ⟨UA, hUA, eUA, fUA⟩ := fromY s s' s1 Ws1 4 ays hss as1 hs'y ns1 hWs1 eWs1 nps1 (by omega)
            obtain ⟨UB, hUB, eUB, fUB⟩ := fromY4 n W 4 hn hnT hW eW np (by omega)
            exact c.yST h hUA hUB (by omega) (by omega) (by omega) (by rw [eUA, eUB, e4]) fUA fUB
          · exact e4
        · -- through `x7`: `t` would carry `C2`, `D1` and a new odd cycle
          exfalso
          obtain ⟨hb2, eb2, fb2⟩ := back hWt2 (show 3 ≤ D by omega)
          rw [eWt2] at hb2 eb2
          obtain ⟨m1, hm1, em1, fm1, -⟩ := pre at2 hb2 (fun _ => by rw [fb2 (by omega)]; exact npt2)
          obtain ⟨Ut2, hUt2, eUt2, fUt2, -⟩ := pre htt hm1
            (fun _ => by rw [fm1]; exact fun e' => nt2 (Option.some.inj e'))
          obtain ⟨hb4, eb4, fb4⟩ := back hW (show 4 ≤ D by omega)
          rw [eW] at hb4 eb4
          obtain ⟨q1, hq1, eq1, fq1, -⟩ := pre hn hb4 (fun _ => by rw [fb4 (by omega)]; exact np)
          obtain ⟨q2, hq2, eq2, fq2, -⟩ := pre aTw hq1
            (fun _ => by rw [fq1]; exact fun e' => hnT (Option.some.inj e'))
          obtain ⟨Uw, hUw, eUw, fUw, -⟩ := pre c.o2.adj hq2
            (fun _ => by rw [fq2]; exact fun e' => dwt (Option.some.inj e'))
          rw [show D - 3 + 1 + 1 = D - 1 by omega] at hUt2
          rw [show D - 4 + 1 + 1 + 1 = D - 1 by omega] at hUw
          have fneN : firstStep Ut2 ≠ firstStep Uw := by
            rw [fUt2, fUw]; exact fun e' => ht'T (Option.some.inj e')
          have adjN : G.Adj (Ut2.headD t) (Uw.headD t) := by
            rw [eUt2, em1, eb2, eUw, eq2, eq1, eb4, show pos x Wt2 3 = pos x W 3 from e3.symm]
            exact adj_pos hW (show 3 < D by omega)
          have oNew : OddAt G D t Ut2 Uw := ⟨hUt2, hUw, fneN, adjN⟩
          exact h.odd_odd_even oC2t oNew eD1t
            (fun hh => ht'y (Option.some.inj (fUt2.symm.trans (hh.1.symm.trans fEr))))
            (fun hh => dyT (Option.some.inj (fEr.symm.trans (hh.1.trans fUw))))
    · -- along `x3`: `x3` would carry `C2`, `D1` and a new odd cycle
      exfalso
      rw [pc', e] at hWd eWd hV
      have hY3 : w :: Fr.dropLast ∈ nbw G x3 (D - 2 + 1) :=
        step_cons hFd.1 (by rw [hFd.2]; exact aTw) (by
          rw [tFd]; intro v' hv e'; rw [Option.mem_def, Option.some.injEq] at hv; exact dwTm (e'.trans hv.symm))
      rw [show D - 2 + 1 = D - 1 by omega] at hY3
      have hVD : w :: W.dropLast ∈ nbw G x3 D := by rwa [show D - 1 + 1 = D by omega] at hV
      have fne := hg.firstStep_ne x3 hY3 hVD (by omega) le_rfl rfl (ne_of_length_ne hY3 hVD (by omega))
      rw [firstStep_cons hFd.1 (by omega), firstStep_cons hWd (by omega)] at fne
      have oNew : OddAt G D x3 (w :: Fr.dropLast) W.dropLast :=
        ⟨hY3, hWd, by rw [firstStep_cons hFd.1 (by omega)]; exact fne, by rw [eWd]; exact hn⟩
      have fFd : firstStep Fr.dropLast = some u := firstStep_dropLast_eq (show Fr ∈ nbw G x (D - 3 + 2) by
        rw [show D - 3 + 2 = D - 1 by omega]; exact c.o2.hZ)
      exact h.odd_odd_even oC2 oNew eD1
        (fun hh => firstStep_dropLast_ne hW2 (hh.2.symm.trans fZ2))
        (fun hh => dxu (Option.some.inj (fZ2.symm.trans (hh.2.trans
          ((firstStep_cons hFd.1 (by omega)).trans fFd)))))
  -- the two other neighbours of `w`
  have hcard : #((G.neighborFinset w).erase T) = 2 := by
    rw [card_erase_of_mem (by rw [mem_neighborFinset]; exact aTw.symm), card_neighborFinset_eq_degree, hcub w]
  obtain ⟨w₁, w₂, h12, hww⟩ := card_eq_two.mp hcard
  have m1 : w₁ ∈ (G.neighborFinset w).erase T := by rw [hww]; simp
  have m2 : w₂ ∈ (G.neighborFinset w).erase T := by rw [hww]; simp
  rw [mem_erase, mem_neighborFinset] at m1 m2
  obtain ⟨W₁, hW₁, eW₁, np₁⟩ := reachW w₁ m1.2 m1.1
  obtain ⟨W₂, hW₂, eW₂, np₂⟩ := reachW w₂ m2.2 m2.1
  obtain ⟨g₁, k₁⟩ := wdir w₁ W₁ m1.2 m1.1 hW₁ eW₁ np₁
  obtain ⟨g₂, k₂⟩ := wdir w₂ W₂ m2.2 m2.1 hW₂ eW₂ np₂
  -- not both the same way
  have notSame : pos x W₁ 2 ≠ pos x W₂ 2 := by
    intro e
    have hW₁' : W₁ ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    have hW₂' : W₂ ∈ nbw G x (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    obtain ⟨hd1, ed1⟩ := dropLast_mem_nbw' hW₁'
    obtain ⟨hd2, ed2⟩ := dropLast_mem_nbw' hW₂'
    have q1 : pos x W₁ 1 = x1 := Option.some.inj (by rw [← firstStep_pos_one hW₁ (by omega), g₁])
    have q2 : pos x W₂ 1 = x1 := Option.some.inj (by rw [← firstStep_pos_one hW₂ (by omega), g₂])
    rw [q1] at hd1 ed1; rw [q2] at hd2 ed2
    rw [eW₁] at ed1; rw [eW₂] at ed2
    have V1 : w :: W₁.dropLast ∈ nbw G x1 (D - 1 + 1) :=
      step_cons hd1 (by rw [ed1]; exact m1.2.symm) (by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw hW₁]; omega)]
        intro v' hv e'; rw [Option.mem_def] at hv; exact np₁ (by rw [hv, e']))
    have V2 : w :: W₂.dropLast ∈ nbw G x1 (D - 1 + 1) :=
      step_cons hd2 (by rw [ed2]; exact m2.2.symm) (by
        rw [tail_head?_dropLast (by rw [length_of_mem_nbw hW₂]; omega)]
        intro v' hv e'; rw [Option.mem_def] at hv; exact np₂ (by rw [hv, e']))
    have := hg.eq_of_firstStep_eq x1 V1 V2 (by omega) (by omega) rfl (by
      rw [firstStep_cons hd1 (by omega), firstStep_cons hd2 (by omega),
        firstStep_dropLast_eq (show W₁ ∈ nbw G x (D - 2 + 2) by rwa [show D - 2 + 2 = D by omega]),
        firstStep_dropLast_eq (show W₂ ∈ nbw G x (D - 2 + 2) by rwa [show D - 2 + 2 = D by omega]), e])
    have := congrArg (fun l => List.headD l x1) (List.cons.inj this).2
    rw [ed1, ed2] at this
    exact h12 this
  -- name them: `Wy` through `y1`, `Wv` through `v`
  obtain ⟨wa, wb, Wy, Wv, awa, awb, hWy, eWy, npy, fWy, py2, py4, hWv, eWv, npv, fWv, pv2, pv3⟩ :
      ∃ wa wb Wy Wv, G.Adj w wa ∧ G.Adj w wb ∧ Wy ∈ nbw G x D ∧ Wy.headD x = wa ∧
        Wy.tail.head? ≠ some w ∧ firstStep Wy = some x1 ∧ pos x Wy 2 = y1 ∧ pos x Wy 4 = x9 ∧
        Wv ∈ nbw G x D ∧ Wv.headD x = wb ∧ Wv.tail.head? ≠ some w ∧ firstStep Wv = some x1 ∧
        pos x Wv 2 = v ∧ pos x Wv 3 = vo := by
    rcases k₁ with ⟨a1, b1⟩ | ⟨a1, -, c1⟩ <;> rcases k₂ with ⟨a2, b2⟩ | ⟨a2, -, c2⟩
    · exact absurd (a1.trans a2.symm) notSame
    · exact ⟨w₂, w₁, W₂, W₁, m2.2, m1.2, hW₂, eW₂, np₂, g₂, a2, c2, hW₁, eW₁, np₁, g₁, a1, b1⟩
    · exact ⟨w₁, w₂, W₁, W₂, m1.2, m2.2, hW₁, eW₁, np₁, g₁, a1, c1, hW₂, eW₂, np₂, g₂, a2, b2⟩
    · exact absurd (a1.trans a2.symm) notSame
  -- `D3` at `x1`
  obtain ⟨eD3, pA3, pB3⟩ := evenAt x1 wb w wa Wy Wv ax1 hWy eWy awa npy fWy hWv eWv awb.symm npv fWv
    (by rw [py2, pv2]; exact dy1v)
  -- shift `C1`, `D2`, `D3` to `v`
  obtain ⟨oX1, -, -, -, fYX1, pZX1, pYX1⟩ := c.o1.shift hg
  obtain ⟨oV, -, -, fZV, fYV, pZV, -⟩ := oX1.symm.shift hg
  have b1 : pos x1 ((Y.headD x) :: Zq.dropLast) 1 = v := by rw [pYX1 1 (by omega)]
  rw [b1] at oV fZV pZV
  obtain ⟨eV2, hR2, fR2, fS2, pR2, -⟩ := eD2.shift hg
  obtain ⟨eV3, hR3, fR3, fS3, pR3, -⟩ := eD3.shift hg
  have b2 : pos x1 (s' :: (s :: Zq).dropLast) 1 = v := by rw [pB2 1 (by omega), p2sZ]
  have b3 : pos x1 (w :: Wv.dropLast) 1 = v := by rw [pB3 1 (by omega), pv2]
  rw [b2] at eV2 fR2 pR2 hR2
  rw [b3] at eV3 fR3 pR3 hR3
  -- the facts for `x3_case2` at `v`
  have fYV' : firstStep (((((Y.drop 1).dropLast ++ [x, x1]).headD x1) ::
      ((Y.headD x) :: Zq.dropLast).dropLast)) = some r := by rw [fYV, pYX1 2 (by omega)]
  have pZV2 := pZV 1 (by omega)
  rw [pZX1 0 (by omega), pos_zero c.o1.hY] at pZV2
  have fS2' := fS2
  rw [pB2 2 (by omega), pos_cons c.o1.hZ (by omega)] at fS2'
  have fS3' := fS3
  rw [pB3 2 (by omega), pv3] at fS3'
  have pR2_2 := pR2 1 (by omega)
  rw [pA2 1 (by omega), ps1] at pR2_2
  have pR3_2 := pR3 1 (by omega)
  rw [pA3 1 (by omega), py2] at pR3_2
  have pR2_4 := pR2 3 (by omega)
  rw [pA2 3 (by omega)] at pR2_4
  have pR3_4 := pR3 3 (by omega)
  rw [pA3 3 (by omega), py4] at pR3_4
  -- `v` is saturated
  have d34 : ((pos x1 (s' :: Ws1.dropLast) (D - 1)) :: (s' :: (s :: Zq).dropLast).dropLast).headD v ≠
      ((pos x1 (w :: Wy.dropLast) (D - 1)) :: (w :: Wv.dropLast).dropLast).headD v := by
    simp only [List.headD_cons]
    rw [pA2 (D - 1) (by omega), pA3 (D - 1) (by omega), show D - 1 + 1 = D by omega,
      pos_length hWs1, pos_length hWy]
    intro e
    have := hg.eq_of_firstStep_eq x hWs1 hWy le_rfl le_rfl e (by rw [fs1, fWy])
    apply d98
    rw [← py4, ← this]
  have lV := oV.long hg
  have lV' := oV.symm.long hg
  have hsV := h.satBy_of_2222 v oV.adj.ne (h.even_odd_end eV3 oV).symm (h.even_odd_end eV2 oV).symm
    (h.even_odd_end eV3 oV.symm).symm (h.even_odd_end eV2 oV.symm).symm (Ne.symm d34)
    (mem_nbwLE oV.hY (by omega)) (mem_nbwLE lV' le_rfl) rfl rfl (ne_of_length_ne oV.hY lV' (by omega))
    (mem_nbwLE lV le_rfl) (mem_nbwLE oV.hZ (by omega)) rfl rfl (ne_of_length_ne lV oV.hZ (by omega))
    (mem_nbwLE eV3.hA le_rfl) (mem_nbwLE eV3.hB le_rfl) rfl eV3.he.symm (fun e => eV3.fne (by rw [e]))
    (mem_nbwLE eV2.hA le_rfl) (mem_nbwLE eV2.hB le_rfl) rfl eV2.he.symm (fun e => eV2.fne (by rw [e]))
  exact h.x3_case2 oV fZV fYV' pZV2 eV3 fS3' fR3 eV2 fS2' fR2 pR3_2 pR2_2 dy1x.symm
    (by rw [pR3_4, pR2_4]; exact d98) dvor dvox1 (Ne.symm d1r) hsV

end P31

end LeapsInBounds.Proofs.CubicDefectFour

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.CubicGirth

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- **Two odd cycles sharing exactly one direction** at a vertex are impossible ([MPV] Lemmas 3.1,
3.2 and Prop 3.1 together). -/
theorem two_odd_one_dir {x : V} {Y Zq E Fr : List V} (o1 : OddAt G D x Y Zq) (o2 : OddAt G D x E Fr)
    (fu : firstStep Y = firstStep E) (fqr : firstStep Zq ≠ firstStep Fr) : False := by
  have hg := h.gir
  have hD := h.five_le
  by_cases hp : pos x Y (D - 2) = pos x E (D - 2)
  · by_cases he : Y.headD x = E.headD x
    · -- `Y = E`: a `Θ'`
      have hYE := hg.unique x (mem_nbwLE o1.hY le_rfl) (mem_nbwLE o2.hY le_rfl) he
      subst hYE
      have l1 := o1.symm.long hg
      have l2 := o2.symm.long hg
      exact h.no_theta o1.hY l1 l2 rfl rfl rfl
        (by rw [o1.symm.firstStep_long hg]; exact o1.fne)
        (by rw [o2.symm.firstStep_long hg]; exact o2.fne)
        (by rw [o1.symm.firstStep_long hg, o2.symm.firstStep_long hg]; exact fqr)
    · exact (P31.mk o1 o2 fu fqr hp he).false_ h
  · exact (L32.mk o1 o2 fu fqr hp).false_ h

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
