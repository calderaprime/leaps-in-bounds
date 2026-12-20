module

public import LeapsInBounds.Proofs.CubicP31
import Mathlib.Tactic

/-!
# No vertex lies on two different `(2D-1)`-cycles ([MPV] type (i))

`OddAt.shiftN`: move the description of an odd cycle `k` steps along an arc. `Def4.two_odd`: two
different odd cycles through a vertex are impossible (move to where they part, then
`two_odd_one_dir`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- After `k` steps along the arc `Z`: an arc `F` continuing along `Z` and an arc `B` back (along `Z`
to `x`, then along `Y`). -/
theorem OddAt.shiftN {D : ℕ} {x : V} {Y Z : List V} (o : OddAt G D x Y Z) (hg : Gir G D) :
    ∀ k, 1 ≤ k → k ≤ D - 1 → ∃ F B, OddAt G D (pos x Z k) F B ∧
      (∀ i, i + k ≤ D - 1 → pos (pos x Z k) F i = pos x Z (k + i)) ∧
      firstStep B = some (pos x Z (k - 1)) ∧
      (∀ i, i ≤ k → pos (pos x Z k) B i = pos x Z (k - i)) ∧
      (k ≤ D - 2 → pos (pos x Z k) B (k + 1) = pos x Y 1) := by
  have hD := hg.four_le
  intro k hk1 hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨oS, -, -, fB, -, pB, pF⟩ := o.shift hg
      refine ⟨_, _, oS, fun i hi => ?_, by rw [fB, pos_zero o.hZ], fun i hi => ?_, fun _ => ?_⟩
      · rw [pF i (by omega), add_comm]
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [pos_zero oS.hZ]
        · rw [pB 0 (by omega), pos_zero o.hY, show 0 + 1 - 1 = 0 from rfl, pos_zero o.hZ]
      · rw [pB 1 (by omega)]
    · obtain ⟨F, B, oFB, pF, -, pB, pB1⟩ := ih (by omega) (by omega)
      obtain ⟨oS, -, -, fB', -, pB', pF'⟩ := oFB.symm.shift hg
      have b : pos (pos x Z k) F 1 = pos x Z (k + 1) := pF 1 (by omega)
      rw [b] at oS fB' pF' pB'
      refine ⟨_, _, oS, fun i hi => ?_, by rw [fB', show k + 1 - 1 = k by omega], fun i hi => ?_,
        fun hk2 => ?_⟩
      · rw [pF' i (by omega), pF (i + 1) (by omega), show k + (i + 1) = k + 1 + i by omega]
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [pos_zero oS.hZ, Nat.sub_zero]
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          rw [pB' i' (by omega), pB i' (by omega), show k + 1 - (i' + 1) = k - i' by omega]
      · rw [pB' (k + 1) (by omega), pB1 (by omega)]

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- **No vertex lies on two different odd cycles.** -/
theorem two_odd {x : V} {Y Z Y' Z' : List V} (o : OddAt G D x Y Z) (o' : OddAt G D x Y' Z')
    (hd : ¬ (Y = Y' ∧ Z = Z')) (hd' : ¬ (Y = Z' ∧ Z = Y')) : False := by
  classical
  have hg := h.gir
  have hD := h.five_le
  have hcub := h.cubic
  -- two odd cycles sharing an arc's first step and the other arc's first step too
  have both : ∀ {Y Z Y' Z' : List V}, OddAt G D x Y Z → OddAt G D x Y' Z' →
      firstStep Y = firstStep Y' → firstStep Z = firstStep Z' → ¬ (Y = Y' ∧ Z = Z') → False := by
    intro Y Z Y' Z' o o' fY fZ hne
    -- the arcs `Z`, `Z'` differ (else `Y = Y'` too)
    have hZZ : Z ≠ Z' := by
      intro hZ; subst hZ
      apply hne; refine ⟨?_, rfl⟩
      by_contra hYY
      have l := o.long hg
      have l' := o'.long hg
      have := hg.eq_of_firstStep_eq x l l' le_rfl le_rfl rfl (by
        rw [o.firstStep_long hg, o'.firstStep_long hg, fY])
      exact hYY (List.cons.inj this).2
    -- the first position where `Z` and `Z'` differ
    have hex : ∃ k, k ≤ D - 1 ∧ pos x Z k ≠ pos x Z' k := by
      refine ⟨D - 1, le_rfl, fun e => hZZ ?_⟩
      exact hg.unique x (mem_nbwLE o.hZ le_rfl) (mem_nbwLE o'.hZ le_rfl)
        (by rw [← pos_length o.hZ, ← pos_length o'.hZ, e])
    set k := Nat.find hex with hk
    obtain ⟨hkD, hkne⟩ := Nat.find_spec hex
    have hmin : ∀ i, i < k → pos x Z i = pos x Z' i := by
      intro i hi
      have := Nat.find_min hex hi
      by_contra hc; exact this ⟨by omega, hc⟩
    have hk2 : 2 ≤ k := by
      by_contra hc
      rcases (show k = 0 ∨ k = 1 by omega) with e | e
      · rw [← hk, e, pos_zero o.hZ, pos_zero o'.hZ] at hkne; exact hkne rfl
      · apply hkne; rw [← hk, e]
        apply Option.some.inj
        rw [← firstStep_pos_one o.hZ (by omega), ← firstStep_pos_one o'.hZ (by omega), fZ]
    -- move both cycles to `v = pos Z (k - 1)`
    obtain ⟨F, B, oFB, pF, fB, -, -⟩ := o.shiftN hg (k - 1) (by omega) (by omega)
    obtain ⟨F', B', oFB', pF', fB', -, -⟩ := o'.shiftN hg (k - 1) (by omega) (by omega)
    rw [← hmin (k - 1) (by omega)] at oFB' pF'
    rw [← hmin (k - 1 - 1) (by omega)] at fB'
    apply h.two_odd_one_dir oFB.symm oFB'.symm (by rw [fB, fB'])
    rw [firstStep_pos_one oFB.hY (by omega), firstStep_pos_one oFB'.hY (by omega), pF 1 (by omega),
      pF' 1 (by omega), show k - 1 + 1 = k by omega]
    exact fun e => hkne (Option.some.inj e)
  -- the directions at `x`
  have hY1 : Y ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hY
  have hZ1 : Z ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o.hZ
  have hY1' : Y' ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o'.hY
  have hZ1' : Z' ∈ nbw G x (D - 2 + 1) := by rw [show D - 2 + 1 = D - 1 by omega]; exact o'.hZ
  obtain ⟨a, fa, ha⟩ := firstStep_adj hY1
  obtain ⟨b, fb, hb⟩ := firstStep_adj hZ1
  obtain ⟨a', fa', ha'⟩ := firstStep_adj hY1'
  obtain ⟨b', fb', hb'⟩ := firstStep_adj hZ1'
  have dab : a ≠ b := fun e => o.fne (by rw [fa, fb, e])
  have dab' : a' ≠ b' := fun e => o'.fne (by rw [fa', fb', e])
  obtain ⟨c, hc, dca, dcb⟩ := third_nb hcub ha hb dab
  have mem : ∀ w, G.Adj x w → w = a ∨ w = b ∨ w = c :=
    fun w hw => hg.eq_of_adj_of_three ha hb hc dab (Ne.symm dca) (Ne.symm dcb) hw
  rcases mem a' ha' with ea | ea | ea <;> rcases mem b' hb' with eb | eb | eb
  · exact dab' (ea.trans eb.symm)
  · exact both o o' (by rw [fa, fa', ea]) (by rw [fb, fb', eb]) hd
  · exact h.two_odd_one_dir o o' (by rw [fa, fa', ea]) (by rw [fb, fb', eb]; simpa using dcb.symm)
  · exact both o o'.symm (by rw [fa, fb', eb]) (by rw [fb, fa', ea])
      (fun ⟨e1, e2⟩ => hd' ⟨e1, e2⟩)
  · exact dab' (ea.trans eb.symm)
  · exact h.two_odd_one_dir o.symm o' (by rw [fb, fa', ea]) (by rw [fa, fb', eb]; simpa using dca.symm)
  · exact h.two_odd_one_dir o o'.symm (by rw [fa, fb', eb]) (by rw [fb, fa', ea]; simpa using dcb.symm)
  · exact h.two_odd_one_dir o.symm o'.symm (by rw [fb, fb', eb]) (by rw [fa, fa', ea]; simpa using dca.symm)
  · exact dab' (ea.trans eb.symm)

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
