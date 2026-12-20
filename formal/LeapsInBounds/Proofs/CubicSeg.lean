module

public import LeapsInBounds.Proofs.CubicClassify
import Mathlib.Tactic

/-!
# Segments, joins, moving a `2D`-cycle, and counting pairs

* `rseg`, `seg`: the part of a walk between positions `i ≤ j`, backwards or forwards.
* `join`: a walk followed by a walk from its end (positions on both parts).
* `EvenAt.shiftN`: a `2D`-cycle seen from the vertex `k` steps along its arc `B`.
* `Def4.pairs_le`: walks with a common first step `d`, each paired with a walk to the same end
  leaving in another direction, number at most `4` (the budget).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The part of `W` between positions `i ≤ j`, walked backwards from `pos W j`. -/
lemma rseg {x : V} {L i j : ℕ} {W : List V} (hW : W ∈ nbw G x L) (hij : i ≤ j) (hj : j ≤ L) :
    ∃ S, S ∈ nbw G (pos x W j) (j - i) ∧ S.headD (pos x W j) = pos x W i ∧
      ∀ t, t ≤ j - i → pos (pos x W j) S t = pos x W (j - t) := by
  obtain ⟨hP, eP⟩ := prefix_mem_nbw hW hj
  obtain ⟨hR, -⟩ := reverse_mem_nbw hP
  have pR : ∀ t, t ≤ j → pos (pos x W j) (W.drop (L - j)).reverse t = pos x W (j - t) := by
    intro t ht
    have := pos_reverse hP ht
    rw [eP] at this
    rw [this, pos_prefix hW hj (by omega)]
  rw [eP] at hR
  obtain ⟨hS, eS⟩ := prefix_mem_nbw hR (show j - i ≤ j by omega)
  refine ⟨_, hS, ?_, fun t ht => ?_⟩
  · rw [eS, pR _ (by omega), show j - (j - i) = i by omega]
  · rw [pos_prefix hR (by omega) ht, pR t (by omega)]

/-- The part of `W` between positions `i ≤ j`, walked forwards from `pos W i`. -/
lemma seg {x : V} {L i j : ℕ} {W : List V} (hW : W ∈ nbw G x L) (hij : i ≤ j) (hj : j ≤ L) :
    ∃ S, S ∈ nbw G (pos x W i) (j - i) ∧ S.headD (pos x W i) = pos x W j ∧
      ∀ t, t ≤ j - i → pos (pos x W i) S t = pos x W (i + t) := by
  obtain ⟨S, hS, eS, pS⟩ := rseg hW hij hj
  obtain ⟨hR, eR⟩ := reverse_mem_nbw hS
  rw [eS] at hR eR
  refine ⟨_, hR, eR, fun t ht => ?_⟩
  have := pos_reverse hS ht
  rw [eS] at this
  rw [this, pS _ (by omega), show j - (j - i - t) = i + t by omega]

/-- **Join** two walks at the end of the first. -/
lemma join {x : V} {m n : ℕ} {P Q : List V} (hP : P ∈ nbw G x m) (hQ : Q ∈ nbw G (P.headD x) n)
    (hj : 1 ≤ m → 1 ≤ n → firstStep Q ≠ some (pos x P (m - 1))) :
    ∃ R, R ∈ nbw G x (m + n) ∧ R.headD x = Q.headD (P.headD x) ∧
      (∀ t, t ≤ m → pos x R t = pos x P t) ∧
      (∀ t, t ≤ n → pos x R (m + t) = pos (P.headD x) Q t) := by
  have hjc : ∀ t ∈ Q.dropLast.getLast?, some t ≠ P.tail.head? := by
    intro t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [mem_nbw_zero.mp hQ] at ht; simp at ht
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [mem_nbw_zero.mp hP]; simp
    rw [getLast?_dropLast_eq_firstStep (by rw [length_of_mem_nbw hQ]; omega)] at ht
    rw [pred_end (show P ∈ nbw G x (m - 1 + 1) by rwa [show m - 1 + 1 = m by omega])]
    intro e
    apply hj hm hn
    rw [Option.mem_def] at ht
    rw [ht, e]
  obtain ⟨hR, eR, -⟩ := append_mem_nbw hP hQ hjc
  refine ⟨_, hR, eR, fun t ht => pos_append_left hP hQ ht, fun t ht => ?_⟩
  rw [pos_append_right hP hQ (by omega) (by omega), show m + t - m = t by omega]

/-- The first step of a walk with known position `1`. -/
lemma firstStep_of_pos {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x j) (hj : 1 ≤ j) {u : V}
    (hu : pos x l 1 = u) : firstStep l = some u := by
  rw [firstStep_pos_one h hj, hu]

/-- A `2D`-cycle seen from the vertex `k` steps along `B`: `F` continues along `B` (and then back
along `A`), `Bk` goes back along `B` (and then along `A`). -/
theorem EvenAt.shiftN {D : ℕ} {x : V} {A B : List V} (e : EvenAt G D x A B) (hg : Gir G D) :
    ∀ k, 1 ≤ k → k ≤ D - 1 → ∃ F Bk, EvenAt G D (pos x B k) F Bk ∧
      (∀ i, i + k ≤ D → pos (pos x B k) F i = pos x B (k + i)) ∧
      (∀ i, i ≤ k → pos (pos x B k) F (D - k + i) = pos x A (D - i)) ∧
      (∀ i, i ≤ k → pos (pos x B k) Bk i = pos x B (k - i)) ∧
      (∀ i, i + k ≤ D → pos (pos x B k) Bk (k + i) = pos x A i) ∧
      firstStep F = some (pos x B (k + 1)) ∧ firstStep Bk = some (pos x B (k - 1)) := by
  have hD := hg.four_le
  intro k hk1 hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨eS, -, fB, fF, pB, pF⟩ := e.shift hg
      refine ⟨_, _, eS, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fF, ?_⟩
      · rw [pF i (by omega), add_comm]
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp only [Nat.add_zero, Nat.zero_add, Nat.sub_zero]
          rw [pF (D - 1) (by omega), show D - 1 + 1 = D by omega, pos_length e.hB,
            ← e.he, ← pos_length e.hA]
        · rw [show D - (0 + 1) + 1 = D by omega, pos_length eS.hA]; rfl
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [pos_zero eS.hB]
        · rw [pB 0 (by omega), pos_zero e.hA, show 0 + 1 - 1 = 0 from rfl, pos_zero e.hB]
      · rw [show 0 + 1 + i = i + 1 by omega, pB i (by omega)]
      · rw [fB, show 0 + 1 - 1 = 0 from rfl, pos_zero e.hB]
    · obtain ⟨F, Bk, eFB, pF, pFA, pBk, pBkA, fF, fBk⟩ := ih (by omega) (by omega)
      obtain ⟨eS, eh, fB', fF', pB', pF'⟩ := eFB.symm.shift hg
      have b : pos (pos x B k) F 1 = pos x B (k + 1) := pF 1 (by omega)
      rw [b] at eS pF' pB' fB'
      refine ⟨_, _, eS, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
      · rw [pF' i (by omega), pF (i + 1) (by omega), show k + (i + 1) = k + 1 + i by omega]
      · rcases Nat.lt_or_ge i (k + 1) with hik | hik
        · rw [pF' (D - (k + 1) + i) (by omega), show D - (k + 1) + i + 1 = D - k + i by omega,
            pFA i (by omega)]
        · have hi' : i = k + 1 := by omega
          subst hi'
          rw [show D - (k + 1) + (k + 1) = D by omega, pos_length eS.hA, List.headD_cons,
            show D - 1 = k + (D - 1 - k) by omega, pBkA (D - 1 - k) (by omega),
            show D - (k + 1) = D - 1 - k by omega]
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [pos_zero eS.hB, Nat.sub_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [pB' j (by omega), pBk j (by omega), show k + 1 - (j + 1) = k - j by omega]
      · rw [show k + 1 + i = (k + i) + 1 by omega, pB' (k + i) (by omega), pBkA i (by omega)]
      · rw [fF', pF 2 (by omega), show k + 2 = k + 1 + 1 by omega]
      · rw [fB', show k + 1 - 1 = k by omega]

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- **Counting pairs.** Walks from `v` with first step `d`, each with a partner walk to the same
end leaving `v` in another direction, number at most `4`. -/
theorem pairs_le (v : V) (d : Option V) (T : Finset (List V))
    (hT : ∀ U ∈ T, U ∈ nbwLE G v D ∧ firstStep U = d ∧
      ∃ U', U' ∈ nbwLE G v D ∧ U'.headD v = U.headD v ∧ firstStep U' ≠ d) : #T ≤ 4 := by
  classical
  set E := T.image (fun U => U.headD v) with hE
  have key : ∀ w ∈ E, (#(T.filter (fun U => U.headD v = w)) : ℤ) ≤ (mult (G := G) v D w : ℤ) - 1 := by
    intro w hw
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hw
    obtain ⟨-, -, U', hU', eU', fU'⟩ := hT U hU
    have hnot : U' ∉ T.filter (fun W => W.headD v = U.headD v) := by
      intro hm
      exact fU' (hT U' (mem_filter.mp hm).1).2.1
    have hsub : insert U' (T.filter (fun W => W.headD v = U.headD v)) ⊆
        (nbwLE G v D).filter (fun l => l.headD v = U.headD v) := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact mem_filter.mpr ⟨hU', eU'⟩
      · obtain ⟨hlT, hle⟩ := mem_filter.mp hl
        exact mem_filter.mpr ⟨(hT l hlT).1, hle⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem hnot] at this
    unfold mult
    push_cast
    omega
  have hsum : (#T : ℤ) = ∑ w ∈ E, (#(T.filter (fun U => U.headD v = w)) : ℤ) := by
    rw [card_eq_sum_card_image (fun U => U.headD v) T]
    push_cast; rfl
  have hb := h.budget v E
  have := sum_le_sum key
  have : (#T : ℤ) ≤ 4 := by linarith
  exact_mod_cast this

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
