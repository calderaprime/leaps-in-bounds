module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGame
import Mathlib.Tactic

/-!
# A cheaper check for the partition-matrix game (radius `n - 4`)

Same game and soundness argument as `QaryCoveringGame.lowerBound_game`, with one shortcut in the
finite check: a part containing a codeword with three agreements is always bad, and all such
parts dominate the single part `(0, 0, 0, 1)`. So the minimal bad parts are `(0, 0, 0, 1)` (when
some codeword has three agreements) together with the minimal bad parts among the parts without
such codewords (`mins0`). This shrinks the enumerated parts by the factor `L₃ + 1`; in the last
column it leaves almost nothing to enumerate.

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameFast

open LeapsInBounds.CoveringCode Finset QaryCoveringGreedy QaryCoveringGame

/-- Parts with no codeword at three agreements. -/
@[expose] public def box0 (L : V) : List V := box (L.1, L.2.1, L.2.2.1, 0)

/-- Minimal bad parts, using the shortcut for codewords with three agreements. -/
@[expose] public def mins0 (G M d : ℕ) (L : V) : List V :=
  (if L.2.2.2 = 0 then [] else [(0, 0, 0, 1)]) ++ (box0 L).filter (isMin G M d 0 L)

@[expose] public def stateOK0 (G M q d : ℕ) (L : V) : Bool := !canFit (mins0 G M d L) q L

/-- The declared states of layer `d` with `b` codewords at one agreement pass the check. -/
@[expose] public def chunk0 (G M q d b : ℕ) : Bool :=
  ((List.range (M + 1)).flatMap fun c => (List.range (M + 1)).map fun e => ((0 : ℕ), b, c, e)).all
    fun L => !decide (L.2.1 + L.2.2.1 + L.2.2.2 ≤ M) ||
      !inG G M d (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2) ||
      stateOK0 G M q d (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2)

@[expose] public def verifyLayer0 (G M q d : ℕ) : Bool :=
  (List.range (M + 1)).all fun b => chunk0 G M q d b

@[expose] public def verify0 (G M q n : ℕ) : Bool :=
  (List.range n).all fun d => verifyLayer0 G M q d

/-- Every bad part below `L` dominates an element of `mins0`. -/
public theorem exists_min0 (G M d : ℕ) (L : V) (v : V) (hvL : vle v L = true)
    (hb : badm G M d 0 L v = true) : ∃ m ∈ mins0 G M d L, vle m v = true := by
  by_cases h3 : v.2.2.2 = 0
  · -- descend inside the parts without codewords at three agreements
    have key : ∀ (s : ℕ) (v : V), v.1 + v.2.1 + v.2.2.1 + v.2.2.2 = s → v.2.2.2 = 0 →
        vle v L = true → badm G M d 0 L v = true → ∃ m ∈ mins0 G M d L, vle m v = true := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro v hs hv3 hvL hb
        by_cases hm : isMin G M d 0 L v = true
        · refine ⟨v, List.mem_append_right _ (List.mem_filter.mpr ⟨mem_box ?_, hm⟩), ?_⟩
          · rw [vle_iff] at hvL ⊢
            simp only
            omega
          · rw [vle_iff]
            omega
        · have hp : ∃ p ∈ preds v, badm G M d 0 L p = true := by
            by_contra hno
            push Not at hno
            apply hm
            simp only [isMin, hb, Bool.true_and, List.all_eq_true, Bool.not_eq_true']
            intro p hp
            simpa using hno p hp
          obtain ⟨p, hpv, hpb⟩ := hp
          obtain ⟨hle, hsum⟩ := mem_preds hpv
          have hpL : vle p L = true := by
            rw [vle_iff] at hle hvL ⊢
            omega
          have hp3 : p.2.2.2 = 0 := by
            rw [vle_iff] at hle
            omega
          obtain ⟨m, hm', hmp⟩ := ih _ (by omega) p rfl hp3 hpL hpb
          refine ⟨m, hm', ?_⟩
          rw [vle_iff] at hmp hle ⊢
          omega
    exact key _ v rfl h3 hvL hb
  · have hL3 : L.2.2.2 ≠ 0 := by
      rw [vle_iff] at hvL
      omega
    refine ⟨(0, 0, 0, 1), ?_, ?_⟩
    · simp [mins0, hL3]
    · rw [vle_iff]
      simp only
      omega

/-- The game, followed through the remaining columns of a real code (fast check). -/
public theorem game_sound0 {q n M G : ℕ} (hver : verify0 G M q n = true)
    (w : Fin M → Fin n → Fin q) (base : Fin M → ℕ) :
    ∀ (t d : ℕ), d + t = n → ∀ x : Fin n → Fin q, (∀ j, base j + agr x (w j) d < 4) →
      inG G M d (lev fun j => base j + agr x (w j) d) = true →
      ∃ x' : Fin n → Fin q, ∀ j, base j + agr x' (w j) n < 4 := by
  intro t
  induction t with
  | zero =>
    intro d hd x hx _
    exact ⟨x, by simpa [← hd] using hx⟩
  | succ t ih =>
    intro d hd x hx hG
    have hdn : d < n := by omega
    set m : Fin M → ℕ := fun j => base j + agr x (w j) d with hmdef
    set col : Fin M → Fin q := fun j => w j ⟨d, hdn⟩ with hcol
    -- the declared state passes the check
    have hok : stateOK0 G M q d (lev m) = true := by
      have hs := lev_sum m hx
      simp only [verify0, verifyLayer0, chunk0, List.all_eq_true, List.mem_range, List.mem_flatMap,
        List.mem_map] at hver
      have := hver d hdn (lev m).2.1 (by omega) (0, (lev m).2.1, (lev m).2.2.1, (lev m).2.2.2)
        ⟨(lev m).2.2.1, by omega, (lev m).2.2.2, by omega, rfl⟩
      have e : (M - (lev m).2.1 - (lev m).2.2.1 - (lev m).2.2.2, (lev m).2.1, (lev m).2.2.1,
          (lev m).2.2.2) = lev m := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> omega
      simp only [e, hG] at this
      simpa [show (lev m).2.1 + (lev m).2.2.1 + (lev m).2.2.2 ≤ M by omega] using this
    -- some class is not bad
    have hgood : ∃ a, bad G M d (lev m) (part m col a) = false := by
      by_contra hall
      push Not at hall
      have hall' : ∀ a, badm G M d 0 (lev m) (part m col a) = true := fun a => by
        have h1 : bad G M d (lev m) (part m col a) = true := by simpa using hall a
        simp [badm, h1]
      have hmin := fun a => exists_min0 G M d (lev m) (part m col a) (part_le m col a) (hall' a)
      choose f hf hfv using hmin
      have hfit : canFit (mins0 G M d (lev m)) q (lev m) = true := by
        have hle : ∀ a, (f a).1 ≤ (part m col a).1 ∧ (f a).2.1 ≤ (part m col a).2.1 ∧
            (f a).2.2.1 ≤ (part m col a).2.2.1 ∧ (f a).2.2.2 ≤ (part m col a).2.2.2 :=
          fun a => (vle_iff _ _).mp (hfv a)
        refine canFit_of _ q f _ hf ?_ ?_ ?_ ?_
        · calc ∑ a, (f a).1 ≤ ∑ a, (part m col a).1 := sum_le_sum fun a _ => (hle a).1
            _ = (lev m).1 := sum_part m col 0
        · calc ∑ a, (f a).2.1 ≤ ∑ a, (part m col a).2.1 := sum_le_sum fun a _ => (hle a).2.1
            _ = (lev m).2.1 := sum_part m col 1
        · calc ∑ a, (f a).2.2.1 ≤ ∑ a, (part m col a).2.2.1 := sum_le_sum fun a _ => (hle a).2.2.1
            _ = (lev m).2.2.1 := sum_part m col 2
        · calc ∑ a, (f a).2.2.2 ≤ ∑ a, (part m col a).2.2.2 := sum_le_sum fun a _ => (hle a).2.2.2
            _ = (lev m).2.2.2 := sum_part m col 3
      simp [stateOK0, hfit] at hok
    obtain ⟨a, ha⟩ := hgood
    simp only [bad, Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at ha
    obtain ⟨h3, hnext⟩ := ha
    obtain ⟨hlt, hlev⟩ := lev_step m hx col a h3
    have hagr : ∀ j, base j + agr (Function.update x ⟨d, hdn⟩ a) (w j) (d + 1) =
        m j + (if a = col j then 1 else 0) := fun j => by
      rw [agr_succ hdn x (w j) a]
      simp only [hmdef, col]
      omega
    refine ih (d + 1) (by omega) (Function.update x ⟨d, hdn⟩ a) (fun j => by rw [hagr]; exact hlt j) ?_
    have : (lev fun j => base j + agr (Function.update x ⟨d, hdn⟩ a) (w j) (d + 1)) =
        lev fun j => m j + (if a = col j then 1 else 0) := by
      simp only [hagr]
    rw [this, hlev]
    exact hnext

/-- If the table passes `verify0` and declares the start `(M, 0, 0, 0)`, then
`K_q(n, n - 4) ≥ M + 1`. -/
public theorem lowerBound_game0 {q n R M G : ℕ} (hR : R + 4 = n) (hq : 0 < q)
    (hver : verify0 G M q n = true) (hstart : inG G M 0 (M, 0, 0, 0) = true) :
    LowerBound q n R (M + 1) := by
  classical
  intro C hC
  by_contra hlt
  have hle : C.card ≤ M := by omega
  let x0 : Fin n → Fin q := fun _ => ⟨0, hq⟩
  obtain ⟨c0, hc0, -⟩ := hC x0
  have hlen : C.toList.length ≤ M := by rw [Finset.length_toList]; exact hle
  let w : Fin M → Fin n → Fin q := fun r => C.toList.getD r.val c0
  have hw : ∀ c ∈ C, ∃ r : Fin M, w r = c := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    exact ⟨⟨i, by omega⟩, by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hci]⟩
  have h0 : (lev fun j => (fun _ => 0) j + agr x0 (w j) 0) = (M, 0, 0, 0) := by
    simp [lev, agr_zero]
  obtain ⟨x, hx⟩ := game_sound0 hver w (fun _ => 0) n 0 (by omega) x0 (fun j => by simp [agr_zero])
    (by rw [h0]; exact hstart)
  obtain ⟨c, hc, hd⟩ := hC x
  obtain ⟨r, rfl⟩ := hw c hc
  have h1 := hx r
  simp only [zero_add] at h1
  have hagr : agr x (w r) n = (univ.filter fun i : Fin n => x i = w r i).card := by
    unfold agr
    congr 1
    ext i
    simp
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = w r i)
  rw [card_univ, Fintype.card_fin] at hsum
  have : hammingDist x (w r) = (univ.filter fun i : Fin n => ¬ x i = w r i).card := rfl
  omega

end LeapsInBounds.Proofs.QaryCoveringGameFast
