module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGame
import Mathlib.Tactic

/-!
# HHS Theorem 9 for radius `n - 4` (one step of the chain)

W. Haas, I. Halupczok and J.-C. Schlage-Puchta (2009, Theorem 9): let `s` be the size of the
smallest symbol class over all columns of a code with `M` words. If `s < m₁`, move that column
first and take the class; the resulting state `(M - s, s, 0, 0)` after one column must be declared
in a table `G₀` checked as in `QaryCoveringGame` (`mm = 0`). Otherwise every class has at least
`m₁` codewords and a table `G₁` checked with `mm = m₁` applies from the start. Either way some word
agrees with every codeword in at most three coordinates, so `K_q(n, n - 4) > M`. The radius
`n - 3` case with `m₁ = 2` is `QaryCoveringGame.lowerBound_game3_two`.

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameChain

open LeapsInBounds.CoveringCode Finset QaryCoveringGreedy QaryCoveringGame

/-! ## Checking a minimum-class-size table with the plain check -/

/-- `canFit` only gets easier when every part of the first list dominates one of the second. -/
public theorem canFit_mono (ms ms' : List V) (h : ∀ m ∈ ms, ∃ m' ∈ ms', vle m' m = true) :
    ∀ (t : ℕ) (rem : V), canFit ms t rem = true → canFit ms' t rem = true
  | 0, _, _ => rfl
  | t + 1, rem, hc => by
    simp only [canFit, List.any_eq_true, Bool.and_eq_true] at hc ⊢
    obtain ⟨m, hm, hle, hrest⟩ := hc
    obtain ⟨m', hm', hle'⟩ := h m hm
    refine ⟨m', hm', ?_, ?_⟩
    · rw [vle_iff] at hle hle' ⊢
      omega
    · have := canFit_mono ms ms' h t (vsub rem m) hrest
      -- a smaller part leaves a larger remainder
      have key : ∀ (t : ℕ) (r r' : V), vle r r' = true → canFit ms' t r = true → canFit ms' t r' = true := by
        intro t
        induction t with
        | zero => intro _ _ _ _; rfl
        | succ t ih =>
          intro r r' hrr hc
          simp only [canFit, List.any_eq_true, Bool.and_eq_true] at hc ⊢
          obtain ⟨x, hx, hxr, hc'⟩ := hc
          refine ⟨x, hx, ?_, ih _ _ ?_ hc'⟩
          · rw [vle_iff] at hxr hrr ⊢
            omega
          · rw [vle_iff] at hrr ⊢
            simp only [vsub]
            omega
      exact key t _ _ (by rw [vle_iff] at hle hle' ⊢; simp only [vsub]; omega) this

/-- A state that passes the plain check passes the check with any minimum class size. -/
public theorem stateOK_of_zero (G M q d mm : ℕ) (L : V) (h : stateOK G M q d 0 L = true) :
    stateOK G M q d mm L = true := by
  simp only [stateOK, Bool.not_eq_true'] at h ⊢
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  have hdom : ∀ m ∈ mins G M d mm L, ∃ m' ∈ mins G M d 0 L, vle m' m = true := by
    intro m hm
    obtain ⟨hbox, hmin⟩ := List.mem_filter.mp hm
    have hb : badm G M d mm L m = true := by
      simp only [isMin, Bool.and_eq_true] at hmin
      exact hmin.1
    have hb0 : badm G M d 0 L m = true := by
      simp only [badm, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      exact ⟨hb.1, Nat.zero_le _⟩
    have hmL : vle m L = true := by
      obtain ⟨a, b, c, e⟩ := m
      simp only [box, List.mem_flatMap, List.mem_range, List.mem_map] at hbox
      obtain ⟨a', ha, b', hb', c', hc', e', he', heq⟩ := hbox
      simp only [Prod.mk.injEq] at heq
      rw [vle_iff]
      simp only
      omega
    exact exists_min G M d 0 L _ m rfl hmL hb0
  rw [canFit_mono _ _ hdom q L hc] at h
  exact absurd h (by decide)

public theorem chunk_of_zero (G M q mm d b : ℕ) (h : chunk G M q 0 d b = true) :
    chunk G M q mm d b = true := by
  simp only [chunk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
  intro L hL
  rcases h L hL with (h1 | h1) | h1
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h1)
  · exact Or.inr (stateOK_of_zero G M q d mm _ h1)

public theorem lowerBound_game_chain {q n R M G₀ G₁ m₁ : ℕ} (hR : R + 4 = n) (hq : 0 < q)
    (hver₀ : verify G₀ M q n 0 = true) (hver₁ : verify G₁ M q n m₁ = true)
    (hstart₁ : inG G₁ M 0 (M, 0, 0, 0) = true)
    (hfirst : ∀ s < m₁, inG G₀ M 1 (M - s, s, 0, 0) = true) :
    LowerBound q n R (M + 1) := by
  classical
  intro C hC
  by_contra hlt
  have hle : C.card ≤ M := by omega
  have hn : 0 < n := by omega
  let x0 : Fin n → Fin q := fun _ => ⟨0, hq⟩
  obtain ⟨c0, hc0, -⟩ := hC x0
  have hlen : C.toList.length ≤ M := by rw [Finset.length_toList]; exact hle
  let w : Fin M → Fin n → Fin q := fun r => C.toList.getD r.val c0
  have hw : ∀ c ∈ C, ∃ r : Fin M, w r = c := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    exact ⟨⟨i, by omega⟩, by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hci]⟩
  -- a word with at most three agreements with every row contradicts the covering
  have finish : ∀ x : Fin n → Fin q, (∀ j, 0 + agr x (w j) n < 4) → False := by
    intro x hx
    obtain ⟨c, hc, hd⟩ := hC x
    obtain ⟨r, rfl⟩ := hw c hc
    have h1 := hx r
    have hagr : agr x (w r) n = (univ.filter fun i : Fin n => x i = w r i).card := by
      unfold agr
      congr 1
      ext i
      simp
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = w r i)
    rw [card_univ, Fintype.card_fin] at hsum
    have : hammingDist x (w r) = (univ.filter fun i : Fin n => ¬ x i = w r i).card := rfl
    omega
  by_cases hbig : ∀ (i : Fin n) (a : Fin q), m₁ ≤ (univ.filter fun j => w j i = a).card
  · have h0 : (lev fun j => (fun _ => 0) j + agr x0 (w j) 0) = (M, 0, 0, 0) := by
      simp [lev, agr_zero]
    obtain ⟨x, hx⟩ := game_sound hver₁ w (fun _ => 0) hbig n 0 (by omega) x0
      (fun j => by simp [agr_zero]) (by rw [h0]; exact hstart₁)
    exact finish x hx
  · push Not at hbig
    obtain ⟨i0, a0, hsmall⟩ := hbig
    let z : Fin n := ⟨0, hn⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap z i0
    let w' : Fin M → Fin n → Fin q := fun j i => w j (σ i)
    let x1 : Fin n → Fin q := fun _ => a0
    have hagr1 : ∀ j, 0 + agr x1 (w' j) 1 = 0 + (if a0 = w j i0 then 1 else 0) := by
      intro j
      have hx1 : Function.update x1 z a0 = x1 := by
        funext i
        simp [x1, Function.update_apply]
      have := agr_succ hn x1 (w' j) a0
      rw [hx1, agr_zero] at this
      have hw0 : w' j z = w j i0 := by simp [w', σ, z]
      rw [this, hw0]
      simp
    set s := (univ.filter fun j => w j i0 = a0).card with hs
    have hlev1 : (lev fun j => (fun _ => 0) j + agr x1 (w' j) 1) = (M - s, s, 0, 0) := by
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
        (fun j => w j i0 = a0)
      rw [card_univ, Fintype.card_fin] at hsplit
      simp only [lev, hagr1]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp only
        have : (univ.filter fun j : Fin M => 0 + (if a0 = w j i0 then 1 else 0) = 0) =
            univ.filter fun j => ¬ w j i0 = a0 := by
          ext j
          by_cases h : a0 = w j i0 <;> simp [h, eq_comm]
        rw [this]
        omega
      · simp only
        have : (univ.filter fun j : Fin M => 0 + (if a0 = w j i0 then 1 else 0) = 1) =
            univ.filter fun j => w j i0 = a0 := by
          ext j
          by_cases h : a0 = w j i0 <;> simp [h, eq_comm]
        rw [this]
      · simp only
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j _
        split_ifs <;> omega
      · simp only
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j _
        split_ifs <;> omega
    have hstart1 : inG G₀ M 1 (lev fun j => (fun _ => 0) j + agr x1 (w' j) 1) = true := by
      rw [hlev1]
      exact hfirst s hsmall
    obtain ⟨x', hx'⟩ := game_sound hver₀ w' (fun _ => 0) (fun _ _ => Nat.zero_le _) (n - 1) 1
      (by omega) x1 (fun j => by rw [hagr1]; split_ifs <;> omega) hstart1
    apply finish fun i => x' (σ i)
    intro j
    have h := hx' j
    have heq : agr (fun i => x' (σ i)) (w j) n = agr x' (w' j) n := by
      unfold agr
      refine (Finset.card_equiv σ fun i => ?_).symm
      simp only [mem_filter, mem_univ, true_and, w', σ, Equiv.swap_apply_self, Fin.is_lt]
    rw [heq]
    exact h

end LeapsInBounds.Proofs.QaryCoveringGameChain
