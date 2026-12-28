module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGameFast
import Mathlib.Tactic

/-!
# The last column of the fast game check

In the last column every next state is declared, so the minimal bad parts reduce to `(0, 0, 0, 1)`
and a declared state only needs fewer than `q` codewords with three agreements (`lastOK`,
`verifyLayer0_last`): no enumeration of parts.

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGameFastLast

open LeapsInBounds.CoveringCode Finset QaryCoveringGame QaryCoveringGameFast

/-! ## The last column -/

/-- Last column: every legal state is declared after all `n` columns, and every state declared
after `n - 1` columns has fewer than `q` codewords with three agreements. -/
@[expose] public def lastOK (G M q n : ℕ) : Bool :=
  (box (0, M, M, M)).all fun L => !decide (L.2.1 + L.2.2.1 + L.2.2.2 ≤ M) ||
    (inG G M n (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2) &&
      (!inG G M (n - 1) (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2) ||
        decide (L.2.2.2 < q)))

theorem canFit_e3 : ∀ (t : ℕ) (rem : V),
    canFit (([] : List V) ++ []) t rem = true → t = 0 := by
  intro t rem h
  cases t with
  | zero => rfl
  | succ t => simp [canFit] at h

theorem canFit_e3' : ∀ (t : ℕ) (rem : V),
    canFit ([(0, 0, 0, 1)] ++ []) t rem = true → t ≤ rem.2.2.2 := by
  intro t
  induction t with
  | zero => intro _ _; exact Nat.zero_le _
  | succ t ih =>
    intro rem h
    simp only [canFit, List.append_nil, List.any_cons, List.any_nil, Bool.or_false,
      Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have := ih _ (by simpa using h2)
    rw [vle_iff] at h1
    simp only [vsub] at this
    simp only at h1 this
    omega

/-- In the last column the check reduces to `lastOK`. -/
public theorem verifyLayer0_last {G M q n : ℕ} (hn : 1 ≤ n) (h : lastOK G M q n = true) :
    verifyLayer0 G M q (n - 1) = true := by
  have hall : ∀ L ∈ box (0, M, M, M), L.2.1 + L.2.2.1 + L.2.2.2 ≤ M →
      inG G M n (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2) = true ∧
      (inG G M (n - 1) (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2) = true →
        L.2.2.2 < q) := by
    intro L hL hs
    have := List.all_eq_true.mp h L hL
    simp only [hs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at this
    refine ⟨this.1, fun hG => ?_⟩
    rcases this.2 with h' | h'
    · rw [hG] at h'; exact absurd h' (by decide)
    · exact h'
  -- every legal state lies in `box (0, M, M, M)` after forgetting its first component
  have inbox : ∀ x1 x2 x3 : ℕ, x1 + x2 + x3 ≤ M → ((0 : ℕ), x1, x2, x3) ∈ box (0, M, M, M) := by
    intro x1 x2 x3 hx
    exact mem_box (by rw [vle_iff]; simp only; omega)
  unfold verifyLayer0 chunk0
  simp only [List.all_eq_true, List.mem_range, List.mem_flatMap, List.mem_map]
  intro b hb L hL
  obtain ⟨c, hc, e, he, rfl⟩ := hL
  by_cases hs : b + c + e ≤ M
  · by_cases hG : inG G M (n - 1) (M - b - c - e, b, c, e) = true
    · have hq : e < q := (hall _ (inbox b c e hs) hs).2 hG
      -- no minimal bad part without codewords at three agreements
      have hempty : (box0 (M - b - c - e, b, c, e)).filter
          (isMin G M (n - 1) 0 (M - b - c - e, b, c, e)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv hmin
        simp only [box0, box, List.mem_flatMap, List.mem_range, List.mem_map] at hv
        obtain ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, rfl⟩ := hv
        have hbad : bad G M (n - 1) (M - b - c - e, b, c, e) (a1, a2, a3, a4) = true := by
          simp only [isMin, badm, Bool.and_eq_true] at hmin
          exact hmin.1.1
        have ha4' : a4 = 0 := by omega
        subst ha4'
        have n1 : n - 1 + 1 = n := by omega
        simp only [bad, bne_self_eq_false, Bool.false_or, Bool.not_eq_true', n1, next] at hbad
        have hnext := (hall _ (inbox (b - a2 + a1) (c - a3 + a2) (e - 0 + a3) (by omega)) (by simp only; omega)).1
        have e1 : (M - (b - a2 + a1) - (c - a3 + a2) - (e - 0 + a3), b - a2 + a1, c - a3 + a2, e - 0 + a3) =
            (M - b - c - e - a1, b - a2 + a1, c - a3 + a2, e - 0 + a3) := by
          refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))
          simp only
          omega
        simp only at hnext
        rw [e1] at hnext
        rw [hnext] at hbad
        exact absurd hbad (by decide)
      have hok : stateOK0 G M q (n - 1) (M - b - c - e, b, c, e) = true := by
        unfold stateOK0 mins0
        rw [hempty]
        show (!canFit ((if e = 0 then [] else [(0, 0, 0, 1)]) ++ []) q (M - b - c - e, b, c, e)) = true
        split_ifs with h3
        · cases hq' : canFit (([] : List V) ++ []) q (M - b - c - e, b, c, e)
          · rfl
          · have := canFit_e3 q _ hq'
            omega
        · cases hq' : canFit ([(0, 0, 0, 1)] ++ []) q (M - b - c - e, b, c, e)
          · rfl
          · have := canFit_e3' q _ hq'
            simp only at this
            omega
      simp [hok]
    · simp [hG]
  · simp [hs]

end LeapsInBounds.Proofs.QaryCoveringGameFastLast
