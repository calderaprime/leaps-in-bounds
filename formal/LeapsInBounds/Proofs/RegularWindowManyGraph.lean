module

public import LeapsInBounds.Proofs.RegularWindowMany
public import LeapsInBounds.Proofs.RegularWindowManyRows2
public import LeapsInBounds.Proofs.RegularWindowManyGirth
import Mathlib.Tactic

/-!
# Regular graphs of girth at least `2k - 3`: the trace facts and exclusion of a range of defects

`many_facts`: a connected `d`-regular graph (`d ≥ 2`) of diameter at most `k ≥ 4` with
`M(d, k) - e` vertices in which two different non-backtracking walks with the same ends have total
length at least `2k - 3` (`LongPairs G (2k - 3)`) satisfies `ManyFacts`, for every `e`. This sums the
statements of `RegularWindowManyRows` and `RegularWindowManyRows2` over the rows.

`no_reg_of_pos_bounds_long` is the exclusion theorem for a range of defects, given the girth, and
`no_reg_of_pos_bounds` the one for defects up to `hi ≤ d²` (`girthOK`, `RegularWindowManyGirth`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e i : ℕ}

lemma capP_cast (d e al be : ℕ) :
    ((e + (al + be) * mb d e al be : ℕ) : ℤ) = capP d e al be := by
  unfold capP
  push_cast
  ring

lemma t1_eq_walk (j : ℕ) :
    t1 G k j = ((∑ x, ∑ y, walkNum G j x y * defect G k x y : ℕ) : ℝ) := by
  rw [t1, tr_mul_eq]
  push_cast
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [def_symm y x]
  rfl

namespace Many

variable (h : Reg G d (i + 4) e) (P : LongPairs G (2 * i + 5))
include h P

theorem facts (hd : 2 ≤ d) :
    ManyFacts G d (i + 4) e (alOf G i) (beOf G i) (p2Of G i) := by
  have diag : ∀ x, defect G (i + 4) x x = 0 := fun x =>
    defect_low h P (j := 0) (by omega) (by rw [walkNum_zero]; simp)
  have e2 : ∀ x, ∑ y, walkNum G (i + 2) x y * defect G (i + 4) x y = p2Of G i x := fun x => rfl
  refine ⟨diag, fun j hj => ?_, fun j hj => ?_, cost h P, p2_ge h P, p2_le_half h P,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t0, Matrix.trace, Matrix.diag, walkMat, Matrix.of_apply]
    split_ifs with h0
    · subst h0; simp [walkNum_zero]
    · exact sum_eq_zero fun x _ => by
        rw [P.walkNum_self (by omega) (by omega), Nat.cast_zero]
  · rw [t1_eq_walk, Nat.cast_eq_zero]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    rcases Nat.eq_zero_or_pos (walkNum G j x y) with c | c
    · rw [c, zero_mul]
    · rw [defect_low h P (by omega) c, mul_zero]
  · rw [show i + 4 - 3 = i + 1 by omega, t1_eq_walk, sum_congr rfl fun x _ => row_three h P x,
      ← Nat.cast_sum, Int.cast_natCast]
  · rw [show i + 4 - 2 = i + 2 by omega, t1_eq_walk, sum_congr rfl fun x _ => e2 x,
      ← Nat.cast_sum, Int.cast_natCast]
  · rw [show i + 4 - 1 = i + 3 by omega, t1_eq_walk]
    have key := sum_le_sum fun x (_ : x ∈ univ) => row_one h P hd x
    have e1 : (∑ x, capP d e (alOf G i x) (beOf G i x) : ℤ) = ((∑ x, (e + (alOf G i x +
        beOf G i x) * mb d e (alOf G i x) (beOf G i x)) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun x _ => (capP_cast d e _ _).symm
    rw [e1, Int.cast_natCast]
    exact_mod_cast key
  · simp only [t2, tr_mul_eq]
    rw [sum_comm]
    refine (sum_le_sum fun x _ => row_T h P hd x).trans (le_of_eq ?_)
    rw [Int.cast_sum]
  · simp only [t3, tr_mul_eq]
    rw [sum_comm]
    refine (sum_le_sum fun x _ =>
      row_trace_le h P _ (R_nonneg h diag) R_symm (R_row h) x).trans (le_of_eq ?_)
    rw [Int.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold capR
    push_cast
    ring

end Many

/-- **The trace facts for every defect**, given `d ≥ 2`, `k ≥ 4` and the girth. -/
theorem many_facts (h : Reg G d k e) (hd : 2 ≤ d) (hk : 4 ≤ k) (P : LongPairs G (2 * k - 3)) :
    ∃ al be p2, ManyFacts G d k e al be p2 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 4 := ⟨k - 4, by omega⟩
  rw [show 2 * (i + 4) - 3 = 2 * i + 5 by omega] at P
  exact ⟨_, _, _, Many.facts h P hd⟩

/-- **Exclusion of a range of defects by one pair of certificates**, for graphs in which two
different non-backtracking walks with the same ends have total length at least `2k - 3`. -/
theorem no_reg_of_pos_bounds_long {e₀ lo step cnt j : ℕ} (DW : ℤ) (win : List (ℤ × ℤ))
    (c₁ c₂ : Cert) (hc : checkPos d k e₀ DW win c₁ c₂ = true)
    (hb : checkBounds d k e₀ lo step cnt DW win c₁ c₂ = true) (hd : 2 ≤ d) (hj : j < cnt)
    (he : e = lo + step * j) (h : Reg G d k e) : ¬ LongPairs G (2 * k - 3) :=
  fun P => false_of_pos_bounds DW win c₁ c₂ hc hb hj he h fun _ hk => many_facts h hd hk P

/-- The conditions under which all defects up to `hi` force the girth `2k - 3`
(`Reg.longPairs_sq`). -/
def girthOK (d k hi : ℕ) : Bool :=
  decide (2 ≤ d ∧ 4 ≤ k ∧ hi ≤ d ^ 2 ∧ hi * (moore d 2 + 1) < moore d k)

/-- **Exclusion of a range of defects by one pair of certificates**: the defects
`e = lo + step * j`, `j < cnt`, up to `hi ≤ d²`. -/
theorem no_reg_of_pos_bounds {e₀ lo step cnt j hi : ℕ} (DW : ℤ) (win : List (ℤ × ℤ))
    (c₁ c₂ : Cert) (hc : checkPos d k e₀ DW win c₁ c₂ = true)
    (hb : checkBounds d k e₀ lo step cnt DW win c₁ c₂ = true) (hg : girthOK d k hi = true)
    (hj : j < cnt) (he : e = lo + step * j) (hhi : e ≤ hi) : ¬ Reg G d k e := by
  intro h
  unfold girthOK at hg
  rw [decide_eq_true_eq] at hg
  obtain ⟨hd, hk, hsq, hnum⟩ := hg
  have hnum' : e * (moore d 2 + 1) < moore d k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hhi) hnum
  exact no_reg_of_pos_bounds_long DW win c₁ c₂ hc hb hd hj he h
    (h.longPairs_sq hd hk (hhi.trans hsq) hnum')

end LeapsInBounds.Proofs.RegularWindow
