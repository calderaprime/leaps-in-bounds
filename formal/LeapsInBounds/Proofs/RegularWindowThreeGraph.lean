module

public import LeapsInBounds.Proofs.RegularWindowThree
public import LeapsInBounds.Proofs.RegularWindowThreeRows
public import LeapsInBounds.Proofs.RegularWindowTwo
import Mathlib.Tactic

/-!
# Regular graphs of defect at most `2d + 1`: the trace facts and exclusion by certificate

`three_facts`: a connected `d`-regular graph (`d ≥ 3`) of diameter at most `k ≥ 4` with
`M(d, k) - e` vertices, `e ≤ 2d + 1`, satisfies `ThreeFacts G d k e r s` for some `r`, `s`. This
sums the statements of `RegularWindowThreeRows` over the rows. `no_reg_of_cert3` is the exclusion
theorem.

If the graph has no cycle of length `2k - 3`, in the form `LongPairs G (2k - 2)`, then `s = 0`, and
the certificates for `e < 2d` (`budgetTwo`) are valid: `no_reg_of_cert2_long`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e i : ℕ}

namespace Three

variable (h : Reg G d (i + 4) e) (hd : 3 ≤ d) (he : e ≤ 2 * d + 1)
include h hd he

/-- `∑_{j < k} tr (F j M) ≤ c (n + r + s)` for a symmetric `M ≥ 0` with row sums `c`. -/
lemma sum_trace_le (M : Matrix V V ℝ) (nn : ∀ x y, 0 ≤ M x y) (sym : ∀ x y, M y x = M x y)
    {c : ℝ} (row : ∀ x, ∑ y, M x y = c) :
    ∑ j ∈ range (i + 4), (walkMat G ℝ j * M).trace ≤
      c * (Fintype.card V + (∑ x, ant G (i + 4) x : ℕ) + (∑ x, twin G i x : ℕ)) := by
  simp only [tr_mul_eq]
  rw [sum_comm]
  have one : ∀ x, ∑ j ∈ range (i + 4), ∑ y, walkMat G ℝ j x y * M y x ≤
      c * (1 + (ant G (i + 4) x : ℝ) + (twin G i x : ℝ)) := by
    intro x
    rw [sum_comm]
    -- an indicator with sum `0`, or at most `1` everywhere
    have part : ∀ (q : V → ℕ) (t : ℕ), (∀ y, q y ≤ 1) → (t = 0 → ∑ y, q y = 0) → t ≤ 1 →
        ∑ y, (q y : ℝ) * M x y ≤ c * t := by
      intro q t q1 q0 t1
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · have z := sum_eq_zero_iff.mp (q0 rfl)
        rw [Nat.cast_zero, mul_zero]
        exact le_of_eq (sum_eq_zero fun y hy => by rw [z y hy, Nat.cast_zero, zero_mul])
      · rw [Nat.cast_one, mul_one, ← row x]
        refine sum_le_sum fun y _ => mul_le_of_le_one_left (nn x y) ?_
        exact_mod_cast q1 y
    obtain ⟨t1, t2⟩ := types h hd he x
    have pA := part (qA G i x) (ant G (i + 4) x) (fun y => by unfold qA; split_ifs <;> omega)
      (fun z => by rw [← ant_eq, z]) (by omega)
    have pB := part (qB G i x) (twin G i x) (fun y => by unfold qB; split_ifs <;> omega)
      (fun z => by rw [t1, z]) (by omega)
    have point : ∀ y, ∑ j ∈ range (i + 4), walkMat G ℝ j x y * M y x ≤
        M x y + (qA G i x y : ℝ) * M x y + (qB G i x y : ℝ) * M x y := by
      intro y
      rw [← sum_mul, sym x y]
      simp only [walkMat, Matrix.of_apply]
      rw [← Nat.cast_sum]
      have : ((∑ j ∈ range (i + 4), walkNum G j x y : ℕ) : ℝ) ≤
          1 + (qA G i x y : ℝ) + (qB G i x y : ℝ) := by exact_mod_cast low_le h hd he x y
      have := mul_le_mul_of_nonneg_right this (nn x y)
      linarith
    refine (sum_le_sum fun y _ => point y).trans ?_
    rw [sum_add_distrib, sum_add_distrib, row x]
    linarith
  refine (sum_le_sum fun x _ => one x).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Nat.cast_sum, Nat.cast_sum]

theorem facts :
    ThreeFacts G d (i + 4) e (∑ x, ant G (i + 4) x) (∑ x, twin G i x) := by
  have diag : ∀ x, defect G (i + 4) x x = 0 := fun x =>
    defect_low h hd he (j := 0) (by omega) (by rw [walkNum_zero]; simp)
  refine ⟨?_, diag, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sum_le_sum fun x (_ : x ∈ univ) => (types h hd he x).2
    rw [sum_add_distrib] at this
    simpa using this
  · simp only [t0, Matrix.trace, Matrix.diag, walkMat, Matrix.of_apply]
    split_ifs with h0
    · subst h0; simp [walkNum_zero]
    · exact sum_eq_zero fun x _ => by
        rw [(long h hd he).walkNum_self (by omega) (by omega), Nat.cast_zero]
  · rw [t1_eq, Nat.cast_eq_zero]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    rcases Nat.eq_zero_or_pos (walkNum G j x y) with c | c
    · rw [c, zero_mul]
    · rw [defect_low h hd he (by omega) c, mul_zero]
  · rw [show i + 4 - 3 = i + 1 by omega, t1_eq, sum_congr rfl fun x _ => row_three h hd he x,
      ← mul_sum]
    push_cast; ring
  · rw [show i + 4 - 2 = i + 2 by omega, t1_eq, sum_congr rfl fun x _ => row_two h hd he x,
      sum_add_distrib, ← mul_sum, ← mul_sum]
    push_cast; ring
  · have key := sum_le_sum fun x (_ : x ∈ univ) => row_one h hd he x
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
      ← mul_sum, ← mul_sum, ← mul_sum] at key
    have key' : ((∑ x, ∑ y, walkNum G (i + 3) x y * defect G (i + 4) x y : ℕ) : ℝ) +
        2 * d * ((∑ x, ant G (i + 4) x : ℕ) : ℝ) + 2 * ((∑ x, twin G i x : ℕ) : ℝ) ≤
          Fintype.card V * e + e * ((∑ x, ant G (i + 4) x : ℕ) : ℝ) := by exact_mod_cast key
    rw [show i + 4 - 1 = i + 3 by omega, t1_eq]
    linarith
  · exact sum_trace_le h hd he _ (T_nonneg h) T_symm (T_row h)
  · exact sum_trace_le h hd he _ (R_nonneg h diag) R_symm (R_row h)

end Three

/-- **The trace facts for `e ≤ 2d + 1`**, `d ≥ 3`, `k ≥ 4`. -/
theorem three_facts (h : Reg G d k e) (hd : 3 ≤ d) (hk : 4 ≤ k) (he : e ≤ 2 * d + 1) :
    ∃ r s, ThreeFacts G d k e r s := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 4 := ⟨k - 4, by omega⟩
  exact ⟨_, _, Three.facts h hd he⟩

/-- **Exclusion by certificate**, `e ≤ 2d + 1`. -/
theorem no_reg_of_cert3 (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (hc : checkCert3 d k e DW win c₁ c₂ = true) : ¬ Reg G d k e :=
  fun h => false_of_cert3 DW win c₁ c₂ hc h (three_facts h)

/-! ### Graphs without a cycle of length `2k - 3` -/

/-- Without vertices on cycles of length `2k - 3` the facts are those for `e < 2d`. -/
lemma ThreeFacts.toTwo {r : ℕ} (hk : 4 ≤ k) (F : ThreeFacts G d k e r 0) : TwoFacts G d k e r := by
  refine ⟨by simpa using F.le, F.diag, F.tr0, fun i hi => ?_, by simpa using F.tr1_two,
    by simpa using F.tr1_one, by simpa using F.sum2, by simpa using F.sum3⟩
  rcases (show i + 4 ≤ k ∨ i = k - 3 by omega) with c | rfl
  · exact F.tr1 i c
  · simpa using F.tr1_three

/-- If two different walks with the same ends have total length at least `2k - 2`, the trace facts
of the case `e < 2d` hold up to `e = 2d + 1`. -/
theorem two_facts_of_long (h : Reg G d k e) (hd : 3 ≤ d) (hk : 4 ≤ k) (he : e ≤ 2 * d + 1)
    (P : LongPairs G (2 * k - 2)) : ∃ r, TwoFacts G d k e r := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 4 := ⟨k - 4, by omega⟩
  have F := Three.facts h hd he
  have z : ∑ x, twin G i x = 0 := sum_eq_zero fun x _ => by
    have : ∑ y, qB G i x y = 0 := sum_eq_zero fun y _ => by
      unfold qB; rw [ite_eq_right]; rintro ⟨a, b⟩
      have := P.le_add a b (by omega)
      omega
    unfold twin; omega
  rw [z] at F
  exact ⟨_, F.toTwo hk⟩

def checkCert2L (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert) : Bool :=
  rangeThree d k e &&
    pairOK d k e ((moore d k : ℤ) - e) (budgetTwo d k e ((moore d k : ℤ) - e)) DW win c₁ c₂

/-- **Exclusion by certificate** without cycles of length `2k - 3`, `e ≤ 2d + 1`. -/
theorem no_reg_of_cert2_long (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (hc : checkCert2L d k e DW win c₁ c₂ = true) (h : Reg G d k e) :
    ¬ LongPairs G (2 * k - 2) := by
  intro P
  have hn : (moore d k : ℤ) - e = Fintype.card V := by have := h.card; omega
  unfold checkCert2L rangeThree at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hd, hk, he⟩, hc⟩ := hc
  rw [hn] at hc
  obtain ⟨r, F⟩ := two_facts_of_long h hd hk he P
  refine not_pairOK hc fun hw => ?_
  obtain ⟨N, -, H⟩ := cert_sum_two h F hk hw
  exact ⟨N, H⟩

end LeapsInBounds.Proofs.RegularWindow
