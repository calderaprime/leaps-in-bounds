module

public import LeapsInBounds.Proofs.RegularWindowGeneral
public import LeapsInBounds.Proofs.RegularWindowThreeFacts
import Mathlib.Tactic

/-!
# Window certificates for `e = 2d` and `e = 2d + 1`

With `r` and `s` the numbers of vertices on cycles of length `2k - 2` and `2k - 3` (`ThreeFacts`,
proved in `RegularWindowThreeGraph`): `tr (F (k-3) B) = 2 s`, `tr (F (k-2) B) = 2 r + 2 s`,
`0 ≤ tr (F (k-1) B) ≤ e n - (2d - e) r - 2 s`, `∑_{i<k} tr (F i T) ≤ (e² - e)(n + r + s)` and the
same for `R` with `e (e-1)²`. The bound is affine in `(r, s)`, so `budgetThree` takes its largest
value at the corners `(0, 0)`, `(n, 0)`, `(0, n)` of the triangle `r + s ≤ n`.
`false_of_cert3` is the exclusion theorem, given the trace facts.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset Matrix LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

/-- The bound on `∑_{i<k} (c_i1 tr(F i B) + c_i2 tr(F i T) + c_i3 tr(F i R))` for given `r, s`. -/
def phi3 (d k e : ℕ) (n r s : ℤ) (c : Cert) : ℤ :=
  2 * s * c.co (k - 3) 1 + 2 * (r + s) * c.co (k - 2) 1 +
    max 0 (c.co (k - 1) 1) * (e * n - (2 * d - e) * r - 2 * s) +
    imax (fun i => c.co i 2) k * (((e : ℤ) ^ 2 - e) * (n + r + s)) +
    imax (fun i => c.co i 3) k * ((e : ℤ) * ((e : ℤ) - 1) ^ 2 * (n + r + s))

def budgetThree (d k e : ℕ) (n : ℤ) (c : Cert) : ℤ :=
  max (phi3 d k e n 0 0 c) (max (phi3 d k e n n 0 c) (phi3 d k e n 0 n c))

/-- `phi3` is affine in `(r, s)`. -/
lemma phi3_le (d k e : ℕ) (n r s : ℤ) (c : Cert) (r0 : 0 ≤ r) (s0 : 0 ≤ s) (rs : r + s ≤ n) :
    phi3 d k e n r s c ≤ budgetThree d k e n c := by
  set W : ℤ := imax (fun i => c.co i 2) k * ((e : ℤ) ^ 2 - e) +
    imax (fun i => c.co i 3) k * ((e : ℤ) * ((e : ℤ) - 1) ^ 2) with hW
  set a : ℤ := 2 * c.co (k - 2) 1 - max 0 (c.co (k - 1) 1) * (2 * d - e) + W with ha
  set b : ℤ := 2 * c.co (k - 3) 1 + 2 * c.co (k - 2) 1 - max 0 (c.co (k - 1) 1) * 2 + W with hb
  have line : ∀ x y : ℤ, phi3 d k e n x y c = phi3 d k e n 0 0 c + (x * a + y * b) :=
    fun x y => by unfold phi3; rw [ha, hb, hW]; ring
  unfold budgetThree
  rw [line r s, line n 0, line 0 n]
  rcases le_total a b with h | h
  · rcases le_total 0 b with h0 | h0
    · refine le_max_of_le_right (le_max_of_le_right ?_)
      nlinarith [mul_le_mul_of_nonneg_left h r0, mul_le_mul_of_nonneg_right rs h0]
    · refine le_max_of_le_left ?_
      nlinarith [mul_nonpos_of_nonneg_of_nonpos r0 (h.trans h0),
        mul_nonpos_of_nonneg_of_nonpos s0 h0]
  · rcases le_total 0 a with h0 | h0
    · refine le_max_of_le_right (le_max_of_le_left ?_)
      nlinarith [mul_le_mul_of_nonneg_left h s0, mul_le_mul_of_nonneg_right rs h0]
    · refine le_max_of_le_left ?_
      nlinarith [mul_nonpos_of_nonneg_of_nonpos s0 (h.trans h0),
        mul_nonpos_of_nonneg_of_nonpos r0 h0]

lemma budgetThree_spec {r s : ℕ} (h : Reg G d k e) (F : ThreeFacts G d k e r s) (hk : 4 ≤ k)
    (c : Cert) :
    ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
      c.co i 3 * t3 G k e i) ≤ (budgetThree d k e (Fintype.card V) c : ℝ) := by
  set n := Fintype.card V with hn
  have m0 : ∀ i, 0 ≤ t2 G k e i := fun i =>
    tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => T_nonneg h x y
  have r0 : ∀ i, 0 ≤ t3 G k e i := fun i =>
    tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => R_nonneg h F.diag x y
  have p0 : 0 ≤ t1 G k (k - 1) :=
    tr_mul_nonneg (fun x y => walk_nonneg _ x y) fun x y => def_nonneg x y
  have msum := F.sum2
  have rsum := F.sum3
  have p1 := F.tr1_one
  rw [← hn] at msum rsum p1
  have only : ∑ i ∈ range k, (c.co i 1 : ℝ) * t1 G k i =
      c.co (k - 3) 1 * (2 * s) + (c.co (k - 2) 1 * (2 * r + 2 * s) +
        c.co (k - 1) 1 * t1 G k (k - 1)) := by
    have sub : ({k - 3, k - 2, k - 1} : Finset ℕ) ⊆ range k := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_range]; omega
    rw [← sum_subset sub, sum_insert (by simp; omega), sum_pair (by omega), F.tr1_two, F.tr1_three]
    intro i hi hni
    simp only [mem_insert, mem_singleton, not_or] at hni
    rw [mem_range] at hi
    rw [F.tr1 i (by omega), mul_zero]
  rw [sum_add_distrib, sum_add_distrib, only]
  have le2 : ∑ i ∈ range k, (c.co i 2 : ℝ) * t2 G k e i ≤
      (imax (fun i => c.co i 2) k : ℤ) * (((e : ℝ) ^ 2 - e) * (n + r + s)) := by
    calc ∑ i ∈ range k, (c.co i 2 : ℝ) * t2 G k e i
        ≤ ∑ i ∈ range k, ((imax (fun i => c.co i 2) k : ℤ) : ℝ) * t2 G k e i := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (m0 i)
          exact_mod_cast le_imax (fun i => c.co i 2) (mem_range.mp hi)
      _ = (imax (fun i => c.co i 2) k : ℤ) * ∑ i ∈ range k, t2 G k e i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left msum
          (by exact_mod_cast imax_nonneg (fun i => c.co i 2) k)
  have le3 : ∑ i ∈ range k, (c.co i 3 : ℝ) * t3 G k e i ≤
      (imax (fun i => c.co i 3) k : ℤ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * (n + r + s)) := by
    calc ∑ i ∈ range k, (c.co i 3 : ℝ) * t3 G k e i
        ≤ ∑ i ∈ range k, ((imax (fun i => c.co i 3) k : ℤ) : ℝ) * t3 G k e i := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (r0 i)
          exact_mod_cast le_imax (fun i => c.co i 3) (mem_range.mp hi)
      _ = (imax (fun i => c.co i 3) k : ℤ) * ∑ i ∈ range k, t3 G k e i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left rsum
          (by exact_mod_cast imax_nonneg (fun i => c.co i 3) k)
  have le1 : (c.co (k - 1) 1 : ℝ) * t1 G k (k - 1) ≤
      (max 0 (c.co (k - 1) 1) : ℤ) * ((e : ℝ) * n - (2 * d - e) * r - 2 * s) := by
    calc (c.co (k - 1) 1 : ℝ) * t1 G k (k - 1)
        ≤ ((max 0 (c.co (k - 1) 1) : ℤ) : ℝ) * t1 G k (k - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 0 (c.co (k - 1) 1)) p0
      _ ≤ _ := mul_le_mul_of_nonneg_left p1 (by exact_mod_cast le_max_left 0 (c.co (k - 1) 1))
  have phiR : (phi3 d k e n r s c : ℝ) = 2 * s * c.co (k - 3) 1 + 2 * (r + s) * c.co (k - 2) 1 +
      (max 0 (c.co (k - 1) 1) : ℤ) * ((e : ℝ) * n - (2 * d - e) * r - 2 * s) +
      (imax (fun i => c.co i 2) k : ℤ) * (((e : ℝ) ^ 2 - e) * (n + r + s)) +
      (imax (fun i => c.co i 3) k : ℤ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * (n + r + s)) := by
    unfold phi3
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_mul, Int.cast_mul, Int.cast_mul]
    push_cast
    ring
  have le := phi3_le d k e n r s c (by positivity) (by positivity) (by exact_mod_cast F.le)
  have leR : (phi3 d k e n r s c : ℝ) ≤ (budgetThree d k e n c : ℝ) := by exact_mod_cast le
  rw [phiR] at leR
  linarith

/-- Each certificate bounds a weighted count of the eigenvalues in the windows. -/
theorem cert_sum_three {r s : ℕ} (h : Reg G d k e) (F : ThreeFacts G d k e r s) (hk : 4 ≤ k)
    {DW : ℤ} {win : List (ℤ × ℤ)} (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Cert,
        certOK d k e (Fintype.card V) (budgetThree d k e (Fintype.card V) c) DW win c = true →
          ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit :=
  cert_sum h F.diag F.tr0 (budgetThree d k e (Fintype.card V)) (budgetThree_spec h F hk) hw

/-- The range of `e` in which `three_facts` applies. -/
def rangeThree (d k e : ℕ) : Bool := decide (3 ≤ d ∧ 4 ≤ k ∧ e ≤ 2 * d + 1)

def checkCert3 (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert) : Bool :=
  rangeThree d k e &&
    pairOK d k e ((moore d k : ℤ) - e) (budgetThree d k e ((moore d k : ℤ) - e)) DW win c₁ c₂

/-- Exclusion by certificate, given the trace facts. -/
theorem false_of_cert3 (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (hc : checkCert3 d k e DW win c₁ c₂ = true) (h : Reg G d k e)
    (facts : 3 ≤ d → 4 ≤ k → e ≤ 2 * d + 1 → ∃ r s, ThreeFacts G d k e r s) : False := by
  have hn : (moore d k : ℤ) - e = Fintype.card V := by have := h.card; omega
  unfold checkCert3 rangeThree at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hd, hk, he⟩, hc⟩ := hc
  rw [hn] at hc
  obtain ⟨r, s, F⟩ := facts hd hk he
  refine not_pairOK hc fun hw => ?_
  obtain ⟨N, -, H⟩ := cert_sum_three h F hk hw
  exact ⟨N, H⟩

end LeapsInBounds.Proofs.RegularWindow
