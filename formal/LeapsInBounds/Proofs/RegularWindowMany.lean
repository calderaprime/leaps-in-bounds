module

public import LeapsInBounds.Proofs.RegularWindowFast
public import LeapsInBounds.Proofs.RegularWindowManyFacts
import Mathlib.Tactic

/-!
# Window certificates for every defect, given girth at least `2k - 3`; one certificate for a range

With the row types `(al, be)` of `ManyFacts` the graph-dependent part of the bound of a certificate
is at most `n` times the largest value of `bracket` over the types with `d (al + be) + be ≤ e` and
the two ends of the interval of `p2` (`rowMax`, `budgetMany`, `budgetMany_spec`).

**Range form.** A certificate made for the defect `e₀` is a polynomial `C ≥ D w_s` on windows that
are also windows for every `e ≤ e₀`. In terms of `e` the same polynomial has the coefficients of
`shiftCert (e - e₀)` (`peval_shift`). So the positivity is tested once (`checkPos`), and for each `e`
of a list `lo, lo + step, …` only the windows' ends and the two bounds (`checkBounds`, `boundPair`:
the limits of the pair are computed from the first bound). `false_of_pos_bounds` is the exclusion
theorem, given the trace facts.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset Matrix LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

/-! ### The budget -/

/-- The bound on the part of a row of type `(al, be)` with `∑_y F (k-2) x y * B x y = p2`. -/
def bracket (d k e : ℕ) (c : Cert) (al be p2 : ℕ) : ℤ :=
  c.co (k - 3) 1 * al + c.co (k - 2) 1 * p2 + max 0 (c.co (k - 1) 1) * capP d e al be +
    imax (fun i => c.co i 2) k * capM d e al be + imax (fun i => c.co i 3) k * capR e al be

/-- The largest value of `bracket` over the types and the two ends of the range of `p2`. -/
def rowMax (d k e : ℕ) (c : Cert) : ℤ :=
  imax (fun al => imax (fun be => if d * (al + be) + be ≤ e then
    max (bracket d k e c al be (al + 2 * be)) (bracket d k e c al be (al ^ 2 / 2 + be ^ 2 + be))
      else 0) (e / (d + 1) + 1)) (e / d + 1)

def budgetMany (d k e : ℕ) (n : ℤ) (c : Cert) : ℤ := n * rowMax d k e c

lemma bracket_le (hd : 0 < d) (c : Cert) {al be p2 : ℕ} (cost : d * (al + be) + be ≤ e)
    (lo : al + 2 * be ≤ p2) (hi : p2 ≤ al ^ 2 / 2 + be ^ 2 + be) :
    bracket d k e c al be p2 ≤ rowMax d k e c := by
  have hbe : be < e / (d + 1) + 1 := by
    have : be ≤ e / (d + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  have hal : al < e / d + 1 := by
    have : al ≤ e / d := (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
    omega
  have h1 : bracket d k e c al be p2 ≤
      max (bracket d k e c al be (al + 2 * be)) (bracket d k e c al be (al ^ 2 / 2 + be ^ 2 + be)) := by
    unfold bracket
    rcases le_total 0 (c.co (k - 2) 1) with s | s
    · refine le_max_of_le_right ?_
      have : c.co (k - 2) 1 * (p2 : ℤ) ≤ c.co (k - 2) 1 * ((al ^ 2 / 2 + be ^ 2 + be : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hi) s
      linarith
    · refine le_max_of_le_left ?_
      have : c.co (k - 2) 1 * (p2 : ℤ) ≤ c.co (k - 2) 1 * ((al + 2 * be : ℕ) : ℤ) :=
        mul_le_mul_of_nonpos_left (by exact_mod_cast lo) s
      linarith
  have h2 := le_imax (fun be => if d * (al + be) + be ≤ e then
    max (bracket d k e c al be (al + 2 * be)) (bracket d k e c al be (al ^ 2 / 2 + be ^ 2 + be))
      else 0) hbe
  have h3 := le_imax (fun al => imax (fun be => if d * (al + be) + be ≤ e then
    max (bracket d k e c al be (al + 2 * be)) (bracket d k e c al be (al ^ 2 / 2 + be ^ 2 + be))
      else 0) (e / (d + 1) + 1)) hal
  simp only [if_true, cost] at h2
  exact h1.trans (h2.trans h3)

lemma budgetMany_spec {al be p2 : V → ℕ} (h : Reg G d k e) (F : ManyFacts G d k e al be p2)
    (hd : 0 < d) (hk : 4 ≤ k) (c : Cert) :
    ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
      c.co i 3 * t3 G k e i) ≤ (budgetMany d k e (Fintype.card V) c : ℝ) := by
  have m0 : ∀ i, 0 ≤ t2 G k e i := fun i =>
    tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => T_nonneg h x y
  have r0 : ∀ i, 0 ≤ t3 G k e i := fun i =>
    tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => R_nonneg h F.diag x y
  have p0 : 0 ≤ t1 G k (k - 1) :=
    tr_mul_nonneg (fun x y => walk_nonneg _ x y) fun x y => def_nonneg x y
  have only : ∑ i ∈ range k, (c.co i 1 : ℝ) * t1 G k i =
      c.co (k - 3) 1 * t1 G k (k - 3) + (c.co (k - 2) 1 * t1 G k (k - 2) +
        c.co (k - 1) 1 * t1 G k (k - 1)) := by
    have sub : ({k - 3, k - 2, k - 1} : Finset ℕ) ⊆ range k := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_range]; omega
    rw [← sum_subset sub, sum_insert (by simp; omega), sum_pair (by omega)]
    intro i hi hni
    simp only [mem_insert, mem_singleton, not_or] at hni
    rw [mem_range] at hi
    rw [F.tr1 i (by omega), mul_zero]
  rw [sum_add_distrib, sum_add_distrib, only]
  have le2 : ∑ i ∈ range k, (c.co i 2 : ℝ) * t2 G k e i ≤
      (imax (fun i => c.co i 2) k : ℤ) * ((∑ x, capM d e (al x) (be x) : ℤ) : ℝ) := by
    calc ∑ i ∈ range k, (c.co i 2 : ℝ) * t2 G k e i
        ≤ ∑ i ∈ range k, ((imax (fun i => c.co i 2) k : ℤ) : ℝ) * t2 G k e i := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (m0 i)
          exact_mod_cast le_imax (fun i => c.co i 2) (mem_range.mp hi)
      _ = (imax (fun i => c.co i 2) k : ℤ) * ∑ i ∈ range k, t2 G k e i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left F.sum2
          (by exact_mod_cast imax_nonneg (fun i => c.co i 2) k)
  have le3 : ∑ i ∈ range k, (c.co i 3 : ℝ) * t3 G k e i ≤
      (imax (fun i => c.co i 3) k : ℤ) * ((∑ x, capR e (al x) (be x) : ℤ) : ℝ) := by
    calc ∑ i ∈ range k, (c.co i 3 : ℝ) * t3 G k e i
        ≤ ∑ i ∈ range k, ((imax (fun i => c.co i 3) k : ℤ) : ℝ) * t3 G k e i := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (r0 i)
          exact_mod_cast le_imax (fun i => c.co i 3) (mem_range.mp hi)
      _ = (imax (fun i => c.co i 3) k : ℤ) * ∑ i ∈ range k, t3 G k e i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left F.sum3
          (by exact_mod_cast imax_nonneg (fun i => c.co i 3) k)
  have le1 : (c.co (k - 1) 1 : ℝ) * t1 G k (k - 1) ≤
      (max 0 (c.co (k - 1) 1) : ℤ) * ((∑ x, capP d e (al x) (be x) : ℤ) : ℝ) := by
    calc (c.co (k - 1) 1 : ℝ) * t1 G k (k - 1)
        ≤ ((max 0 (c.co (k - 1) 1) : ℤ) : ℝ) * t1 G k (k - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 0 (c.co (k - 1) 1)) p0
      _ ≤ _ := mul_le_mul_of_nonneg_left F.tr1_one
          (by exact_mod_cast le_max_left 0 (c.co (k - 1) 1))
  -- the sum of the brackets of the rows
  have tot : ∑ x, bracket d k e c (al x) (be x) (p2 x) =
      c.co (k - 3) 1 * ∑ x, (al x : ℤ) + c.co (k - 2) 1 * ∑ x, (p2 x : ℤ) +
        max 0 (c.co (k - 1) 1) * ∑ x, capP d e (al x) (be x) +
        imax (fun i => c.co i 2) k * ∑ x, capM d e (al x) (be x) +
        imax (fun i => c.co i 3) k * ∑ x, capR e (al x) (be x) := by
    simp only [bracket, sum_add_distrib, mul_sum]
  have le : ∑ x, bracket d k e c (al x) (be x) (p2 x) ≤ budgetMany d k e (Fintype.card V) c := by
    have := sum_le_sum fun x (_ : x ∈ univ) =>
      bracket_le (k := k) hd c (F.cost x) (F.p2_ge x) (F.p2_le x)
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    exact this
  have leR : ((∑ x, bracket d k e c (al x) (be x) (p2 x) : ℤ) : ℝ) ≤
      (budgetMany d k e (Fintype.card V) c : ℝ) := by exact_mod_cast le
  rw [tot] at leR
  rw [F.tr1_three, F.tr1_two]
  push_cast at leR le1 le2 le3 ⊢
  linarith

/-! ### One certificate for a range of defects -/

/-- The coefficients, in terms of `E_j(e₀ + t)`, of a polynomial given in terms of `E_j(e₀)`. -/
def shiftCert (t : ℤ) (c : Cert) : Cert :=
  ⟨c.D, c.w, c.c.map fun r => [r.getD 0 0 + t * r.getD 2 0, r.getD 1 0 + 2 * t * r.getD 3 0,
    r.getD 2 0, r.getD 3 0], c.limit⟩

lemma shift_co (t : ℤ) (c : Cert) (i : ℕ) :
    (shiftCert t c).co i 0 = c.co i 0 + t * c.co i 2 ∧
    (shiftCert t c).co i 1 = c.co i 1 + 2 * t * c.co i 3 ∧
    (shiftCert t c).co i 2 = c.co i 2 ∧ (shiftCert t c).co i 3 = c.co i 3 := by
  simp only [shiftCert, Cert.co, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases c.c[i]? with _ | r <;> simp

lemma peval_shift (d k e₀ e : ℕ) (c : Cert) (x : ℝ) :
    peval (cpoly d k e (shiftCert ((e : ℤ) - e₀) c)) x = peval (cpoly d k e₀ c) x := by
  rw [peval_cpoly, peval_cpoly]
  have len : (shiftCert ((e : ℤ) - e₀) c).c.length = c.c.length := by simp [shiftCert]
  rw [len]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨h0, h1, h2, h3⟩ := shift_co ((e : ℤ) - e₀) c i
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- The certificate with another limit. -/
def relimit (l : ℤ) (c : Cert) : Cert := ⟨c.D, c.w, c.c, l⟩

/-- The part of the check of a pair that depends on the defect: the signs of the extra rows, and
no integer between the two bounds. With `v` the bound of the first certificate times `D₁`, the
limits are `v / D₁ + 1` for the first one and `-(v / D₁)` for the second (the fields `limit` are
not used). -/
def boundPair (d k e : ℕ) (c₁ c₂ : Cert) : Bool :=
  signOK k c₁ && signOK k c₂ &&
    decide (certBase d e ((moore d k : ℤ) - e) c₂ + budgetMany d k e ((moore d k : ℤ) - e) c₂ <
      -((certBase d e ((moore d k : ℤ) - e) c₁ + budgetMany d k e ((moore d k : ℤ) - e) c₁) /
        c₁.D) * c₂.D)

/-- The part of the check of a pair that does not depend on the defect: `C ≥ D w_s` on the windows,
for the polynomials in terms of `e₀`, and opposite weights. -/
def checkPos (d k e₀ : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert) : Bool :=
  decide (0 < d ∧ 4 ≤ k) && decide (0 < c₁.D) && decide (0 < c₂.D) &&
    posF d k e₀ DW win c₁ && posF d k e₀ DW win c₂ &&
    allBelow (fun s => decide (c₂.wt s = -c₁.wt s)) k

/-- The windows and the two bounds for the defects `lo`, `lo + step`, …, `lo + step (cnt - 1)`. -/
def checkBounds (d k e₀ lo step cnt : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert) : Bool :=
  allBelow (fun j => winOK d k (lo + step * j) DW win &&
    boundPair d k (lo + step * j) (shiftCert (((lo + step * j : ℕ) : ℤ) - e₀) c₁)
      (shiftCert (((lo + step * j : ℕ) : ℤ) - e₀) c₂)) cnt

/-- **Exclusion of a range of defects by one pair of certificates**, given the trace facts; the
positivity is checked once, the bounds for each defect (and may be split over several ranges). -/
theorem false_of_pos_bounds {e₀ lo step cnt j : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (hc : checkPos d k e₀ DW win c₁ c₂ = true)
    (hall : checkBounds d k e₀ lo step cnt DW win c₁ c₂ = true) (hj : j < cnt)
    (he : e = lo + step * j) (h : Reg G d k e)
    (facts : 0 < d → 4 ≤ k → ∃ al be p2, ManyFacts G d k e al be p2) : False := by
  have hn : (moore d k : ℤ) - e = Fintype.card V := by have := h.card; omega
  unfold checkPos at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hd, hk⟩, hD₁⟩, hD₂⟩, hp₁⟩, hp₂⟩, hopp⟩ := hc
  have one := of_allBelow hall j hj
  rw [← he] at one
  unfold boundPair at one
  simp only [Bool.and_eq_true, decide_eq_true_eq] at one
  obtain ⟨hw, ⟨hs₁, hs₂⟩, hb⟩ := one
  have hE₁ : (shiftCert ((e : ℤ) - e₀) c₁).D = c₁.D := rfl
  have hE₂ : (shiftCert ((e : ℤ) - e₀) c₂).D = c₂.D := rfl
  rw [hn, hE₁, hE₂] at hb
  obtain ⟨al, be, p2, F⟩ := facts hd hk
  obtain ⟨N, -, H⟩ := cert_sum_of_pos h F.diag F.tr0 (budgetMany d k e (Fintype.card V))
    (budgetMany_spec h F hd hk) hw
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  have use : ∀ (c : Cert) (l : ℤ), 0 < c.D → posF d k e₀ DW win c = true →
      signOK k (shiftCert ((e : ℤ) - e₀) c) = true →
      certBase d e (Fintype.card V) (shiftCert ((e : ℤ) - e₀) c) +
        budgetMany d k e (Fintype.card V) (shiftCert ((e : ℤ) - e₀) c) < l * c.D →
        ∑ s ∈ range k, c.wt s * (N s : ℤ) < l := by
    intro c l hD hp hs hlt
    refine H (relimit l (shiftCert ((e : ℤ) - e₀) c)) hD hs (fun s hs x ha hb' => ?_) hlt
    show (c.D : ℝ) * c.wt s ≤ peval (cpoly d k e (shiftCert ((e : ℤ) - e₀) c)) x
    rw [peval_shift]
    refine posF_sound hp hW hs ?_ x ha hb'
    have := (div_lt_div_iff_of_pos_right hW').mp (W.lt s hs)
    exact_mod_cast this
  have key := Int.lt_ediv_add_one_mul_self
    (certBase d e (Fintype.card V) (shiftCert ((e : ℤ) - e₀) c₁) +
      budgetMany d k e (Fintype.card V) (shiftCert ((e : ℤ) - e₀) c₁)) hD₁
  have b1 := use c₁ _ hD₁ hp₁ hs₁ key
  have b2 := use c₂ _ hD₂ hp₂ hs₂ hb
  have neg : ∑ s ∈ range k, c₂.wt s * (N s : ℤ) = -∑ s ∈ range k, c₁.wt s * (N s : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [of_decide_eq_true (of_allBelow hopp s (mem_range.mp hs)), neg_mul]
  omega

end LeapsInBounds.Proofs.RegularWindow
