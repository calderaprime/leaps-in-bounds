module

public import LeapsInBounds.Proofs.CageWindowBase
public import LeapsInBounds.Proofs.RegularWindowFast
import Mathlib.Tactic

/-!
# The window theorem for regular graphs of odd girth and excess `e`

`Excess G d k e`: `G` is connected and `d`-regular of girth at least `2k + 1` with `M(d, k) + e`
vertices. With `F i` the walk polynomials, `G = F 0 + … + F k`, `E = (1, G, G² - e)`:

A certificate (`CCert`) consists of an integer `D`, weights `w_s`, rows `c_i0, c_i1, c_i2` for
`i = 0, …, k`, an integer `lam ≥ 0` and integers `mu_1, …, mu_k ≥ 0` with `c_i2 ≤ lam + mu_i`
(`i ≥ 1`). Its bound is
`U = c_00 n + ∑_{i ≤ k} F i (d) (-c_i0 + e c_i1 - (e² - e) c_i2) + lam (e² - e) n
  + ∑_{1 ≤ i ≤ k} mu_i e n F i (d)` (`cageU`).

* `cage_sum` (**Theorem CW**): for windows `[a_s, b_s]` (`s < k`) that hold every `x` with
  `|G x| ≤ e` (`Windows`, from `RegularWindowGeneral`), there are numbers `n_s` with
  `∑ n_s = n - 1` such that every certificate with `C = ∑ c_ij F i E j ≥ D w_s` on window `s`
  satisfies `D ∑ w_s n_s ≤ U`.
* `cage_cert_sum`: the same with the conditions checked by computation (`ccertOK`).
* `no_excess_of_cert`: two certificates with opposite weights that leave no integer for
  `∑ w_s n_s` (`cellOK`) show that there is no such graph.

The polynomial and window checks (`Cert`, `cpoly`, `winOK`, `posF`) are those of
`RegularWindowGeneral` and `RegularWindowFast`; they do not depend on the graph.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageWindow

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne
  LeapsInBounds.Proofs.RegularWindow

/-- A certificate for the cage window theorem: `base` holds `D`, the weights, the rows
`[c_i0, c_i1, c_i2]` for `i = 0, …, k` and the limit; `mu = [mu_1, …, mu_k]`. -/
structure CCert where
  base : Cert
  lam : ℤ
  mu : List ℤ

/-- `mu_(i+1)`. -/
def CCert.m (c : CCert) (i : ℕ) : ℤ := c.mu.getD i 0

/-- Exactly `k + 1` rows, and no fourth column. -/
def shapeOK (k : ℕ) (c : Cert) : Bool :=
  decide (c.c.length = k + 1) && allBelow (fun i => decide (c.co i 3 = 0)) (k + 1)

/-- `lam ≥ 0`, and `mu_i ≥ 0`, `c_i2 ≤ lam + mu_i` for `1 ≤ i ≤ k`. -/
def capOK (k : ℕ) (c : CCert) : Bool :=
  decide (0 ≤ c.lam) && allBelow (fun i => decide (0 ≤ c.m i) &&
    decide (c.base.co (i + 1) 2 ≤ c.lam + c.m i)) k

/-- The bound `U` of a certificate. -/
def cageU (d k e : ℕ) (n : ℤ) (c : CCert) : ℤ :=
  c.base.co 0 0 * n + isum (fun i => zeval (fpoly d i) d *
    (-c.base.co i 0 + e * c.base.co i 1 - ((e : ℤ) ^ 2 - e) * c.base.co i 2)) (k + 1) +
  c.lam * (((e : ℤ) ^ 2 - e) * n) +
  isum (fun i => c.m i * (e * n * zeval (fpoly d (i + 1)) d)) k

/-- **Theorem CW.** Each certificate bounds a weighted count of the eigenvalues in the windows:
`D ∑ w_s n_s ≤ U`. -/
theorem cage_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k e : ℕ} (h : Excess G d k e) {a b : ℕ → ℝ}
    (W : Windows d k e a b) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : CCert,
        shapeOK k c.base = true → capOK k c = true →
        (∀ s < k, ∀ x : ℝ, a s ≤ x → x ≤ b s →
          (c.base.D : ℝ) * c.base.wt s ≤ peval (cpoly d k e c.base) x) →
        c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) ≤
          cageU d k e (Fintype.card V) c := by
  obtain ⟨l, i0, hg, hS⟩ := exists_spectrum_cage h
  set N : ℕ → ℕ := fun s => #((univ.erase i0).filter fun v => a s ≤ l v ∧ l v ≤ b s) with hN
  -- each eigenvalue other than `d` lies in exactly one window
  have only : ∀ v ∈ univ.erase i0, ∀ f : ℕ → ℝ, ∃ s < k, (a s ≤ l v ∧ l v ≤ b s) ∧
      ∑ t ∈ range k, f t * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = f s := by
    intro v hv f
    obtain ⟨s, hs, h1, h2⟩ := W.mem (l v) (hg v (ne_of_mem_erase hv))
    refine ⟨s, hs, ⟨h1, h2⟩, ?_⟩
    rw [sum_eq_single s]
    · rw [ite_eq_left ⟨h1, h2⟩, mul_one]
    · intro t ht hts
      rw [mem_range] at ht
      rw [ite_eq_right, mul_zero]
      rintro ⟨h3, h4⟩
      rcases Nat.lt_or_gt_of_ne hts with c1 | c1
      · have := W.sep s hs t c1
        linarith
      · have := W.sep t ht s c1
        linarith
    · intro c1; exact absurd (mem_range.mpr hs) c1
  have count : ∀ f : ℕ → ℝ, ∑ v ∈ univ.erase i0,
      ∑ t ∈ range k, f t * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) =
        ∑ t ∈ range k, f t * N t := by
    intro f
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum, sum_boole]
  have total : ∑ s ∈ range k, N s + 1 = Fintype.card V := by
    have h1 := count (fun _ => 1)
    have h2 : ∀ v ∈ univ.erase i0, ∑ t ∈ range k,
        (1 : ℝ) * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = 1 := by
      intro v hv
      obtain ⟨s, -, -, c⟩ := only v hv (fun _ => 1)
      exact c
    rw [sum_congr rfl h2, sum_const, card_erase_of_mem (mem_univ i0), card_univ,
      nsmul_eq_mul, mul_one] at h1
    simp only [one_mul] at h1
    have h3 : Fintype.card V - 1 = ∑ s ∈ range k, N s := by exact_mod_cast h1
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  refine ⟨N, total, fun c hshape hcap hpos => ?_⟩
  have point : ∀ v ∈ univ.erase i0,
      ∑ s ∈ range k, ((c.base.D : ℝ) * c.base.wt s) *
        (if a s ≤ l v ∧ l v ≤ b s then 1 else 0) ≤ peval (cpoly d k e c.base) (l v) := by
    intro v hv
    obtain ⟨s, hs, ⟨h1, h2⟩, one⟩ := only v hv (fun s => (c.base.D : ℝ) * c.base.wt s)
    rw [one]; exact hpos s hs (l v) h1 h2
  have sumineq := sum_le_sum point
  rw [count] at sumineq
  -- the shape of the certificate
  unfold shapeOK at hshape
  rw [Bool.and_eq_true, decide_eq_true_eq] at hshape
  obtain ⟨hL, h3⟩ := hshape
  have c3 : ∀ i < k + 1, c.base.co i 3 = 0 := fun i hi =>
    of_decide_eq_true (of_allBelow h3 i hi)
  unfold capOK at hcap
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcap
  obtain ⟨hlam, hmu⟩ := hcap
  have cap : ∀ i < k, 0 ≤ c.m i ∧ c.base.co (i + 1) 2 ≤ c.lam + c.m i := by
    intro i hi
    have := of_allBelow hmu i hi
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    exact this
  -- the sum of `C` over the eigenvalues other than `d`
  have rhs : ∑ v ∈ univ.erase i0, peval (cpoly d k e c.base) (l v) =
      ∑ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i)) := by
    simp only [peval_cpoly, hL]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨S0, S1, S2⟩ := hS i
    rw [← S0, ← S1, ← S2]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [c3 i (mem_range.mp hi)]
    push_cast
    ring
  have T0 : ∀ i ∈ range (k + 1), t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0 :=
    fun i hi => t0_cage h (by have := mem_range.mp hi; omega)
  have T1 : ∀ i ∈ range (k + 1), s1 G k i = 0 := fun i hi =>
    s1_zero (by have := mem_range.mp hi; omega)
  have rhs2 : ∑ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i)) =
      (c.base.co 0 0 : ℝ) * Fintype.card V + ∑ i ∈ range (k + 1), Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2) +
      ∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i := by
    have split : ∀ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i)) =
        (if i = 0 then (c.base.co i 0 : ℝ) * Fintype.card V else 0) + (Fd d i *
          (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2) +
          (c.base.co i 2 : ℝ) * s2 G k e i) := by
      intro i hi
      rw [T0 i hi, T1 i hi]
      split_ifs <;> ring
    rw [sum_congr rfl split, sum_add_distrib, sum_add_distrib, sum_ite_eq' (range (k + 1)) 0,
      ite_eq_left (mem_range.mpr (Nat.succ_pos k))]
    ring
  -- the part that depends on the graph
  have m0 : s2 G k e 0 = 0 := s2_zero h
  have msum := sum_s2_le h
  rw [sum_range_succ', m0, add_zero] at msum
  have bud : ∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i ≤
      (c.lam : ℝ) * (((e : ℝ) ^ 2 - e) * Fintype.card V) +
        ∑ i ∈ range k, (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) := by
    rw [sum_range_succ', m0, mul_zero, add_zero]
    have each : ∀ i ∈ range k, (c.base.co (i + 1) 2 : ℝ) * s2 G k e (i + 1) ≤
        (c.lam : ℝ) * s2 G k e (i + 1) + (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) := by
      intro i hi
      obtain ⟨c1, c2⟩ := cap i (mem_range.mp hi)
      have c1' : (0 : ℝ) ≤ c.m i := by exact_mod_cast c1
      have c2' : (c.base.co (i + 1) 2 : ℝ) ≤ c.lam + c.m i := by exact_mod_cast c2
      have h1 := mul_le_mul_of_nonneg_right c2' (s2_nonneg h (i + 1))
      have h2 := mul_le_mul_of_nonneg_left (s2_le h (i + 1)) c1'
      linarith
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have hl : (0 : ℝ) ≤ c.lam := by exact_mod_cast hlam
    have h1 := mul_le_mul_of_nonneg_left msum hl
    linarith
  have Fz : ∀ i, Fd d i = (zeval (fpoly d i) d : ℝ) := fun i => by
    rw [Fd, ← peval_fpoly, show ((d : ℕ) : ℝ) = ((d : ℤ) : ℝ) by norm_cast, peval_intCast]
  have Ucast : (cageU d k e (Fintype.card V) c : ℝ) =
      (c.base.co 0 0 : ℝ) * Fintype.card V + ∑ i ∈ range (k + 1), Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2) +
      (c.lam : ℝ) * (((e : ℝ) ^ 2 - e) * Fintype.card V) +
        ∑ i ∈ range k, (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) := by
    rw [cageU, isum_eq, isum_eq]
    simp only [Fz]
    push_cast
    ring
  have lhs : ∑ s ∈ range k, (c.base.D : ℝ) * c.base.wt s * N s =
      (c.base.D : ℝ) * ∑ s ∈ range k, (c.base.wt s : ℝ) * N s := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [lhs, rhs, rhs2] at sumineq
  have fin : ((c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) : ℤ) : ℝ) ≤
      (cageU d k e (Fintype.card V) c : ℝ) := by
    rw [Ucast]
    push_cast
    linarith
  exact_mod_cast fin

/-! ### The checker -/

/-- All conditions on one certificate; the claim is `∑ w_s n_s < limit`. -/
def ccertOK (d k e : ℕ) (n DW : ℤ) (win : List (ℤ × ℤ)) (c : CCert) : Bool :=
  decide (0 < c.base.D) && shapeOK k c.base && capOK k c && posF d k e DW win c.base &&
    decide (cageU d k e n c < c.base.limit * c.base.D)

/-- `cage_sum` with the conditions checked by computation. -/
theorem cage_cert_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k e : ℕ} (h : Excess G d k e) {DW : ℤ} {win : List (ℤ × ℤ)}
    (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : CCert,
        ccertOK d k e (Fintype.card V) DW win c = true →
          ∑ s ∈ range k, c.base.wt s * (N s : ℤ) < c.base.limit := by
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  obtain ⟨N, total, H⟩ := cage_sum h W
  refine ⟨N, total, fun c hc => ?_⟩
  unfold ccertOK at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hD, hshape⟩, hcap⟩, hpos⟩, hbound⟩ := hc
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  have hab : ∀ s < k, wa win s < wb win s := fun s hs => by
    have := (div_lt_div_iff_of_pos_right hW').mp (W.lt s hs)
    exact_mod_cast this
  have key := H c hshape hcap fun s hs x ha hb => posF_sound hpos hW hs (hab s hs) x ha hb
  have lt : c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) < c.base.D * c.base.limit := by
    rw [mul_comm c.base.D c.base.limit]
    exact lt_of_le_of_lt key hbound
  exact lt_of_mul_lt_mul_left lt hD.le

/-- The windows, and two certificates with opposite weights that leave no integer. -/
def cellOK (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : CCert) : Bool :=
  winOK d k e DW win && ccertOK d k e ((moore d k : ℤ) + e) DW win c₁ &&
    ccertOK d k e ((moore d k : ℤ) + e) DW win c₂ &&
    allBelow (fun s => decide (c₂.base.wt s = -c₁.base.wt s)) k &&
    decide (c₁.base.limit + c₂.base.limit ≤ 1)

/-- **Exclusion by certificate**: no connected `d`-regular graph of girth at least `2k + 1` has
`M(d, k) + e` vertices. -/
theorem no_excess_of_cert {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k e : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : CCert)
    (hc : cellOK d k e DW win c₁ c₂ = true) : ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold cellOK at hc
  rw [hn] at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hw, h1⟩, h2⟩, hopp⟩, hlim⟩ := hc
  obtain ⟨N, -, H⟩ := cage_cert_sum h hw
  have b1 := H c₁ h1
  have b2 := H c₂ h2
  have neg : ∑ s ∈ range k, c₂.base.wt s * (N s : ℤ) =
      -∑ s ∈ range k, c₁.base.wt s * (N s : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [of_decide_eq_true (of_allBelow hopp s (mem_range.mp hs)), neg_mul]
  omega

end LeapsInBounds.Proofs.CageWindow
