module

public import LeapsInBounds.Proofs.CageWindowThree
import Mathlib.Tactic

/-!
# The window theorem for odd girth with walk rows (Theorem CWW)

Theorem CW3 (`CageWindowThree`) uses the matrices `F i (A)` for `i ≤ k` only. But `F i (A)` counts
the non-backtracking walks of length `i`, so its entries are not negative for **every** `i`
(`walk_nonneg`), in any graph. With the matrices `B`, `B² - e` and `B³ - (2e - 1) B`, whose entries
are not negative either (`B` is the 0/1 matrix of the pairs at distance `> k`), this gives

`tr (F i) ≥ 0`, `tr (F i B) ≥ 0`, `tr (F i (B² - e)) ≥ 0`, `tr (F i (B³ - (2e - 1) B)) ≥ 0`

for `i > k`, conditions on the spectrum that do not follow from those with `i ≤ k`.
(`tr (F i) ≥ 0` alone is the condition of Nozaki's linear programming bound for regular graphs.)

A certificate is a `C3Cert` with more than `k + 1` rows `[c_i0, c_i1, c_i2, c_i3]`. Those with
`i ≤ k` satisfy the conditions of Theorem CW3 (`cap3OK`), and the walk rows, `i > k`, satisfy
`c_i0 ≤ 0`, `c_i1 ≥ 0`, `c_i2 ≤ 0`, `c_i3 ≤ 0` (`walkOK`); for `i ≤ 2k`, where `tr (F i) = 0`, `c_i0` is free. The bound is that of Theorem CW3 plus
`F i (d) (-c_i0 + e c_i1 - (e² - e) c_i2 - e (e-1)² c_i3)` for every walk row (`cageUW`).

* `walk_le`: the walk rows, summed over the eigenvalues other than `d`, are at most that term.
* `cage_sumW` (**Theorem CWW**).
* `no_excess_of_cutsW`, `no_excess_of_rangeW`: certificates made for one excess `e₀` exclude smaller
  excesses `e`, with the conditions checked by computation: the positivity once, for each `e` the
  bounds and an enumeration (as `CageRange`, which has no fourth column and no walk rows).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageWindowWalk

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

lemma t0_nonneg (i : ℕ) : 0 ≤ t0 G i := by
  unfold t0
  exact sum_nonneg fun x _ => walk_nonneg i x x

lemma s1_nonneg (i : ℕ) : 0 ≤ s1 G k i :=
  tr_mul_nonneg (fun x y => walk_nonneg i x y) fun x y => farMat_nonneg x y

/-- The signs of the walk rows `i > k`; `c_i0` is free for `i ≤ 2k`, where `tr (F i) = 0`. -/
def walkOK (k : ℕ) (c : Cert) : Bool :=
  allBelow (fun i => decide (i ≤ k) || ((decide (i ≤ 2 * k) || decide (c.co i 0 ≤ 0)) && decide (0 ≤ c.co i 1) &&
    decide (c.co i 2 ≤ 0) && decide (c.co i 3 ≤ 0))) c.c.length

/-- The bound of a certificate: that of Theorem CW3 plus the trivial part of the walk rows. -/
def cageUW (d k e : ℕ) (n : ℤ) (c : C3Cert) : ℤ :=
  cageU3 d k e n c + isum (fun i => if i ≤ k then 0 else zeval (fpoly d i) d *
    (-c.base.co i 0 + e * c.base.co i 1 - ((e : ℤ) ^ 2 - e) * c.base.co i 2 -
      (e : ℤ) * ((e : ℤ) - 1) ^ 2 * c.base.co i 3)) c.base.c.length

/-- The walk rows of `C`, at a real point. -/
noncomputable def wval (d k e : ℕ) (c : Cert) (x : ℝ) : ℝ :=
  ∑ i ∈ Ico (k + 1) c.c.length, (wp ℝ d i).eval x *
    (c.co i 0 + c.co i 1 * (Gpoly d k).eval x + c.co i 2 * ((Gpoly d k).eval x ^ 2 - e) +
      c.co i 3 * (-(Gpoly d k).eval x ^ 3 + (2 * e - 1) * (Gpoly d k).eval x))

/-- The walk rows, summed over the eigenvalues other than `d`. -/
lemma walk_le (h : Excess G d k e) (l : V → ℝ) (i0 : V)
    (hS : ∀ i : ℕ,
      ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) = t0 G i - Fd d i ∧
      ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) * (Gpoly d k).eval (l v) =
        e * Fd d i - s1 G k i ∧
      ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) * ((Gpoly d k).eval (l v) ^ 2 - e) =
        s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i ∧
      ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
          (-(Gpoly d k).eval (l v) ^ 3 + (2 * e - 1) * (Gpoly d k).eval (l v)) =
        r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)
    (c : C3Cert) (hw : walkOK k c.base = true) :
    ∑ v ∈ univ.erase i0, wval d k e c.base (l v) ≤
      ((isum (fun i => if i ≤ k then 0 else zeval (fpoly d i) d *
        (-c.base.co i 0 + e * c.base.co i 1 - ((e : ℤ) ^ 2 - e) * c.base.co i 2 -
          (e : ℤ) * ((e : ℤ) - 1) ^ 2 * c.base.co i 3)) c.base.c.length : ℤ) : ℝ) := by
  have Fz : ∀ i, (zeval (fpoly d i) d : ℝ) = Fd d i := fun i => by
    rw [Fd, ← peval_fpoly, show ((d : ℕ) : ℝ) = ((d : ℤ) : ℝ) by norm_cast, peval_intCast]
  have R : ((isum (fun i => if i ≤ k then 0 else zeval (fpoly d i) d *
        (-c.base.co i 0 + e * c.base.co i 1 - ((e : ℤ) ^ 2 - e) * c.base.co i 2 -
          (e : ℤ) * ((e : ℤ) - 1) ^ 2 * c.base.co i 3)) c.base.c.length : ℤ) : ℝ) =
      ∑ i ∈ Ico (k + 1) c.base.c.length, Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
          (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) := by
    rw [isum_eq, Int.cast_sum]
    symm
    have sub : Ico (k + 1) c.base.c.length ⊆ range c.base.c.length := fun i hi => by
      rw [mem_Ico] at hi; exact mem_range.mpr hi.2
    rw [← sum_subset sub]
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_Ico] at hi
      rw [ite_eq_right (by omega), ← Fz]
      push_cast
      ring
    · intro i hi hn
      rw [mem_range] at hi
      rw [mem_Ico, not_and, not_lt] at hn
      have : i ≤ k := by
        by_contra hc
        exact absurd (hn (by omega)) (by omega)
      rw [ite_eq_left this, Int.cast_zero]
  rw [R]
  simp only [wval]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [mem_Ico] at hi
  obtain ⟨S0, S1, S2, S3⟩ := hS i
  have eq : ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
      (c.base.co i 0 + c.base.co i 1 * (Gpoly d k).eval (l v) +
        c.base.co i 2 * ((Gpoly d k).eval (l v) ^ 2 - e) +
        c.base.co i 3 * (-(Gpoly d k).eval (l v) ^ 3 + (2 * e - 1) * (Gpoly d k).eval (l v))) =
      (c.base.co i 0 : ℝ) * (t0 G i - Fd d i) + c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i) := by
    rw [← S0, ← S1, ← S2, ← S3]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    ring
  rw [eq]
  have sg := of_allBelow hw i hi.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at sg
  rcases sg with sg | ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩
  · omega
  have g1' : (0 : ℝ) ≤ c.base.co i 1 := by exact_mod_cast g1
  have g2' : (c.base.co i 2 : ℝ) ≤ 0 := by exact_mod_cast g2
  have g3' : (c.base.co i 3 : ℝ) ≤ 0 := by exact_mod_cast g3
  have p0 : (c.base.co i 0 : ℝ) * t0 G i ≤ 0 := by
    rcases g0 with g0 | g0
    · rw [t0_cage h g0, ite_eq_right (by omega), mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast g0) (t0_nonneg i)
  have p1 := mul_nonneg g1' (s1_nonneg (G := G) (k := k) i)
  have p2 := mul_nonpos_of_nonpos_of_nonneg g2' (s2_nonneg h i)
  have p3 := mul_nonpos_of_nonpos_of_nonneg g3' (r3_nonneg h i)
  linarith

/-- **Theorem CWW.** With the numbers `n_s` of eigenvalues in the windows, every certificate with
`C ≥ D w_s` on window `s` satisfies `D ∑ w_s n_s ≤ UW`. -/
theorem cage_sumW (h : Excess G d k e) {a b : ℕ → ℝ} (W : Windows d k e a b) :
    ∃ N : ℕ → ℕ, ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : C3Cert,
      k + 1 ≤ c.base.c.length → cap3OK k c = true → walkOK k c.base = true →
      (∀ s < k, ∀ x : ℝ, a s ≤ x → x ≤ b s →
        (c.base.D : ℝ) * c.base.wt s ≤ cval d k e c.base x + wval d k e c.base x) →
      c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) ≤ cageUW d k e (Fintype.card V) c := by
  obtain ⟨l, i0, hg, hS⟩ := exists_spectrum_cage3 h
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
  refine ⟨N, total, fun c hL hcap hw hpos => ?_⟩
  have point : ∀ v ∈ univ.erase i0,
      ∑ s ∈ range k, ((c.base.D : ℝ) * c.base.wt s) *
        (if a s ≤ l v ∧ l v ≤ b s then 1 else 0) ≤
        cval d k e c.base (l v) + wval d k e c.base (l v) := by
    intro v hv
    obtain ⟨s, hs, ⟨h1, h2⟩, one⟩ := only v hv (fun s => (c.base.D : ℝ) * c.base.wt s)
    rw [one]; exact hpos s hs (l v) h1 h2
  have sumineq := sum_le_sum point
  rw [count, sum_add_distrib] at sumineq
  -- the conditions of the certificate
  unfold cap3OK at hcap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
  obtain ⟨⟨⟨⟨hk2, hrho⟩, hy⟩, hc03⟩, hcaps⟩ := hcap
  have cap : ∀ i < k, 0 ≤ c.m i ∧ c.base.co (i + 1) 2 ≤ c.lam + c.m i + delta3 c i ∧
      c.base.co (i + 1) 3 ≤ c.rho := by
    intro i hi
    have := of_allBelow hcaps i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- the sum of `C` over the eigenvalues other than `d`
  have rhs : ∑ v ∈ univ.erase i0, cval d k e c.base (l v) =
      ∑ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) := by
    simp only [cval]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨S0, S1, S2, S3⟩ := hS i
    rw [← S0, ← S1, ← S2, ← S3]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    ring
  have T0 : ∀ i ∈ range (k + 1), t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0 :=
    fun i hi => t0_cage h (by have := mem_range.mp hi; omega)
  have T1 : ∀ i ∈ range (k + 1), s1 G k i = 0 := fun i hi =>
    s1_zero (by have := mem_range.mp hi; omega)
  have rhs2 : ∑ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) =
      (c.base.co 0 0 : ℝ) * Fintype.card V + ∑ i ∈ range (k + 1), Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
          (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
      (∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i +
        ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i) := by
    have split : ∀ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) =
        (if i = 0 then (c.base.co i 0 : ℝ) * Fintype.card V else 0) + (Fd d i *
          (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
            (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
          ((c.base.co i 2 : ℝ) * s2 G k e i + (c.base.co i 3 : ℝ) * r3 G k e i)) := by
      intro i hi
      rw [T0 i hi, T1 i hi]
      split_ifs <;> ring
    rw [sum_congr rfl split, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_ite_eq' (range (k + 1)) 0, ite_eq_left (mem_range.mpr (Nat.succ_pos k))]
    ring
  -- the part that depends on the graph
  have m0 : s2 G k e 0 = 0 := s2_zero h
  have eqI := sum_s2_add_r3 h
  rw [sum_range_succ', m0, add_zero] at eqI
  have hR := sum_r3_le h
  rw [sum_range_succ'] at hR
  have links := links_le (m1 := s2 G k e 1) (m2 := s2 G k e 2) (n := (Fintype.card V : ℝ))
    (e := e) (fun j => link_le h (by omega) j) c.links hy
  have dsum : ∑ i ∈ range k, (delta3 c i : ℝ) * s2 G k e (i + 1) =
      (y1L c.links : ℝ) * s2 G k e 1 - (y2L c.links : ℝ) * s2 G k e 2 := by
    have sub : ∑ i ∈ range 2, (delta3 c i : ℝ) * s2 G k e (i + 1) =
        ∑ i ∈ range k, (delta3 c i : ℝ) * s2 G k e (i + 1) := by
      refine sum_subset (range_subset_range.mpr hk2) fun i _ hi => ?_
      rw [mem_range, not_lt] at hi
      have d0 : delta3 c i = 0 := by
        unfold delta3
        split_ifs <;> omega
      rw [d0, Int.cast_zero, zero_mul]
    have d0 : delta3 c 0 = y1L c.links := rfl
    have d1 : delta3 c 1 = -y2L c.links := rfl
    have t0' : (delta3 c 0 : ℝ) * s2 G k e (0 + 1) = (y1L c.links : ℝ) * s2 G k e 1 := by
      rw [d0]
    have t1' : (delta3 c 1 : ℝ) * s2 G k e (1 + 1) = -((y2L c.links : ℝ) * s2 G k e 2) := by
      rw [d1]; simp
    rw [← sub, sum_range_succ, sum_range_one, t0', t1']
    ring
  have bud : ∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i +
        ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i ≤
      (c.lam : ℝ) * (((e : ℝ) ^ 2 - e) * Fintype.card V) +
        (c.rho : ℝ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V) +
        ∑ i ∈ range k, (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) +
        (bL e c.links : ℝ) * Fintype.card V := by
    have A2 : ∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i =
        ∑ i ∈ range k, (c.base.co (i + 1) 2 : ℝ) * s2 G k e (i + 1) := by
      rw [sum_range_succ', m0, mul_zero, add_zero]
    have A3 : ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i =
        ∑ i ∈ range k, (c.base.co (i + 1) 3 : ℝ) * r3 G k e (i + 1) +
          (c.base.co 0 3 : ℝ) * r3 G k e 0 := sum_range_succ' _ _
    rw [A2, A3]
    have each2 : ∀ i ∈ range k, (c.base.co (i + 1) 2 : ℝ) * s2 G k e (i + 1) ≤
        (c.lam : ℝ) * s2 G k e (i + 1) + (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) +
          (delta3 c i : ℝ) * s2 G k e (i + 1) := by
      intro i hi
      obtain ⟨c1, c2, -⟩ := cap i (mem_range.mp hi)
      have c1' : (0 : ℝ) ≤ c.m i := by exact_mod_cast c1
      have c2' : (c.base.co (i + 1) 2 : ℝ) ≤ c.lam + c.m i + delta3 c i := by exact_mod_cast c2
      have h1 := mul_le_mul_of_nonneg_right c2' (s2_nonneg h (i + 1))
      have h2 := mul_le_mul_of_nonneg_left (s2_le h (i + 1)) c1'
      linarith
    have each3 : ∀ i ∈ range k, (c.base.co (i + 1) 3 : ℝ) * r3 G k e (i + 1) ≤
        (c.rho : ℝ) * r3 G k e (i + 1) := by
      intro i hi
      obtain ⟨-, -, c3⟩ := cap i (mem_range.mp hi)
      have c3' : (c.base.co (i + 1) 3 : ℝ) ≤ c.rho := by exact_mod_cast c3
      exact mul_le_mul_of_nonneg_right c3' (r3_nonneg h (i + 1))
    have zero3 : (c.base.co 0 3 : ℝ) * r3 G k e 0 ≤ ((c.lam : ℝ) + c.rho) * r3 G k e 0 := by
      have c3' : (c.base.co 0 3 : ℝ) ≤ c.lam + c.rho := by exact_mod_cast hc03
      exact mul_le_mul_of_nonneg_right c3' (r3_nonneg h 0)
    have S2 := sum_le_sum each2
    have S3 := sum_le_sum each3
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, dsum] at S2
    rw [← mul_sum] at S3
    have hr : (0 : ℝ) ≤ c.rho := by exact_mod_cast hrho
    have hR' : (c.rho : ℝ) * ∑ i ∈ range k, r3 G k e (i + 1) + c.rho * r3 G k e 0 ≤
        c.rho * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hR hr
    have lamI : (c.lam : ℝ) * ∑ i ∈ range k, s2 G k e (i + 1) + c.lam * r3 G k e 0 =
        c.lam * (((e : ℝ) ^ 2 - e) * Fintype.card V) := by rw [← mul_add, eqI]
    rw [add_mul] at zero3
    linarith [S2, S3, zero3, hR', lamI, links]
  have Fz : ∀ i, Fd d i = (zeval (fpoly d i) d : ℝ) := fun i => by
    rw [Fd, ← peval_fpoly, show ((d : ℕ) : ℝ) = ((d : ℤ) : ℝ) by norm_cast, peval_intCast]
  have Ucast : (cageU3 d k e (Fintype.card V) c : ℝ) =
      (c.base.co 0 0 : ℝ) * Fintype.card V + ∑ i ∈ range (k + 1), Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
          (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
      ((c.lam : ℝ) * (((e : ℝ) ^ 2 - e) * Fintype.card V) +
        (c.rho : ℝ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V) +
        ∑ i ∈ range k, (c.m i : ℝ) * (e * Fintype.card V * Fd d (i + 1)) +
        (bL e c.links : ℝ) * Fintype.card V) := by
    rw [cageU3, isum_eq, isum_eq]
    simp only [Fz]
    push_cast
    ring
  have lhs : ∑ s ∈ range k, (c.base.D : ℝ) * c.base.wt s * N s =
      (c.base.D : ℝ) * ∑ s ∈ range k, (c.base.wt s : ℝ) * N s := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  have walk := walk_le h l i0 hS c hw
  rw [lhs, rhs, rhs2] at sumineq
  have fin : ((c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) : ℤ) : ℝ) ≤
      (cageUW d k e (Fintype.card V) c : ℝ) := by
    rw [cageUW, Int.cast_add, Ucast]
    push_cast
    linarith
  exact_mod_cast fin

/-! ### One certificate for a range of excesses

A certificate made for the excess `e₀` is a polynomial `C ≥ D w_s` on windows that hold every `x`
with `|G x| ≤ e₀`, so also those with `|G x| ≤ e` for `e ≤ e₀`. In terms of `E_2(e) = G² - e` and
`E_3(e) = -G³ + (2e - 1) G` the same polynomial has the coefficients of `shiftW (e - e₀)`
(`cval_shift`, `wval_shift`). The positivity is tested once (`posRW`); for each `e` only the ends of
the windows, the conditions on the shifted coefficients, the bound and the enumeration remain. -/

/-- The certificate in terms of `E_a(e₀ + t)`, given in terms of `E_a(e₀)`. -/
def shiftW (t : ℤ) (c : C3Cert) : C3Cert :=
  ⟨⟨c.base.D, c.base.w, c.base.c.map fun r => [r.getD 0 0 + t * r.getD 2 0,
    r.getD 1 0 - 2 * t * r.getD 3 0, r.getD 2 0, r.getD 3 0], c.base.limit⟩,
    c.lam, c.rho, c.mu, c.links, c.pts⟩

lemma shiftW_co (t : ℤ) (c : C3Cert) (i : ℕ) :
    (shiftW t c).base.co i 0 = c.base.co i 0 + t * c.base.co i 2 ∧
    (shiftW t c).base.co i 1 = c.base.co i 1 - 2 * t * c.base.co i 3 ∧
    (shiftW t c).base.co i 2 = c.base.co i 2 ∧ (shiftW t c).base.co i 3 = c.base.co i 3 := by
  simp only [shiftW, Cert.co, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases c.base.c[i]? with _ | r <;> simp

lemma cval_shift (d k e₀ e : ℕ) (c : C3Cert) (x : ℝ) :
    cval d k e (shiftW ((e : ℤ) - e₀) c).base x + wval d k e (shiftW ((e : ℤ) - e₀) c).base x =
      cval d k e₀ c.base x + wval d k e₀ c.base x := by
  have len : (shiftW ((e : ℤ) - e₀) c).base.c.length = c.base.c.length := by simp [shiftW]
  simp only [cval, wval, len]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;>
  · obtain ⟨h0, h1, h2, h3⟩ := shiftW_co ((e : ℤ) - e₀) c i
    rw [h0, h1, h2, h3]
    push_cast
    ring

/-- `cpoly` of `flip3 c` is `C`, with its walk rows. -/
lemma peval_flipW (d k e : ℕ) (c : Cert) (hL : k + 1 ≤ c.c.length) (x : ℝ) :
    peval (cpoly d k e (flip3 c)) x = cval d k e c x + wval d k e c x := by
  rw [peval_cpoly, cval, wval]
  have len : (flip3 c).c.length = c.c.length := by simp [flip3]
  rw [len, range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le _) hL]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨h0, h1, h2, h3⟩ := flip3_co c i
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- The part of the check of one certificate that does not depend on the excess. -/
def posRW (d k e₀ : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c : C3Cert) : Bool :=
  decide (0 < c.base.D) && decide (k + 1 ≤ c.base.c.length) && (c.base.w.length == k) &&
    posP d k e₀ DW win c.pts (flip3 c.base)

/-- The cut `∑ w_s n_s < U / D + 1` that `c`, made for `e₀`, gives for the excess `e`. -/
def cutW (d k e₀ e : ℕ) (c : C3Cert) : Cert :=
  ⟨c.base.D, c.base.w, [],
    cageUW d k e ((moore d k : ℤ) + e) (shiftW ((e : ℤ) - e₀) c) / c.base.D + 1⟩

/-- The windows, and the conditions on the shifted certificates. -/
def shapeW (d k e₀ e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List C3Cert) : Bool :=
  winOK d k e DW win && cs.all fun c => cap3OK k (shiftW ((e : ℤ) - e₀) c) &&
    walkOK k (shiftW ((e : ℤ) - e₀) c).base

/-- No integer point of the box `bx` with the sum `M(d, k) + e - 1` satisfies all cuts. -/
def npW (d k e : ℕ) (cuts : List Cert) (bx : List (ℤ × ℤ)) : Bool :=
  noPoint (cuts.map fun c => (c.w, c.limit)) bx ((moore d k : ℤ) + e - 1) []

/-- **Exclusion of an excess `e` by certificates made for `e₀`, and an enumeration**; the cuts and
the box are given, so that the enumeration can be split (`noPoint_split`). -/
theorem no_excess_of_cutsW {e₀ : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {cs : List C3Cert}
    (hp : ∀ c ∈ cs, posRW d k e₀ DW win c = true) (cuts : List Cert) (bx : List (ℤ × ℤ))
    (hs : shapeW d k e₀ e DW win cs = true) (hcu : cs.map (cutW d k e₀ e) = cuts)
    (hbx : boxOf cuts k ((moore d k : ℤ) + e) = bx) (hno : npW d k e cuts bx = true) :
    ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold shapeW at hs
  unfold npW at hno
  rw [hn] at hno hbx
  rw [Bool.and_eq_true] at hs
  obtain ⟨hw, hall⟩ := hs
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  obtain ⟨N, total, H⟩ := cage_sumW h W
  subst hcu
  refine cuts_exclude_box _ N total ?_ ?_ bx hbx hno
  · intro c hc
    obtain ⟨cc, hcc, rfl⟩ := List.mem_map.mp hc
    have a1 := hp cc hcc
    unfold posRW at a1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at a1
    obtain ⟨⟨⟨hD, hL⟩, -⟩, hpos⟩ := a1
    have a2 := List.all_eq_true.mp hall cc hcc
    rw [Bool.and_eq_true] at a2
    have b := H (shiftW ((e : ℤ) - e₀) cc) (by simpa [shiftW] using hL) a2.1 a2.2
      fun s hs x ha hb => by
        have := posP_sound hpos hW hs x ha hb
        rw [peval_flipW d k e₀ cc.base hL] at this
        rw [cval_shift]
        exact this
    have q := (Int.le_ediv_iff_mul_le hD).mpr ((mul_comm _ _).trans_le b)
    rw [← hn] at q
    show ∑ s ∈ range k, cc.base.wt s * (N s : ℤ) <
      cageUW d k e ((moore d k : ℤ) + e) (shiftW ((e : ℤ) - e₀) cc) / cc.base.D + 1
    exact Int.lt_add_one_of_le q
  · refine List.all_eq_true.mpr fun c hc => ?_
    obtain ⟨cc, hcc, rfl⟩ := List.mem_map.mp hc
    have a1 := hp cc hcc
    unfold posRW at a1
    simp only [Bool.and_eq_true] at a1
    exact a1.1.2

/-- Everything that depends on the excess, for all excesses of a list. -/
def rangeW (d k e₀ : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List C3Cert) (es : List ℕ) : Bool :=
  es.all fun e => shapeW d k e₀ e DW win cs &&
    npW d k e (cs.map (cutW d k e₀ e)) (boxOf (cs.map (cutW d k e₀ e)) k ((moore d k : ℤ) + e))

/-- **Exclusion of all excesses of a list by certificates made for `e₀`.** -/
theorem no_excess_of_rangeW {e₀ : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {cs : List C3Cert} {es : List ℕ}
    (hp : ∀ c ∈ cs, posRW d k e₀ DW win c = true) (hr : rangeW d k e₀ DW win cs es = true)
    (he : e ∈ es) : ¬ Excess G d k e := by
  have h := List.all_eq_true.mp hr e he
  rw [Bool.and_eq_true] at h
  exact no_excess_of_cutsW hp _ _ h.1 rfl rfl h.2

end LeapsInBounds.Proofs.CageWindowWalk
