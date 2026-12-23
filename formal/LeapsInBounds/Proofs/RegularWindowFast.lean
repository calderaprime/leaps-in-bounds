module

public import LeapsInBounds.Proofs.RegularWindowGeneral
import Mathlib.Tactic

/-!
# A faster positivity check for window certificates

`checkOn` (`RegularWindowPoly`) bisects with polynomials of full degree. Here the high terms are
replaced by a lower bound of their sum before each bisection (`trunc`), which loses little on the
short windows; the left half needs only a scaling (`halve`) and the right half is a shift by `1` of
the left one (`shift1`).

* `checkT ms p`: a test that `p ≥ 0` on `[0, 1]`; `ms` are the lengths kept at each depth.
* `certOKF`: `certOK` with this test. `cert_sum_fast` is `cert_sum` for `certOKF`, and
  `false_of_pairF` replaces `not_pairOK`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

/-! ### Positivity on `[0, 1]` -/

/-- A lower bound, at most `0`, of the terms from `t ^ m` on. -/
def tailLow : ℕ → List ℤ → ℤ
  | 0, p => min0 (lb p)
  | _ + 1, [] => 0
  | m + 1, _ :: q => tailLow m q

/-- The first `m` terms, with `tailLow` added to the constant one. -/
def trunc (m : ℕ) (p : List ℤ) : List ℤ := padd [tailLow m p] (p.take m)

lemma tailLow_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ (m : ℕ) (p : List ℤ),
    (tailLow m p : ℝ) ≤ 0 ∧ peval (p.take m) t + tailLow m p ≤ peval p t
  | 0, p => by
    have := lb_le t h0 h1 p
    simp only [tailLow, min0_eq, List.take_zero, peval, zero_add, Int.cast_min, Int.cast_zero]
    exact ⟨min_le_left _ _, (min_le_right _ _).trans this⟩
  | m + 1, [] => by simp [tailLow, peval]
  | m + 1, c :: q => by
    obtain ⟨a, b⟩ := tailLow_le t h0 h1 m q
    refine ⟨a, ?_⟩
    simp only [tailLow, List.take_succ_cons, peval]
    have h2 := mul_le_mul_of_nonneg_left b h0
    have h3 := mul_le_mul_of_nonpos_right h1 a
    rw [one_mul] at h3
    rw [mul_add] at h2
    linarith

lemma trunc_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (m : ℕ) (p : List ℤ) :
    peval (trunc m p) t ≤ peval p t := by
  have := (tailLow_le t h0 h1 m p).2
  rw [trunc, peval_padd]
  simp only [peval, mul_zero, add_zero]
  linarith

/-- The coefficients of `2 ^ (length - 1) p(t / 2)`. -/
def halve : List ℤ → List ℤ
  | [] => []
  | c :: q => (c * 2 ^ q.length) :: halve q

lemma peval_halve (t : ℝ) : ∀ p, 2 * peval (halve p) t = 2 ^ p.length * peval p (t / 2)
  | [] => by simp [halve, peval]
  | c :: q => by
    have ih := peval_halve t q
    simp only [halve, peval, List.length_cons]
    push_cast
    linear_combination t * ih

/-- `c + (1 + t) r(t)`. -/
def mulLin1 : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, a :: r => (c + a) :: mulLin1 a r

/-- The coefficients of `p(1 + t)`. -/
def shift1 : List ℤ → List ℤ
  | [] => []
  | c :: q => mulLin1 c (shift1 q)

lemma peval_mulLin1 (t : ℝ) : ∀ (r : List ℤ) (c : ℤ),
    peval (mulLin1 c r) t = c + (1 + t) * peval r t
  | [], c => by simp [mulLin1, peval]
  | a :: r, c => by
    simp only [mulLin1, peval, peval_mulLin1 t r]; push_cast; ring

lemma peval_shift1 (t : ℝ) : ∀ p, peval (shift1 p) t = peval p (1 + t)
  | [] => by simp [shift1, peval]
  | c :: q => by rw [shift1, peval_mulLin1, peval_shift1 t q, peval]

def checkT : List ℕ → List ℤ → Bool
  | [], p => decide (0 ≤ lb p)
  | m :: ms, p => decide (0 ≤ lb p) ||
    (checkT ms (halve (trunc m p)) && checkT ms (shift1 (halve (trunc m p))))

theorem checkT_sound : ∀ (ms : List ℕ) (p : List ℤ), checkT ms p = true →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ peval p t
  | [], p, h, t, h0, h1 => nonneg_of_lb p (of_decide_eq_true h) t h0 h1
  | m :: ms, p, h, t, h0, h1 => by
    rw [checkT, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact nonneg_of_lb p (of_decide_eq_true h) t h0 h1
    refine le_trans ?_ (trunc_le t h0 h1 m p)
    have half : ∀ s : ℝ, 0 ≤ peval (halve (trunc m p)) s → 0 ≤ peval (trunc m p) (s / 2) := by
      intro s hs
      have e := peval_halve s (trunc m p)
      have : 0 ≤ (2 : ℝ) ^ (trunc m p).length * peval (trunc m p) (s / 2) := by
        rw [← e]; positivity
      exact nonneg_of_mul_nonneg_right this (by positivity)
    rcases le_total t (1 / 2) with ht | ht
    · have := half (2 * t) (checkT_sound ms _ hl (2 * t) (by linarith) (by linarith))
      rwa [show 2 * t / 2 = t by ring] at this
    · have h2 := checkT_sound ms _ hr (2 * t - 1) (by linarith) (by linarith)
      rw [peval_shift1, show 1 + (2 * t - 1) = 2 * t by ring] at h2
      have := half (2 * t) h2
      rwa [show 2 * t / 2 = t by ring] at this

/-- The lengths kept at each depth. -/
def keep : List ℕ := 16 :: 12 :: 9 :: 7 :: 6 :: List.replicate 35 5

/-- `C ≥ D w_s` on window `s`. -/
def posF (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c : Cert) : Bool :=
  allBelow (fun s => checkT keep (hsub (wa win s) (wb win s - wa win s) DW
    (padd (cpoly d k e c) [-(c.D * c.wt s)]))) k

lemma posF_sound {d k e : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {c : Cert}
    (h : posF d k e DW win c = true) (hW : 0 < DW) {s : ℕ} (hs : s < k)
    (hab : wa win s < wb win s) (x : ℝ) (ha : (wa win s : ℝ) / DW ≤ x)
    (hb : x ≤ (wb win s : ℝ) / DW) : (c.D : ℝ) * c.wt s ≤ peval (cpoly d k e c) x := by
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  set a := wa win s
  set b := wb win s
  have hab' : (0 : ℝ) < b - a := by rw [sub_pos]; exact_mod_cast hab
  rw [div_le_iff₀ hW'] at ha
  rw [le_div_iff₀ hW'] at hb
  set t : ℝ := (DW * x - a) / (b - a) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) hab'.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one hab']; linarith
  set F := padd (cpoly d k e c) [-(c.D * c.wt s)] with hF
  have h1 := checkT_sound keep _ (of_allBelow h s hs) t t0 t1
  have e1 := peval_hsub a (b - a) DW hW'.ne' t F
  have ex : ((a : ℝ) + ((b - a : ℤ) : ℝ) * t) / DW = x := by
    rw [ht]; push_cast
    rw [mul_div_cancel₀ _ hab'.ne']
    field_simp
    ring
  rw [ex] at e1
  have h2 : 0 ≤ (DW : ℝ) ^ F.length * peval F x := by
    rw [← e1]; exact mul_nonneg hW'.le h1
  have h3 := nonneg_of_mul_nonneg_right h2 (pow_pos hW' _)
  rw [hF, peval_padd] at h3
  simp only [peval, mul_zero, add_zero, Int.cast_neg, Int.cast_mul] at h3
  linarith

/-! ### Certificates -/

/-- `cert_sum` (`RegularWindowGeneral`) with the positivity as a hypothesis. -/
theorem cert_sum_of_pos {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k e : ℕ} (h : Reg G d k e) (diag : ∀ x, defect G k x x = 0)
    (tr0 : ∀ i < k, t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0) (budget : Cert → ℤ)
    (hb : ∀ c : Cert, ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
      c.co i 3 * t3 G k e i) ≤ (budget c : ℝ))
    {DW : ℤ} {win : List (ℤ × ℤ)} (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Cert, 0 < c.D → signOK k c = true →
        (∀ s < k, ∀ x : ℝ, (wa win s : ℝ) / DW ≤ x → x ≤ (wb win s : ℝ) / DW →
          (c.D : ℝ) * c.wt s ≤ peval (cpoly d k e c) x) →
        certBase d e (Fintype.card V) c + budget c < c.limit * c.D →
          ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit := by
  obtain ⟨l, i0, hg, hS⟩ := exists_spectrum h
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  set a : ℕ → ℝ := fun s => (wa win s : ℝ) / DW with ha
  set b : ℕ → ℝ := fun s => (wb win s : ℝ) / DW with hb'
  set n := Fintype.card V with hn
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
  have total : ∑ s ∈ range k, N s + 1 = n := by
    have h1 := count (fun _ => 1)
    have h2 : ∀ v ∈ univ.erase i0, ∑ t ∈ range k,
        (1 : ℝ) * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = 1 := by
      intro v hv
      obtain ⟨s, -, -, c⟩ := only v hv (fun _ => 1)
      exact c
    rw [sum_congr rfl h2, sum_const, card_erase_of_mem (mem_univ i0), card_univ, ← hn,
      nsmul_eq_mul, mul_one] at h1
    simp only [one_mul] at h1
    have h3 : n - 1 = ∑ s ∈ range k, N s := by exact_mod_cast h1
    have : 0 < n := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  refine ⟨N, total, fun c hD hsign hpos hbound => ?_⟩
  have hk : 0 < k := W.pos
  have point : ∀ v ∈ univ.erase i0,
      ∑ s ∈ range k, ((c.D : ℝ) * c.wt s) * (if a s ≤ l v ∧ l v ≤ b s then 1 else 0) ≤
        peval (cpoly d k e c) (l v) := by
    intro v hv
    obtain ⟨s, hs, ⟨h1, h2⟩, one⟩ := only v hv (fun s => (c.D : ℝ) * c.wt s)
    rw [one]; exact hpos s hs (l v) h1 h2
  have sumineq := sum_le_sum point
  rw [count] at sumineq
  set L := c.c.length with hL
  -- the graph-dependent part of each row
  set T : ℕ → ℝ := fun i => (c.co i 0 : ℝ) * t0 G i + c.co i 1 * t1 G k i +
    c.co i 2 * t2 G k e i + c.co i 3 * t3 G k e i with hT
  set U : ℕ → ℝ := fun i => Fd d i * (c.co i 0 + e * c.co i 1 + ((e : ℝ) ^ 2 - e) * c.co i 2 +
    (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.co i 3) with hU
  have rhs : ∑ v ∈ univ.erase i0, peval (cpoly d k e c) (l v) =
      ∑ i ∈ range L, T i - ∑ i ∈ range L, U i := by
    have each : ∀ i ∈ range L, ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
        (c.co i 0 + c.co i 1 * (Gpoly d k).eval (l v) +
          c.co i 2 * ((Gpoly d k).eval (l v) ^ 2 - e) +
          c.co i 3 * ((Gpoly d k).eval (l v) ^ 3 - (2 * e - 1) * (Gpoly d k).eval (l v))) =
        T i - U i := by
      intro i _
      obtain ⟨s0, s1, s2, s3⟩ := hS i
      have split : ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
          (c.co i 0 + c.co i 1 * (Gpoly d k).eval (l v) +
            c.co i 2 * ((Gpoly d k).eval (l v) ^ 2 - e) +
            c.co i 3 * ((Gpoly d k).eval (l v) ^ 3 - (2 * e - 1) * (Gpoly d k).eval (l v))) =
          c.co i 0 * ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) +
          c.co i 1 * ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) * (Gpoly d k).eval (l v) +
          c.co i 2 * ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
            ((Gpoly d k).eval (l v) ^ 2 - e) +
          c.co i 3 * ∑ v ∈ univ.erase i0, (wp ℝ d i).eval (l v) *
            ((Gpoly d k).eval (l v) ^ 3 - (2 * e - 1) * (Gpoly d k).eval (l v)) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => by ring
      rw [split, s0, s1, s2, s3, hT, hU]
      ring
    simp only [peval_cpoly]
    rw [sum_comm, sum_congr rfl each, sum_sub_distrib]
  -- the rows `i ≥ k` contribute at most `0`
  have high : ∑ i ∈ range L, T i ≤ ∑ i ∈ range k, T i := by
    have pad : ∑ i ∈ range L, T i = ∑ i ∈ range (max L k), T i := by
      refine sum_subset (range_subset_range.mpr (le_max_left _ _)) fun i _ hi => ?_
      rw [mem_range, not_lt] at hi
      simp only [hT, c.co_of_le hi, Int.cast_zero, zero_mul, add_zero]
    rw [pad, ← sum_range_add_sum_Ico T (le_max_right L k)]
    refine add_le_of_nonpos_right (sum_nonpos fun i hi => ?_)
    rw [mem_Ico] at hi
    have iL : i < L := by omega
    have := of_allBelow hsign i iL
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at this
    simp only [decide_eq_true_eq] at this
    rcases this with c1 | ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩
    · omega
    have F := fun x y => walk_nonneg (G := G) i x y
    have p0 : 0 ≤ t0 G i := sum_nonneg fun x _ => F x x
    have p1 : 0 ≤ t1 G k i := tr_mul_nonneg F fun x y => def_nonneg x y
    have p2 : 0 ≤ t2 G k e i := tr_mul_nonneg F fun x y => T_nonneg h x y
    have p3 : 0 ≤ t3 G k e i := tr_mul_nonneg F fun x y => R_nonneg h diag x y
    have q0 := mul_nonpos_of_nonpos_of_nonneg (show (c.co i 0 : ℝ) ≤ 0 by exact_mod_cast c0) p0
    have q1 := mul_nonpos_of_nonpos_of_nonneg (show (c.co i 1 : ℝ) ≤ 0 by exact_mod_cast c1) p1
    have q2 := mul_nonpos_of_nonpos_of_nonneg (show (c.co i 2 : ℝ) ≤ 0 by exact_mod_cast c2) p2
    have q3 := mul_nonpos_of_nonpos_of_nonneg (show (c.co i 3 : ℝ) ≤ 0 by exact_mod_cast c3) p3
    simp only [hT]
    linarith
  have low : ∑ i ∈ range k, T i = c.co 0 0 * (n : ℝ) +
      ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
        c.co i 3 * t3 G k e i) := by
    have split : ∀ i ∈ range k, T i = (if i = 0 then (c.co i 0 : ℝ) * n else 0) +
        ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i + c.co i 3 * t3 G k e i) := by
      intro i hi
      simp only [hT, tr0 i (mem_range.mp hi), mul_ite, mul_zero]
      ring
    rw [sum_congr rfl split, sum_add_distrib, sum_ite_eq' (range k) 0,
      ite_eq_left (mem_range.mpr hk)]
  have base : (certBase d e n c : ℝ) = c.co 0 0 * (n : ℝ) - ∑ i ∈ range L, U i := by
    have Fz : ∀ i, Fd d i = (zeval (fpoly d i) d : ℝ) := fun i => by
      rw [Fd, ← peval_fpoly, show ((d : ℕ) : ℝ) = ((d : ℤ) : ℝ) by norm_cast, peval_intCast]
    rw [certBase, isum_eq, ← hL]
    push_cast
    congr 1
    exact sum_congr rfl fun i _ => by rw [hU]; simp only [Fz]
  have bud := hb c
  have final : (certBase d e n c : ℝ) + budget c < c.limit * c.D := by exact_mod_cast hbound
  have hD' : (0 : ℝ) < c.D := by exact_mod_cast hD
  have lhs : ∑ s ∈ range k, (c.D : ℝ) * c.wt s * N s =
      (c.D : ℝ) * ∑ s ∈ range k, (c.wt s : ℝ) * N s := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [lhs, rhs] at sumineq
  have : (c.D : ℝ) * ∑ s ∈ range k, (c.wt s : ℝ) * N s < c.D * c.limit := by
    rw [mul_comm (c.D : ℝ) c.limit]; linarith
  have := lt_of_mul_lt_mul_left this hD'.le
  exact_mod_cast this

/-- `certOK` with the faster positivity check. -/
def certOKF (d k e : ℕ) (n budget : ℤ) (DW : ℤ) (win : List (ℤ × ℤ)) (c : Cert) : Bool :=
  decide (0 < c.D) && signOK k c && posF d k e DW win c &&
    decide (certBase d e n c + budget < c.limit * c.D)

/-- `cert_sum` with the faster positivity check. -/
theorem cert_sum_fast {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k e : ℕ} (h : Reg G d k e) (diag : ∀ x, defect G k x x = 0)
    (tr0 : ∀ i < k, t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0) (budget : Cert → ℤ)
    (hb : ∀ c : Cert, ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
      c.co i 3 * t3 G k e i) ≤ (budget c : ℝ))
    {DW : ℤ} {win : List (ℤ × ℤ)} (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Cert,
        certOKF d k e (Fintype.card V) (budget c) DW win c = true →
          ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit := by
  obtain ⟨N, total, H⟩ := cert_sum_of_pos h diag tr0 budget hb hw
  refine ⟨N, total, fun c hc => ?_⟩
  unfold certOKF at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hD, hsign⟩, hpos⟩, hbound⟩ := hc
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  refine H c hD hsign (fun s hs x ha hb => posF_sound hpos hW hs ?_ x ha hb) hbound
  have := (div_lt_div_iff_of_pos_right hW').mp (W.lt s hs)
  exact_mod_cast this

/-- Two certificates with opposite weights that leave no integer; `ok` is the check of one. -/
def pairF (k : ℕ) (ok : Cert → Bool) (c₁ c₂ : Cert) : Bool :=
  ok c₁ && ok c₂ && allBelow (fun s => decide (c₂.wt s = -c₁.wt s)) k &&
    decide (c₁.limit + c₂.limit ≤ 1)

theorem false_of_pairF {k : ℕ} {ok : Cert → Bool} {c₁ c₂ : Cert} (hc : pairF k ok c₁ c₂ = true)
    (N : ℕ → ℕ) (H : ∀ c : Cert, ok c = true → ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit) :
    False := by
  unfold pairF at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h1, h2⟩, hopp⟩, hlim⟩ := hc
  have b1 := H c₁ h1
  have b2 := H c₂ h2
  have neg : ∑ s ∈ range k, c₂.wt s * (N s : ℤ) = -∑ s ∈ range k, c₁.wt s * (N s : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [of_decide_eq_true (of_allBelow hopp s (mem_range.mp hs)), neg_mul]
  omega

end LeapsInBounds.Proofs.RegularWindow
