module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# Window certificates with a third moment for regular graphs of even girth (Theorem CE3)

`EvenExcess G d k eps sg`, `A` the adjacency matrix, `F i = wp ℝ d i`, `H = Hp d k`, and
`B = P - H(A)` (`Bm`: symmetric, 0/1, row sums `eps`). Let `p = (k + 1) % 2`: the indices
`i = p + 2j < k` are those with `i ≡ k - 1 (mod 2)`, and `P₃ (u) = u³ - (2 eps - 1) u`.

* `trace_walk_Bm`: `tr (F i (A) B) = 0` for these `i` (where `F i (A)` is not `0`, `H(A)` is `1`).
* `trace_B13`: `tr (q(A) B)` and `tr (q(A) B³)` through `tr (q(A) H(A))`, `tr (q(A) H(A)³)`,
  `q (d)` and `q (-d)`.
* `exists_spec3`: `exists_spec` (`CageEvenMat`), and for these `i`
  `∑ F i (l) H (l) (H (l)² - (2 eps - 1)) ≤ 2 F i (d) (eps (eps-1)² + H(d)³ - (2 eps - 1) H(d))`
  over all eigenvalues `l` (the difference is `tr (F i (A) B³) ≥ 0`). Without `d` and `-d` this
  is `∑ F i (l) P₃ (-H (l)) ≥ -2 F i (d) eps (eps-1)²` (S3).
* `TCert`, `cpol3`, `ubd3`, `posOK3`: a certificate of Theorem CE (`ECert`) with a third column
  `∑ c_j F (p + 2j) P₃ (-H)`, all `c_j ≤ 0`; `exists_counts3` (Theorem CE3 with `rho = 0`).
* `not_pair3`, `not_cuts3`: the excess `eps` is excluded by a pair of certificates or by cuts.
* `lower_of_prior_even`: a proved bound `n(d, 2k) ≥ M + E₀` and the exclusion of the excesses
  `E₀ ≤ 2 eps ≤ E` give `n(d, 2k) ≥ M + E + 2` (`egirth_eq`: a graph with `EvenExcess` and
  `eps < (d-1)^k` has girth `2k`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageEvenThree

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectOne
  LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.CageWindow
  LeapsInBounds.Proofs.CageEven

/-! ### Certificates -/

/-- `y ^ p` for `p ≤ 1`. -/
def ypw (p : ℕ) : List ℤ := if p = 1 then [0, 1] else [1]

/-- `∑ c_j fl (i + 2j)`. -/
def linp (d : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: cs => padd (pscale c (fl d i)) (linp d (i + 2) cs)

/-- A certificate of Theorem CE (`base`) and the coefficients `c_0, c_1, …` of the third column
`F (p + 2j) P₃ (-H)`, `p = (k + 1) % 2`. -/
structure TCert where
  base : ECert
  c : List ℤ

/-- At `y = x²`: `∑ c_j F (p + 2j) (x) · H (x) (H (x)² - (2e - 1))`. -/
def tpol (d k e : ℕ) (cs : List ℤ) : List ℤ :=
  pmul (pmul (ypw ((k + 1) % 2)) (linp d ((k + 1) % 2) cs))
    (pmul (hl d k) (padd (hsq d k) [-(2 * (e : ℤ) - 1)]))

/-- `C = ∑ a_i F (2i) + ∑ b_i F (2i) (H² - e) + ∑ c_j F (p + 2j) P₃ (-H)`. -/
def cpol3 (d k e : ℕ) (t : TCert) : List ℤ :=
  padd (cpol d k e t.base) (pscale (-1) (tpol d k e t.c))

/-- The bound of `t` for the excess `e`: `ubd` and `-e (e-1)² ∑ c_j F (p + 2j) (d)`. -/
def ubd3 (d k e : ℕ) (t : TCert) : ℤ :=
  ubd d k e e t.base - (e : ℤ) * ((e : ℤ) - 1) ^ 2 * (d : ℤ) ^ ((k + 1) % 2) *
    zeval (linp d ((k + 1) % 2) t.c) ((d : ℤ) ^ 2)

/-- `C ≥ D w_o` on window `o`, all `c_j ≤ 0`, and the lengths. -/
def posOK3 (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (t : TCert) : Bool :=
  decide (0 < t.base.D) && decide (t.base.a.length ≤ k) && decide (2 * t.base.b.length < k) &&
    decide ((k + 1) % 2 + 2 * t.c.length ≤ k + 1) && t.c.all (fun x => decide (x ≤ 0)) &&
    posW DW (cpol3 d k e t) t.base.D win t.base.w

/-- Two certificates with opposite weights and no integer between their bounds. -/
def pairNo3 (d k e : ℕ) (c₁ c₂ : TCert) : Bool :=
  decide (c₂.base.w = c₁.base.w.map Neg.neg) &&
    decide (ubd3 d k e c₁ / c₁.base.D + ubd3 d k e c₂ / c₂.base.D < 0)

/-- No numbers `N_o ≥ 0` (`r + 2` windows) with the right sum satisfy all certificates. -/
def cutsNo3 (d k e r : ℕ) (cs : List TCert) : Bool :=
  fmap (fun c => (c.base.w, ubd3 d k e c / c.base.D)) (fun l => force (nosol r l) (half d k e - 1))
    cs []

/-! ### The polynomials -/

lemma peval_ypw {p : ℕ} (hp : p < 2) (x : ℝ) : peval (ypw p) (x ^ 2) = x ^ p * x ^ p := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · simp [ypw, peval]
  · simp [ypw, peval]; ring

lemma peval_linp (d : ℕ) (x : ℝ) : ∀ (cs : List ℤ) (i : ℕ),
    x ^ (i % 2) * peval (linp d i cs) (x ^ 2) =
      ∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) * (wp ℝ d (i + 2 * j)).eval x
  | [], i => by simp [linp, peval]
  | c :: cs, i => by
    have h := (peval_flp d x i).1
    have ih := peval_linp d x cs (i + 2)
    rw [show (i + 2) % 2 = i % 2 by omega] at ih
    have e : ∀ j, i + 2 * (j + 1) = i + 2 + 2 * j := fun j => by ring
    rw [linp, peval_padd, peval_pscale, mul_add, fl, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, mul_zero, add_zero, e]
    rw [← h]
    ring

lemma peval_tpol (d k e : ℕ) (cs : List ℤ) (x : ℝ) : peval (tpol d k e cs) (x ^ 2) =
    (∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) * (wp ℝ d ((k + 1) % 2 + 2 * j)).eval x) *
      ((Hp d k).eval x * ((Hp d k).eval x ^ 2 - (2 * e - 1))) := by
  have h1 := peval_linp d x cs ((k + 1) % 2)
  rw [Nat.mod_mod] at h1
  rw [tpol, peval_pmul, peval_pmul, peval_pmul, peval_padd, peval_hsq,
    peval_ypw (Nat.mod_lt _ two_pos), ← h1, ← peval_hl d x k]
  simp only [peval]
  push_cast
  ring

/-- For `i ≡ k - 1 (mod 2)`, `F i (x) H (x) (H (x)² - a)` is even. -/
lemma FQ_neg (d k i : ℕ) (hi : i % 2 = (k + 1) % 2) (a x : ℝ) :
    (wp ℝ d i).eval (-x) * ((Hp d k).eval (-x) * ((Hp d k).eval (-x) ^ 2 - a)) =
      (wp ℝ d i).eval x * ((Hp d k).eval x * ((Hp d k).eval x ^ 2 - a)) := by
  rw [wp_neg, Hp_neg]
  have h1 : (-1 : ℝ) ^ i * (-1) ^ k = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
  have h2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rcases neg_one_pow_eq_or ℝ k with e | e <;> rw [e] <;> norm_num
  linear_combination (-((wp ℝ d i).eval x * (Hp d k).eval x *
    (((-1 : ℝ) ^ k) ^ 2 * (Hp d k).eval x ^ 2 - a))) * h1 +
      ((wp ℝ d i).eval x * (Hp d k).eval x * (Hp d k).eval x ^ 2) * h2

/-! ### The third moment of `B` -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d k eps : ℕ} {sg : V → ℤ}

lemma walkNum_le_hnum (x y : V) : ∀ k i, i < k → i % 2 = (k + 1) % 2 →
    walkNum G i x y ≤ hnum G k x y
  | 0, i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | 1, i, hi, _ => by
    obtain rfl : i = 0 := by omega
    simp [hnum]
  | k + 2, i, hi, hp => by
    rw [hnum]
    rcases (by omega : i = k + 1 ∨ i < k) with rfl | h
    · omega
    · have := walkNum_le_hnum x y k i h (by omega)
      omega

/-- `tr (F i (A) B) = 0` for `i < k`, `i ≡ k - 1 (mod 2)`. -/
lemma trace_walk_Bm (h : EvenExcess G d k eps sg) {i : ℕ} (hi : i < k)
    (hp : i % 2 = (k + 1) % 2) : (walkMat G ℝ i * Bm G k sg).trace = 0 := by
  rw [tr_mul_eq]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  simp only [walkMat, Matrix.of_apply]
  rcases Nat.eq_zero_or_pos (walkNum G i x y) with e | e
  · rw [e, Nat.cast_zero, zero_mul]
  · have h0 := (hnum_le x y k).trans (h.sum_walkNum_le x y)
    have h1 : hnum G k x y = 1 := by
      have := walkNum_le_hnum (G := G) x y k i hi hp
      omega
    have h2 : Bm G k sg y x ≤ 0 := by
      rw [h.Bm_symm y x]
      have e1 : (sg x * sg y = 1 ∨ sg x * sg y = -1) := by
        rcases h.sg_one x with a | a <;> rcases h.sg_one y with b | b <;> simp [a, b]
      simp only [Bm, Matrix.of_apply, h1]
      rcases e1 with a | a <;> rcases neg_one_pow_eq_or ℝ k with b | b <;> rw [a, b] <;> norm_num
    rcases h.Bm_cases y x with b | b
    · rw [b, mul_zero]
    · linarith

lemma BBB_nonneg (h : EvenExcess G d k eps sg) (x y : V) :
    0 ≤ (Bm G k sg * Bm G k sg * Bm G k sg) x y :=
  sum_nonneg fun z _ => mul_nonneg (h.BB_nonneg x z)
    (by rcases h.Bm_cases z y with e | e <;> simp [e])

/-- `tr (q(A) B)` and `tr (q(A) B³)`. -/
lemma trace_B13 (h : EvenExcess G d k eps sg) (hd : 1 ≤ d) (q : ℝ[X]) :
    (aeval (G.adjMatrix ℝ) q * Bm G k sg).trace =
        -(aeval (G.adjMatrix ℝ) (q * Hp d k)).trace +
          (Fintype.card V : ℝ) / 2 * (q.eval (d : ℝ) - (-1) ^ k * q.eval (-(d : ℝ))) ∧
      (aeval (G.adjMatrix ℝ) q * (Bm G k sg * Bm G k sg * Bm G k sg)).trace =
        -(aeval (G.adjMatrix ℝ) (q * Hp d k ^ 3)).trace +
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 2 / 8 -
            3 * (Fintype.card V : ℝ) * (Hp d k).eval (d : ℝ) / 4 +
              3 * (Hp d k).eval (d : ℝ) ^ 2 / 2) *
            (q.eval (d : ℝ) - (-1) ^ k * q.eval (-(d : ℝ))) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set s : V → ℝ := fun x => (sg x : ℝ) with hs
  set o : V → ℝ := fun _ => 1 with ho
  set H := aeval (G.adjMatrix ℝ) (Hp d k) with hH
  set c := (Hp d k).eval (d : ℝ) with hc
  have ss : s ⬝ᵥ s = n := by
    have : ∀ x, s x * s x = 1 := fun x => by
      simp only [hs]; exact_mod_cast h.sg_sq x
    simp [dotProduct, this, hn]
  have oo : o ⬝ᵥ o = n := by simp [ho, dotProduct, hn]
  have os : o ⬝ᵥ s = 0 := by simpa [ho, dotProduct] using h.sum_sg hd
  have so : s ⬝ᵥ o = 0 := by rw [dotProduct_comm, os]
  have Hs : Hᵀ = H := by
    rw [hH, aeval_Hp h.regular]; ext x y; simp [hnum_comm x y]
  have H1 : H *ᵥ o = c • o := aeval_mulVec_eigen h.eig_one _
  have H2 : H *ᵥ s = (-(-1) ^ k * c) • s := by
    have := aeval_mulVec_eigen h.eig_sg (Hp d k)
    rwa [Hp_neg] at this
  have B : Bm G k sg = (1 / 2 : ℝ) • vecMulVec o o - ((-1) ^ k / 2 : ℝ) • vecMulVec s s - H := by
    rw [hH, aeval_Hp h.regular]
    ext x y
    simp only [Bm, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.of_apply,
      smul_eq_mul, hs, ho]
    push_cast; ring
  have BB : Bm G k sg * Bm G k sg = H * H + (n / 4 - c) • (vecMulVec o o + vecMulVec s s) := by
    rw [B]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_vecs H1,
      mul_vecs H2, vecs_mul Hs H1, vecs_mul Hs H2, vecMulVec_mul_vecMulVec, ss, oo, os, so,
      zero_smul, vecMulVec_zero, vecMulVec_smul]
    rcases neg_one_pow_eq_or ℝ k with e | e <;> rw [e] <;> module
  have BBB : Bm G k sg * Bm G k sg * Bm G k sg = -(H * (H * H)) +
      (n ^ 2 / 8 - 3 * n * c / 4 + 3 * c ^ 2 / 2) • vecMulVec o o +
      (-(-1) ^ k * (n ^ 2 / 8 - 3 * n * c / 4 + 3 * c ^ 2 / 2)) • vecMulVec s s := by
    rw [BB, B]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      mul_vecs H1, mul_vecs H2, vecs_mul Hs H1, vecs_mul Hs H2, vecMulVec_mul_vecMulVec, ss, oo, os,
      so, zero_smul, vecMulVec_zero, vecMulVec_smul]
    rcases neg_one_pow_eq_or ℝ k with e | e <;> rw [e] <;> module
  have F1 := mul_vecs (aeval_mulVec_eigen h.eig_one q)
  have F2 := mul_vecs (aeval_mulVec_eigen h.eig_sg q)
  refine ⟨?_, ?_⟩
  · rw [B, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, F1, F2, trace_sub,
      trace_sub, trace_smul, trace_smul, trace_smul, trace_smul, trace_vecMulVec, trace_vecMulVec,
      ss, oo, map_mul (aeval (G.adjMatrix ℝ)) q (Hp d k)]
    simp only [smul_eq_mul]
    ring
  · rw [BBB, Matrix.mul_add, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, F1,
      F2, trace_add, trace_add, trace_neg, trace_smul, trace_smul, trace_smul, trace_smul,
      trace_vecMulVec, trace_vecMulVec, ss, oo, map_mul (aeval (G.adjMatrix ℝ)) q (Hp d k ^ 3),
      map_pow, pow_three]
    simp only [smul_eq_mul]
    ring

/-! ### The spectrum -/

/-- **The spectrum and the sums**, with the third moment. -/
theorem exists_spec3 (h : EvenExcess G d k eps sg) (hd : 1 ≤ d) :
    ∃ (l : V → ℝ) (i₀ i₁ : V), i₀ ≠ i₁ ∧ l i₀ = d ∧ l i₁ = -d ∧
    (∀ j, j ≠ i₀ → j ≠ i₁ → l j ^ 2 ≠ d ^ 2 ∧ |(Hp d k).eval (l j)| ≤ eps) ∧
    (∀ f : ℝ → ℝ, ∑ j, f (l j) = ∑ j, f (-l j)) ∧
    (∀ i < k, ∑ j, (wp ℝ d (2 * i)).eval (l j) = if i = 0 then (Fintype.card V : ℝ) else 0) ∧
    (∀ i, ∑ j, (wp ℝ d (2 * (i + 1))).eval (l j) * (Hp d k).eval (l j) ^ 2 =
      mt G k sg i + 2 * Fd d (2 * (i + 1)) * ((Hp d k).eval (d : ℝ) ^ 2 - eps ^ 2)) ∧
    ∀ i < k, i % 2 = (k + 1) % 2 →
      ∑ j, (wp ℝ d i).eval (l j) *
          ((Hp d k).eval (l j) * ((Hp d k).eval (l j) ^ 2 - (2 * eps - 1))) ≤
        2 * Fd d i * (eps * (eps - 1) ^ 2 + (Hp d k).eval (d : ℝ) ^ 3 -
          (2 * eps - 1) * (Hp d k).eval (d : ℝ)) := by
  have : Nonempty V := h.conn.nonempty
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have As : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := G.isSymm_adjMatrix
  have hA : (G.adjMatrix ℝ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, As]
  -- the eigenvalues `d` and `-d` are simple
  have con : ∀ v : V → ℝ, G.adjMatrix ℝ *ᵥ v = (d : ℝ) • v → ∃ t : ℝ, v = t • fun _ => 1 := by
    intro v hv
    obtain ⟨x⟩ := this
    exact ⟨v x, by ext y; simp [const_of_eigen h.conn h.regular hv y x]⟩
  have sq : ∀ x, (sg x : ℝ) * sg x = 1 := fun x => by exact_mod_cast h.sg_sq x
  obtain ⟨i₀, hi₀⟩ := card_eq_one.mp (one_eigen hA (by simp) h.eig_one con)
  obtain ⟨i₁, hi₁⟩ := card_eq_one.mp (one_eigen hA sq h.eig_sg fun v hv => by
    obtain ⟨t, ht⟩ := con (fun x => sg x * v x) (by
      ext x
      have e := congrFun hv x
      rw [adjMatrix_mulVec_apply] at e ⊢
      rw [sum_congr rfl (g := fun y => -(sg x : ℝ) * v y) fun y hy => by
        rw [h.sg_adj x y ((mem_neighborFinset _ _ _).mp hy)]; push_cast; ring, ← mul_sum, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
    refine ⟨t, ?_⟩
    ext x
    have e := congrFun ht x
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at e ⊢
    rw [← e, mul_right_comm, sq, one_mul])
  have m₀ : ∀ j, hA.eigenvalues j = d ↔ j = i₀ := fun j => by
    simpa using congrArg (j ∈ ·) hi₀
  have m₁ : ∀ j, hA.eigenvalues j = -d ↔ j = i₁ := fun j => by
    simpa using congrArg (j ∈ ·) hi₁
  refine ⟨hA.eigenvalues, i₀, i₁, ?_, (m₀ i₀).mpr rfl, (m₁ i₁).mpr rfl, fun j h0 h1 => ?_,
    sum_symm hA fun m hm => ?_, fun i hi => ?_, fun i => ?_, fun i hi hp => ?_⟩
  · rintro e
    have := (m₀ i₀).mpr rfl
    rw [(m₁ i₀).mpr e] at this
    linarith
  · have n0 := fun e => h0 ((m₀ j).mp e)
    have n1 := fun e => h1 ((m₁ j).mp e)
    refine ⟨fun e => (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim n0 n1, ?_⟩
    have ev := hA.mulVec_eigenvectorBasis j
    set v : V → ℝ := ⇑(hA.eigenvectorBasis j) with hv
    have v0 : v ≠ 0 := fun e =>
      hA.eigenvectorBasis.orthonormal.ne_zero j (by ext x; exact congrFun e x)
    have o0 := orth_eigen As h.eig_one ev n0
    have o1 := orth_eigen As h.eig_sg ev n1
    have Hv := aeval_mulVec_eigen ev (Hp d k)
    rw [aeval_Hp h.regular] at Hv
    have := abs_le_of_row (A := Bm G k sg) (r := eps) (l := -(Hp d k).eval (hA.eigenvalues j))
      (fun x y => by rcases h.Bm_cases x y with e | e <;> simp [e]) (h.Bm_row hd) v0 (by
        ext x
        have e := congrFun Hv x
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          one_mul] at e o0 o1 ⊢
        rw [neg_mul, ← e, ← sub_eq_zero, sub_neg_eq_add, ← sum_add_distrib]
        have t : ∀ y, Bm G k sg x y * v y + hnum G k x y * v y =
            1 / 2 * v y - (-1) ^ k * sg x / 2 * (sg y * v y) := fun y => by
          simp only [Bm, Matrix.of_apply]; push_cast; ring
        rw [sum_congr rfl fun y _ => t y, sum_sub_distrib, ← mul_sum, ← mul_sum, o0, o1]
        ring)
    rwa [abs_neg] at this
  · -- odd powers of `A` have trace `0`
    have semi : SemiconjBy (diagonal fun x => (sg x : ℝ)) (G.adjMatrix ℝ) (-G.adjMatrix ℝ) := by
      ext x y
      rw [diagonal_mul, neg_mul, Matrix.neg_apply, mul_diagonal, adjMatrix_apply]
      split_ifs with a
      · rw [h.sg_adj x y a]; push_cast; ring
      · simp
    have e := semi.pow_right m
    rw [hm.neg_pow] at e
    refine sum_eq_zero fun x _ => ?_
    have e1 := congrFun (congrFun e.eq x) x
    rw [diagonal_mul, neg_mul, Matrix.neg_apply, mul_diagonal] at e1
    have : (sg x : ℝ) ≠ 0 := fun c => by simpa [c] using sq x
    rw [Matrix.diag_apply]
    exact (mul_eq_zero.mp (show (sg x : ℝ) * (G.adjMatrix ℝ ^ m) x x = 0 by linarith)).resolve_left
      this
  · rw [← trace_aeval_eigenvalues hA, aeval_wp h.regular, Matrix.trace]
    simp only [Matrix.diag_apply, walkMat, Matrix.of_apply]
    split_ifs with h0
    · subst h0; simp [walkNum_zero]
    · exact sum_eq_zero fun x _ => by
        rw [walkNum_self h.girth' (by omega) (by omega) x, Nat.cast_zero]
  · have e := h.trace_BB hd (wp ℝ d (2 * (i + 1)))
    rw [trace_aeval_eigenvalues hA, aeval_wp h.regular, wp_neg, h.card_eq hd,
      Even.neg_one_pow (even_two_mul _)] at e
    simp only [eval_mul, eval_pow] at e
    rw [CageEven.mt, e, Fd]
    ring
  · -- the third moment
    have e1 := trace_aeval_eigenvalues hA
      (wp ℝ d i * (Hp d k * (Hp d k ^ 2 - C (2 * (eps : ℝ) - 1))))
    simp only [eval_mul, eval_sub, eval_pow, eval_C] at e1
    rw [← e1]
    have e2 : wp ℝ d i * (Hp d k * (Hp d k ^ 2 - C (2 * (eps : ℝ) - 1))) =
        wp ℝ d i * Hp d k ^ 3 - (2 * (eps : ℝ) - 1) • (wp ℝ d i * Hp d k) := by
      rw [smul_eq_C_mul]; ring
    rw [e2, map_sub, map_smul, trace_sub, trace_smul, smul_eq_mul]
    obtain ⟨t1, t3⟩ := trace_B13 h hd (wp ℝ d i)
    rw [aeval_wp h.regular, trace_walk_Bm h hi hp] at t1
    rw [aeval_wp h.regular] at t3
    have r0 : 0 ≤ (walkMat G ℝ i * (Bm G k sg * Bm G k sg * Bm G k sg)).trace :=
      tr_mul_nonneg (walk_nonneg i) (BBB_nonneg h)
    have hs : (-1 : ℝ) ^ k * (-1) ^ i = -1 := by
      rw [← pow_add]; exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    have hF : (wp ℝ d i).eval (d : ℝ) - (-1) ^ k * (wp ℝ d i).eval (-(d : ℝ)) =
        2 * (wp ℝ d i).eval (d : ℝ) := by
      rw [wp_neg, ← mul_assoc, hs]; ring
    rw [hF] at t1 t3
    have hn := h.card_eq hd
    rw [hn] at t1 t3
    unfold Fd
    have key : (aeval (G.adjMatrix ℝ) (wp ℝ d i * Hp d k ^ 3)).trace -
        (2 * (eps : ℝ) - 1) * (aeval (G.adjMatrix ℝ) (wp ℝ d i * Hp d k)).trace =
        2 * (wp ℝ d i).eval (d : ℝ) * (eps * (eps - 1) ^ 2 + (Hp d k).eval (d : ℝ) ^ 3 -
          (2 * eps - 1) * (Hp d k).eval (d : ℝ)) -
          (walkMat G ℝ i * (Bm G k sg * Bm G k sg * Bm G k sg)).trace := by
      linear_combination t3 - (2 * (eps : ℝ) - 1) * t1
    linarith

/-! ### The counts -/

/-- **Theorem CE3** (`rho = 0`): the windows hold the squares of all eigenvalues but `d` and `-d`;
with `2 N_o` of them in window `o`, every certificate with a third column bounds `∑ w_o N_o`. -/
theorem exists_counts3 {DW : ℤ} {win : List (ℤ × ℤ)} (h : EvenExcess G d k eps sg)
    (hd : 1 ≤ d) (hw : winOK d k eps DW win = true) : ∃ N : ℕ → ℕ,
      ∑ o ∈ range win.length, N o + 1 = half d k eps ∧ ∀ c, posOK3 d k eps DW win c = true →
        c.base.D * ∑ o ∈ range win.length, c.base.w.getD o 0 * (N o : ℤ) ≤ ubd3 d k eps c := by
  classical
  obtain ⟨l, i₀, i₁, hne, l₀, l₁, hl, symm, S0, S2, S3⟩ := exists_spec3 h hd
  unfold winOK at hw
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hW, hw0⟩, hcov⟩ := hw
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  set W : ℕ → ℝ → Prop := fun o y =>
    ((win.getD o (0, 0)).1 : ℝ) / DW ≤ y ∧ y ≤ ((win.getD o (0, 0)).2 : ℝ) / DW with hWd
  set r := win.length with hr
  have n2 : Fintype.card V = 2 * half d k eps := by rw [h.card, mooreE, half]; ring
  -- the window of the square of an eigenvalue
  have ex : ∀ y : ℝ, ∃ o, ∀ x : ℝ, x ^ 2 = y → |(Hp d k).eval x| ≤ eps → o < r ∧ W o y := by
    intro y
    by_cases hy : ∃ x : ℝ, x ^ 2 = y ∧ |(Hp d k).eval x| ≤ eps
    · obtain ⟨x, rfl, hx⟩ := hy
      obtain ⟨o, ho, h1⟩ := cov_sound (y := x ^ 2) hW (by
        have e2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
        rw [peval_padd, peval_hsq]; simp only [peval]; push_cast; linarith) hcov
        (by simpa using sq_nonneg x)
      exact ⟨o, fun _ _ _ => ⟨ho, h1⟩⟩
    · exact ⟨0, fun x h1 h2 => absurd ⟨x, h1, h2⟩ hy⟩
  choose ix hix using ex
  set J := (univ.erase i₀).erase i₁ with hJ
  have memJ : ∀ j, j ∈ J ↔ j ≠ i₀ ∧ j ≠ i₁ := fun j => by simp [hJ, and_comm]
  have ixJ : ∀ j ∈ J, ix (l j ^ 2) < r ∧ W (ix (l j ^ 2)) (l j ^ 2) := fun j hj =>
    hix _ (l j) rfl (hl j ((memJ j).mp hj).1 ((memJ j).mp hj).2).2
  have sumJ : ∀ f : ℝ → ℝ, ∑ j ∈ J, f (l j) = ∑ j, f (l j) - f d - f (-d) := fun f => by
    rw [hJ, sum_erase_eq_sub (mem_erase.mpr ⟨hne.symm, mem_univ _⟩), sum_erase_eq_sub (mem_univ _),
      l₀, l₁]
  set c : ℕ → ℕ := fun o => #{j ∈ J | ix (l j ^ 2) = o} with hc
  have total : ∑ o ∈ range r, c o + 2 = Fintype.card V := by
    rw [← card_eq_sum_card_fiberwise (f := fun j => ix (l j ^ 2)) fun j hj =>
        mem_coe.mpr (mem_range.mpr (ixJ j hj).1), hJ,
      card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ]
    have := (one_lt_card_iff.mpr ⟨i₀, i₁, mem_univ _, mem_univ _, hne⟩)
    rw [card_univ] at this
    omega
  -- the number in each window is even
  have even_pos : ∀ o < r, o ≠ 0 → Even (c o) := by
    intro o ho h0
    have w0 : 0 < (win.getD o (0, 0)).1 := by
      obtain ⟨o, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have ho' : o < win.tail.length := by rw [List.length_tail]; omega
      have := of_decide_eq_true (List.all_eq_true.mp hw0 _ (List.getElem_mem ho'))
      rw [List.getElem_tail] at this
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
    set f : ℝ → ℝ := fun x => if x ^ 2 ≠ d ^ 2 ∧ ix (x ^ 2) = o ∧ 0 < x then 1 else 0 with hf
    have e1 : (c o : ℝ) = ∑ j, (f (l j) + f (-l j)) := by
      show ((#{j ∈ J | ix (l j ^ 2) = o} : ℕ) : ℝ) = _
      rw [card_filter, Nat.cast_sum, ← sum_subset (subset_univ J)]
      · refine sum_congr rfl fun j hj => ?_
        have j1 := (hl j ((memJ j).mp hj).1 ((memJ j).mp hj).2).1
        by_cases hjo : ix (l j ^ 2) = o
        · have := (ixJ j hj).2.1
          rw [hjo] at this
          have p : 0 < l j ^ 2 := lt_of_lt_of_le (div_pos (by exact_mod_cast w0) hW') this
          have : l j ≠ 0 := fun e => by rw [e] at p; norm_num at p
          rcases lt_or_gt_of_ne this with q | q
          · simp [hf, hjo, j1, q, q.le]
          · simp [hf, hjo, j1, q, q.le]
        · simp [hf, hjo]
      · intro j _ hj
        have : l j ^ 2 = d ^ 2 := by
          rw [memJ, not_and_or, not_not, not_not] at hj
          rcases hj with rfl | rfl
          · rw [l₀]
          · rw [l₁, neg_sq]
        simp [hf, this]
    rw [sum_add_distrib, ← symm f, hf, sum_boole, ← two_mul] at e1
    exact (by exact_mod_cast e1 : c o = 2 * _) ▸ even_two_mul _
  have even_all : ∀ o < r, Even (c o) := by
    intro o ho
    rcases eq_or_ne o 0 with rfl | h0
    · have e1 := add_sum_erase (range r) c (mem_range.mpr ho)
      have e2 : Even (∑ o ∈ (range r).erase 0, c o) := even_sum _ fun o hs =>
        even_pos o (mem_range.mp (mem_of_mem_erase hs)) (ne_of_mem_erase hs)
      have e3 : Even (∑ o ∈ range r, c o) := ⟨half d k eps - 1, by omega⟩
      rw [← e1, Nat.even_add] at e3
      exact e3.mpr e2
    · exact even_pos o ho h0
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ o ∈ range r, c o = 2 * N o := ⟨fun o => c o / 2, fun o ho =>
    (Nat.two_mul_div_two_of_even (even_all o (mem_range.mp ho))).symm⟩
  refine ⟨N, ?_, fun C hC => ?_⟩
  · rw [sum_congr rfl hN, ← mul_sum, n2] at total
    omega
  -- a certificate
  unfold posOK3 at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨hD, ha⟩, hb⟩, hlen⟩, hneg⟩, hpos⟩ := hC
  have cneg : ∀ t, (C.c.getD t 0 : ℝ) ≤ 0 := fun t => by
    have : C.c.getD t 0 ≤ 0 := by
      rw [List.getD_eq_getElem?_getD]
      rcases hx : C.c[t]? with _ | x
      · simp
      · simpa using List.all_eq_true.mp hneg x (List.mem_of_getElem? hx)
    exact_mod_cast this
  set α : ℝ → ℝ := fun x => peval (lin d 0 C.base.a) (x ^ 2) with hα
  set β : ℝ → ℝ := fun x => peval (lin d 1 C.base.b) (x ^ 2) with hβ
  set τ : ℝ → ℝ := fun x => peval (tpol d k eps C.c) (x ^ 2) with hτ
  set g0 : ℝ → ℝ := fun x => α x + β x * ((Hp d k).eval x ^ 2 - eps) with hg0
  have low : (C.base.D : ℝ) * ∑ o ∈ range r, (C.base.w.getD o 0 : ℝ) * c o ≤
      ∑ j ∈ J, g0 (l j) - ∑ j ∈ J, τ (l j) := by
    have e1 : ∑ o ∈ range r, (C.base.w.getD o 0 : ℝ) * c o =
        ∑ j ∈ J, (C.base.w.getD (ix (l j ^ 2)) 0 : ℝ) := by
      rw [← sum_fiberwise_of_maps_to (g := fun j => ix (l j ^ 2)) (t := range r) fun j hj =>
        mem_range.mpr (ixJ j hj).1]
      refine sum_congr rfl fun o _ => ?_
      rw [sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2], sum_const, nsmul_eq_mul, mul_comm]
    rw [e1, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have := posW_sound hW hpos _ (ixJ j hj).1 (ixJ j hj).2.1 (ixJ j hj).2.2
    rw [cpol3, peval_padd, peval_pscale, cpol, peval_padd, peval_pmul, peval_padd,
      peval_hsq] at this
    simp only [peval, mul_zero, add_zero] at this
    push_cast at this
    simp only [hg0, hα, hβ, hτ]
    linarith
  have sα : ∑ j, α (l j) = C.base.a.headD 0 * Fintype.card V := by
    simp only [hα, peval_lin, zero_add]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_congr rfl fun t ht => by rw [S0 t (by have := mem_range.mp ht; omega)]]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]
    rcases C.base.a with _ | ⟨a, as⟩ <;> simp
  have sβ : ∑ j, β (l j) = 0 := by
    simp only [hβ, peval_lin]
    rw [sum_comm]
    refine sum_eq_zero fun t ht => ?_
    rw [← mul_sum, S0 _ (by have := mem_range.mp ht; omega), ite_eq_right (by omega), mul_zero]
  have sβ2 : ∑ j, β (l j) * (Hp d k).eval (l j) ^ 2 =
      ∑ t ∈ range C.base.b.length, (C.base.b.getD t 0 : ℝ) * mt G k sg t +
        2 * β d * ((Hp d k).eval (d : ℝ) ^ 2 - eps ^ 2) := by
    simp only [hβ, peval_lin, sum_mul, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [mul_assoc, ← mul_sum]
    rw [add_comm 1 t, S2 t, Fd]
    ring
  have bm : ∑ t ∈ range C.base.b.length, (C.base.b.getD t 0 : ℝ) * mt G k sg t ≤
      bud C.base.b * (((eps : ℝ) ^ 2 - eps) * Fintype.card V) := by
    obtain ⟨b0, b1⟩ := le_bud C.base.b
    refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast b1 t : (C.base.b.getD t 0 : ℝ) ≤ bud C.base.b) (h.mt_nonneg t)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.sum_mt_le hd hb) (by exact_mod_cast b0)
  have up : ∑ j ∈ J, g0 (l j) ≤ C.base.a.headD 0 * Fintype.card V +
      bud C.base.b * (((eps : ℝ) ^ 2 - eps) * Fintype.card V) - 2 * α d -
        2 * β d * ((eps : ℝ) ^ 2 - eps) := by
    have e1 : ∑ j, g0 (l j) = ∑ j, α (l j) + ∑ j, β (l j) * (Hp d k).eval (l j) ^ 2 -
        eps * ∑ j, β (l j) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [hg0]; ring
    have e2 : g0 (-d) = g0 d := by
      simp only [hg0, hα, hβ, neg_sq, Hp_neg, mul_pow, ← pow_mul, mul_comm k 2]
      simp
    rw [sumJ, e2, e1, sα, sβ, sβ2]
    simp only [hg0]
    linarith
  -- the third column
  have τeq : ∀ x, τ x = ∑ t ∈ range C.c.length, (C.c.getD t 0 : ℝ) *
      ((wp ℝ d ((k + 1) % 2 + 2 * t)).eval x *
        ((Hp d k).eval x * ((Hp d k).eval x ^ 2 - (2 * eps - 1)))) := fun x => by
    simp only [hτ, peval_tpol, sum_mul]
    exact sum_congr rfl fun t _ => by ring
  have sall : ∑ t ∈ range C.c.length, (C.c.getD t 0 : ℝ) * (2 * Fd d ((k + 1) % 2 + 2 * t) *
      (eps * (eps - 1) ^ 2 + (Hp d k).eval (d : ℝ) ^ 3 - (2 * eps - 1) * (Hp d k).eval (d : ℝ))) ≤
      ∑ j, τ (l j) := by
    simp only [τeq]
    rw [sum_comm]
    refine sum_le_sum fun t ht => ?_
    rw [← mul_sum]
    have := mem_range.mp ht
    exact mul_le_mul_of_nonpos_left (S3 _ (by omega) (by omega)) (cneg t)
  have τd : τ d = ∑ t ∈ range C.c.length, (C.c.getD t 0 : ℝ) * (Fd d ((k + 1) % 2 + 2 * t) *
      ((Hp d k).eval (d : ℝ) * ((Hp d k).eval (d : ℝ) ^ 2 - (2 * eps - 1)))) := by
    rw [τeq]; rfl
  have τn : τ (-d) = τ d := by
    rw [τeq, τeq]
    exact sum_congr rfl fun t _ => by rw [FQ_neg d k ((k + 1) % 2 + 2 * t) (by omega)]
  have sτ : 2 * ((eps : ℝ) * (eps - 1) ^ 2) *
      ∑ t ∈ range C.c.length, (C.c.getD t 0 : ℝ) * Fd d ((k + 1) % 2 + 2 * t) ≤
      ∑ j ∈ J, τ (l j) := by
    rw [sumJ, τn, τd]
    have : ∑ t ∈ range C.c.length, (C.c.getD t 0 : ℝ) * (2 * Fd d ((k + 1) % 2 + 2 * t) *
        (eps * (eps - 1) ^ 2 + (Hp d k).eval (d : ℝ) ^ 3 -
          (2 * eps - 1) * (Hp d k).eval (d : ℝ))) =
        2 * ((eps : ℝ) * (eps - 1) ^ 2) *
          ∑ t ∈ range C.c.length, (C.c.getD t 0 : ℝ) * Fd d ((k + 1) % 2 + 2 * t) +
        2 * ∑ t ∈ range C.c.length, (C.c.getD t 0 : ℝ) * (Fd d ((k + 1) % 2 + 2 * t) *
          ((Hp d k).eval (d : ℝ) * ((Hp d k).eval (d : ℝ) ^ 2 - (2 * eps - 1)))) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    linarith
  have Fs : ∑ t ∈ range C.c.length, (C.c.getD t 0 : ℝ) * Fd d ((k + 1) % 2 + 2 * t) =
      (d : ℝ) ^ ((k + 1) % 2) * peval (linp d ((k + 1) % 2) C.c) ((d : ℝ) ^ 2) := by
    have := peval_linp d (d : ℝ) C.c ((k + 1) % 2)
    rw [Nat.mod_mod] at this
    rw [this]
    rfl
  have z : ∀ p : List ℤ, (zeval p ((d : ℤ) ^ 2) : ℝ) = peval p ((d : ℝ) ^ 2) := fun p => by
    rw [← peval_intCast]; push_cast; rfl
  have cc : ∑ o ∈ range r, (C.base.w.getD o 0 : ℝ) * c o =
      2 * ∑ o ∈ range r, (C.base.w.getD o 0 : ℝ) * N o := by
    rw [mul_sum]
    exact sum_congr rfl fun o ho => by rw [hN o ho]; push_cast; ring
  rw [Fs] at sτ
  have fin := low.trans (by linarith [up, sτ] : ∑ j ∈ J, g0 (l j) - ∑ j ∈ J, τ (l j) ≤
    C.base.a.headD 0 * Fintype.card V + bud C.base.b * (((eps : ℝ) ^ 2 - eps) * Fintype.card V) -
      2 * α d - 2 * β d * ((eps : ℝ) ^ 2 - eps) - 2 * ((eps : ℝ) * (eps - 1) ^ 2) *
        ((d : ℝ) ^ ((k + 1) % 2) * peval (linp d ((k + 1) % 2) C.c) ((d : ℝ) ^ 2)))
  rw [cc, n2] at fin
  have : ((C.base.D * ∑ o ∈ range r, C.base.w.getD o 0 * (N o : ℤ) : ℤ) : ℝ) ≤
      (ubd3 d k eps C : ℝ) := by
    rw [ubd3, ubd]
    simp only [hα, hβ] at fin
    push_cast [z] at fin ⊢
    linarith
  exact_mod_cast this

lemma sum_le_div3 {DW : ℤ} {win : List (ℤ × ℤ)} {c : TCert}
    (hc : posOK3 d k eps DW win c = true) {Y U : ℤ} (h : c.base.D * Y ≤ U) :
    Y ≤ U / c.base.D := by
  unfold posOK3 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (Int.le_ediv_iff_mul_le hc.1.1.1.1.1).mpr (by rwa [mul_comm])

/-! ### Exclusion -/

/-- **Exclusion of the excess `eps` by a pair of certificates.** -/
theorem not_pair3 {DW : ℤ} {win : List (ℤ × ℤ)} {c₁ c₂ : TCert} (hd : 1 ≤ d)
    (hw : winOK d k eps DW win = true) (h₁ : posOK3 d k eps DW win c₁ = true)
    (h₂ : posOK3 d k eps DW win c₂ = true) (hn : pairNo3 d k eps c₁ c₂ = true)
    (h : EvenExcess G d k eps sg) : False := by
  unfold pairNo3 at hn
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hn
  obtain ⟨N, -, H⟩ := exists_counts3 h hd hw
  have b1 := sum_le_div3 h₁ (H c₁ h₁)
  have b2 := sum_le_div3 h₂ (H c₂ h₂)
  have neg : ∑ o ∈ range win.length, c₂.base.w.getD o 0 * (N o : ℤ) =
      -∑ o ∈ range win.length, c₁.base.w.getD o 0 * (N o : ℤ) := by
    rw [← sum_neg_distrib, hn.1]
    refine sum_congr rfl fun o _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases c₁.base.w[o]? with _ | x <;> simp
  omega

/-- All certificates of the list are positive on the windows. -/
def AllPos3 (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) : List TCert → Prop
  | [] => True
  | c :: cs => posOK3 d k e DW win c = true ∧ AllPos3 d k e DW win cs

lemma AllPos3.of_mem {e : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {c : TCert} :
    ∀ {cs : List TCert}, AllPos3 d k e DW win cs → c ∈ cs → posOK3 d k e DW win c = true
  | [], _, hc => by simp at hc
  | a :: cs, hp, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp.1
    · exact of_mem hp.2 hc

/-- **Exclusion of the excess `eps` by a list of certificates and an enumeration.** -/
theorem not_cuts3 {r : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {cs : List TCert} (hd : 1 ≤ d)
    (hw : winOK d k eps DW win = true) (hr : win.length = r + 2)
    (hp : AllPos3 d k eps DW win cs) (hn : cutsNo3 d k eps r cs = true)
    (h : EvenExcess G d k eps sg) : False := by
  unfold cutsNo3 at hn
  rw [fmap_eq, force_eq] at hn
  obtain ⟨N, total, H⟩ := exists_counts3 h hd hw
  rw [hr] at total H
  refine nosol_sound r _ _ hn (fun o => N o) (fun o => Int.natCast_nonneg _) ?_ fun c hc => ?_
  · rw [← total]; push_cast; ring
  · rw [List.append_nil, List.mem_reverse] at hc
    obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hc
    exact sum_le_div3 (hp.of_mem hm) (H c (hp.of_mem hm))

/-! ### From a proved bound to a larger one -/

lemma sg_walk (h : EvenExcess G d k eps sg) {u v : V} (w : G.Walk u v) :
    sg v = (-1) ^ w.length * sg u := by
  induction w with
  | nil => simp
  | cons hadj p ih => rw [Walk.length_cons, ih, h.sg_adj _ _ hadj, pow_succ]; ring

/-- A graph with `EvenExcess` and `eps < (d-1)^k` has girth exactly `2k`: it has no odd cycle,
and with girth `2k + 2` it would have at least `M(d, 2k + 2)` vertices. -/
lemma egirth_eq (h : EvenExcess G d k eps sg) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hs : eps < (d - 1) ^ k) : G.egirth = ((2 * k : ℕ) : ℕ∞) := by
  have : Nonempty V := h.conn.nonempty
  have odd_no : G.egirth ≠ ((2 * k + 1 : ℕ) : ℕ∞) := by
    intro e
    have cyc : ¬ G.IsAcyclic := by rw [← egirth_eq_top, e]; exact ENat.natCast_ne_top _
    obtain ⟨a, w, -, hw⟩ := G.exists_egirth_eq_length.mpr cyc
    have len : w.length = 2 * k + 1 := by rw [e] at hw; exact_mod_cast hw.symm
    have := sg_walk h w
    rw [len, Odd.neg_one_pow ⟨k, rfl⟩] at this
    rcases h.sg_one a with x | x <;> omega
  have big_no : ¬ ((2 * k + 1 : ℕ) : ℕ∞) < G.egirth := by
    intro hg
    obtain ⟨u⟩ := this
    obtain ⟨v, hv⟩ : ∃ v, G.Adj u v := by
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < #(G.neighborFinset u) by
        rw [card_neighborFinset_eq_degree, h.regular.degree_eq]; omega)
      exact ⟨v, (G.mem_neighborFinset _ _).mp hv⟩
    have t := card_tree hd h.regular hv k hg
    have := card_le_univ (ends G u k ∪ ends G v k)
    rw [t, h.card, mooreE, mooreE, sum_range_succ] at this
    omega
  have le : G.egirth ≤ ((2 * k : ℕ) : ℕ∞) := by
    by_contra hc
    replace hc := not_le.mp hc
    have h1 : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth := by
      have := Order.add_one_le_of_lt hc
      exact_mod_cast this
    rcases h1.lt_or_eq with h2 | h2
    · exact big_no h2
    · exact odd_no h2.symm
  have lt := h.girth
  obtain ⟨g, hg⟩ : ∃ g : ℕ, G.egirth = g :=
    ⟨G.egirth.toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) le)).symm⟩
  rw [hg] at le lt ⊢
  have a1 : 2 * k - 1 < g := by exact_mod_cast lt
  have a2 : g ≤ 2 * k := by exact_mod_cast le
  have : g = 2 * k := by omega
  rw [this]

/-- **A proved bound `n(d, 2k) ≥ M + E₀` and the exclusion of the even excesses `E₀ ≤ 2 eps ≤ E`
give `n(d, 2k) ≥ M + E + 2`.** -/
theorem lower_of_prior_even (d k E₀ E N₀ N : ℕ) (hd : 3 ≤ d) (hk : 3 ≤ k) (hE : Even E)
    (hs : 4 * k * (E + 1) < mooreE d k) (hN₀ : N₀ = mooreE d k + E₀)
    (hN : N = mooreE d k + E + 2) (hE₀ : E₀ ≤ 2 * (d - 1) ^ k)
    (prior : Cage.LowerBound d (2 * k) N₀)
    (h : ∀ eps, E₀ ≤ 2 * eps → 2 * eps ≤ E → ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
      (sg : Fin m → ℤ), EvenExcess G d k eps sg → False) : Cage.LowerBound d (2 * k) N :=
  lower_of_no_evenExcess d k E N hd hk hE hs hN fun eps heps m G _ sg hx => by
    by_cases hlt : 2 * eps < E₀
    · have hm : m < N₀ := by
        have := hx.card
        rw [Fintype.card_fin] at this
        omega
      have reg : ∀ v, (G.neighborSet v).ncard = d := fun v => by
        rw [ncard_neighborSet_eq_degree]; exact hx.regular.degree_eq v
      exact prior m hm G (And.intro reg (egirth_eq hx (by omega) (by omega) (by omega)))
    · exact h eps (by omega) heps m G sg hx

end LeapsInBounds.Proofs.CageEvenThree
