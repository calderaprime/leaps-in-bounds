module

public import LeapsInBounds.Proofs.CageEvenThree
import Mathlib.Tactic

/-!
# Window certificates with walk rows for regular graphs of even girth (Theorem CEW)

Theorem CE3 (`CageEvenThree`) uses `m_i = tr (F i (A) (B² - eps)) ≥ 0` for the even `i < k` only.
But `F i (A)` counts the non-backtracking walks of length `i`, and `B² - eps` has no negative
entry, so `m_i ≥ 0` for **every** `i` (`mt_nonneg`), and for `k ≤ i < 2k` the trace of `F i (A)` is
still `0`. Hence a certificate may also have terms `b_i F i (H² - eps)` with `k ≤ i < 2k`, `i` even
(walk rows), if `b_i ≤ 0`; the formula for the bound (`ubd3`) stays the same.

* `posOKW`: the conditions on a certificate (`TCert`); `b` may now have up to `k - 1` entries
  `b_2, b_4, …`, and those with `2 (t + 1) ≥ k` are not positive.
* `exists_countsW` (**Theorem CEW**), `not_pairW`, `not_cutsW`: as in `CageEvenThree`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageEvenWalk

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectOne
  LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.CageWindow
  LeapsInBounds.Proofs.CageEven LeapsInBounds.Proofs.CageEvenThree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d k eps : ℕ} {sg : V → ℤ}

/-- `C ≥ D w_o` on window `o`, all `c_j ≤ 0`, the lengths, and `b_i ≤ 0` for the walk rows. -/
def posOKW (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (t : TCert) : Bool :=
  decide (0 < t.base.D) && decide (t.base.a.length ≤ k) && decide (t.base.b.length < k) &&
    decide ((k + 1) % 2 + 2 * t.c.length ≤ k + 1) && t.c.all (fun x => decide (x ≤ 0)) &&
    posW DW (cpol3 d k e t) t.base.D win t.base.w &&
    (List.range t.base.b.length).all fun i => decide (2 * (i + 1) < k) || decide (t.base.b.getD i 0 ≤ 0)

/-- **Theorem CEW**: the windows hold the squares of all eigenvalues but `d` and `-d`; with `2 N_o`
of them in window `o`, every certificate with walk rows bounds `∑ w_o N_o`. -/
theorem exists_countsW {DW : ℤ} {win : List (ℤ × ℤ)} (h : EvenExcess G d k eps sg)
    (hd : 1 ≤ d) (hw : winOK d k eps DW win = true) : ∃ N : ℕ → ℕ,
      ∑ o ∈ range win.length, N o + 1 = half d k eps ∧ ∀ c, posOKW d k eps DW win c = true →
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
  unfold posOKW at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨hD, ha⟩, hb⟩, hlen⟩, hneg⟩, hpos⟩, hwalk⟩ := hC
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
    -- the walk rows, `k ≤ 2 (t + 1)`, count for nothing; the others as in Theorem CE
    have each : ∀ t ∈ range C.base.b.length, (C.base.b.getD t 0 : ℝ) * mt G k sg t ≤
        if t < (k - 1) / 2 then (bud C.base.b : ℝ) * mt G k sg t else 0 := by
      intro t ht
      split_ifs with q
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast b1 t) (h.mt_nonneg t)
      · have := List.all_eq_true.mp hwalk t (List.mem_range.mpr (mem_range.mp ht))
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        have neg : C.base.b.getD t 0 ≤ 0 := this.resolve_left (by omega)
        exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg) (h.mt_nonneg t)
    refine (sum_le_sum each).trans ?_
    rw [← sum_filter]
    have sub : (range C.base.b.length).filter (fun t => t < (k - 1) / 2) ⊆ range ((k - 1) / 2) :=
      fun t ht => mem_range.mpr (mem_filter.mp ht).2
    refine (sum_le_sum_of_subset_of_nonneg sub fun t _ _ =>
      mul_nonneg (by exact_mod_cast b0) (h.mt_nonneg t)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.sum_mt_le hd (by omega)) (by exact_mod_cast b0)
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

lemma sum_le_divW {DW : ℤ} {win : List (ℤ × ℤ)} {c : TCert}
    (hc : posOKW d k eps DW win c = true) {Y U : ℤ} (h : c.base.D * Y ≤ U) :
    Y ≤ U / c.base.D := by
  unfold posOKW at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (Int.le_ediv_iff_mul_le hc.1.1.1.1.1.1).mpr (by rwa [mul_comm])

/-! ### Exclusion -/

/-- **Exclusion of the excess `eps` by a pair of certificates.** -/
theorem not_pairW {DW : ℤ} {win : List (ℤ × ℤ)} {c₁ c₂ : TCert} (hd : 1 ≤ d)
    (hw : winOK d k eps DW win = true) (h₁ : posOKW d k eps DW win c₁ = true)
    (h₂ : posOKW d k eps DW win c₂ = true) (hn : pairNo3 d k eps c₁ c₂ = true)
    (h : EvenExcess G d k eps sg) : False := by
  unfold pairNo3 at hn
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hn
  obtain ⟨N, -, H⟩ := exists_countsW h hd hw
  have b1 := sum_le_divW h₁ (H c₁ h₁)
  have b2 := sum_le_divW h₂ (H c₂ h₂)
  have neg : ∑ o ∈ range win.length, c₂.base.w.getD o 0 * (N o : ℤ) =
      -∑ o ∈ range win.length, c₁.base.w.getD o 0 * (N o : ℤ) := by
    rw [← sum_neg_distrib, hn.1]
    refine sum_congr rfl fun o _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases c₁.base.w[o]? with _ | x <;> simp
  omega

/-- All certificates of the list are positive on the windows. -/
def AllPosW (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) : List TCert → Prop
  | [] => True
  | c :: cs => posOKW d k e DW win c = true ∧ AllPosW d k e DW win cs

lemma AllPosW.of_mem {e : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {c : TCert} :
    ∀ {cs : List TCert}, AllPosW d k e DW win cs → c ∈ cs → posOKW d k e DW win c = true
  | [], _, hc => by simp at hc
  | a :: cs, hp, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp.1
    · exact of_mem hp.2 hc

/-- **Exclusion of the excess `eps` by a list of certificates and an enumeration.** -/
theorem not_cutsW {r : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {cs : List TCert} (hd : 1 ≤ d)
    (hw : winOK d k eps DW win = true) (hr : win.length = r + 2)
    (hp : AllPosW d k eps DW win cs) (hn : cutsNo3 d k eps r cs = true)
    (h : EvenExcess G d k eps sg) : False := by
  unfold cutsNo3 at hn
  rw [fmap_eq, force_eq] at hn
  obtain ⟨N, total, H⟩ := exists_countsW h hd hw
  rw [hr] at total H
  refine nosol_sound r _ _ hn (fun o => N o) (fun o => Int.natCast_nonneg _) ?_ fun c hc => ?_
  · rw [← total]; push_cast; ring
  · rw [List.append_nil, List.mem_reverse] at hc
    obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hc
    exact sum_le_divW (hp.of_mem hm) (H c (hp.of_mem hm))

end LeapsInBounds.Proofs.CageEvenWalk
