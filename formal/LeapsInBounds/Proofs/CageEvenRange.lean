module

public import LeapsInBounds.Proofs.CageEvenCert
public import LeapsInBounds.Proofs.CageEvenMat
import Mathlib.Tactic

/-!
# Exclusion of small excesses at even girth by window certificates

A graph with `EvenExcess G d k eps sg` has the eigenvalues `d`, `-d`, and others whose squares lie in
the windows. These are symmetric to `0`, so the number in window `o` is an even number `2 N_o`, and
`∑ N_o + 1` is half the order.

* `exists_counts`: every certificate that is positive on windows for `e₀ ≥ eps` gives
  `D ∑ w_o N_o ≤ ubd d k e₀ eps c`.
* `not_pair`: two certificates with opposite weights exclude the excesses of a list.
* `not_cuts`: a list of certificates and an enumeration exclude the excesses of a list.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CageEven

open SimpleGraph Finset Polynomial LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularDefectOne

/-! ### The polynomials -/

lemma peval_flp (d : ℕ) (x : ℝ) : ∀ i,
    x ^ (i % 2) * peval (flp d i).1 (x ^ 2) = (wp ℝ d i).eval x ∧
      x ^ ((i + 1) % 2) * peval (flp d i).2 (x ^ 2) = (wp ℝ d (i + 1)).eval x
  | 0 => by simp [flp, peval, wp]
  | i + 1 => by
    obtain ⟨h1, h2⟩ := peval_flp d x i
    refine ⟨h2, ?_⟩
    show x ^ ((i + 1 + 1) % 2) * peval (padd (if i % 2 = 0 then 0 :: (flp d i).2 else (flp d i).2)
      (pscale (-((if i = 0 then d else d - 1 : ℕ) : ℤ)) (flp d i).1)) (x ^ 2) = _
    rw [wp, eval_sub, eval_mul, eval_mul, eval_X, eval_C, ← h1, ← h2, peval_padd, peval_pscale]
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [show (i + 1 + 1) % 2 = 0 by omega, show (i + 1) % 2 = 1 by omega, e, ite_eq_left rfl, peval]
      push_cast; ring
    · rw [show (i + 1 + 1) % 2 = 1 by omega, show (i + 1) % 2 = 0 by omega, e,
        ite_eq_right one_ne_zero]
      push_cast; ring

lemma peval_hl (d : ℕ) (x : ℝ) : ∀ k,
    x ^ ((k + 1) % 2) * peval (hl d k) (x ^ 2) = (Hp d k).eval x
  | 0 => by simp [hl, peval, Hp]
  | 1 => by simp [hl, peval, Hp]
  | k + 2 => by
    rw [hl, Hp, eval_add, ← peval_hl d x k, ← (peval_flp d x (k + 1)).1, peval_padd, fl,
      show (k + 2 + 1) % 2 = (k + 1) % 2 by omega, mul_add]

lemma peval_hsq (d k : ℕ) (x : ℝ) : peval (hsq d k) (x ^ 2) = (Hp d k).eval x ^ 2 := by
  rw [← peval_hl, hsq]
  split_ifs with h
  · rw [show (k + 1) % 2 = 0 by omega, peval_pmul]; ring
  · rw [show (k + 1) % 2 = 1 by omega, peval, peval_pmul]; push_cast; ring

lemma peval_lin (d : ℕ) (x : ℝ) : ∀ (cs : List ℤ) (i : ℕ), peval (lin d i cs) (x ^ 2) =
    ∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) * (wp ℝ d (2 * (i + j))).eval x
  | [], i => by simp [lin, peval]
  | c :: cs, i => by
    have h := (peval_flp d x (2 * i)).1
    rw [Nat.mul_mod_right, pow_zero, one_mul] at h
    rw [lin, peval_padd, peval_pscale, fl, h, peval_lin d x cs, List.length_cons, sum_range_succ',
      add_comm]
    simp [add_assoc, add_comm 1]

/-! ### The checks -/

lemma pos_of_posOn {W A B : ℤ} {F : List ℤ} (h : posOn W A B F = true) (hW : 0 < W) (hAB : A < B)
    (y : ℝ) (h1 : (A : ℝ) / W ≤ y) (h2 : y ≤ (B : ℝ) / W) : 0 < peval F y := by
  have := checkOn_sound hW hAB h y h1 h2
  rw [peval_padd, peval_pscale] at this
  simp only [peval, mul_zero, add_zero] at this
  push_cast at this
  exact pos_of_mul_pos_right (by linarith : 0 < (W : ℝ) ^ 2 * peval F y) (by positivity)

lemma peval_nonneg {t : ℝ} (ht : 0 ≤ t) : ∀ {p : List ℤ}, (∀ c ∈ p, 0 ≤ c) → 0 ≤ peval p t
  | [], _ => le_rfl
  | c :: q, h => by
    have h1 : (0 : ℝ) ≤ c := by exact_mod_cast h c (by simp)
    exact add_nonneg h1 (mul_nonneg ht (peval_nonneg ht fun c hc => h c (by simp [hc])))

lemma cov_sound {W : ℤ} (hW : 0 < W) {F : List ℤ} {y : ℝ} (hy : peval F y ≤ 0) :
    ∀ {ws : List (ℤ × ℤ)} {lo : ℤ}, cov W F lo ws = true → (lo : ℝ) / W ≤ y →
      ∃ o < ws.length, ((ws.getD o (0, 0)).1 : ℝ) / W ≤ y ∧ y ≤ ((ws.getD o (0, 0)).2 : ℝ) / W
  | [], lo, h, hlo => by
    exfalso
    have hW' : (0 : ℝ) < W := by exact_mod_cast hW
    rw [cov, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    have e := peval_hsub lo 1 W hW'.ne' (W * y - lo) F
    rw [show ((lo : ℝ) + ((1 : ℤ) : ℝ) * (W * y - lo)) / W = y by push_cast; field_simp; ring] at e
    have t0 : 0 ≤ W * y - lo := by rw [div_le_iff₀ hW'] at hlo; linarith
    have pos : 0 < peval (hsub lo 1 W F) (W * y - lo) := by
      rcases hp : hsub lo 1 W F with _ | ⟨c, q⟩
      · rw [hp] at h; simp at h
      · rw [hp] at h
        have h1 : (0 : ℝ) < c := by exact_mod_cast h.1
        have := peval_nonneg t0 (p := q) fun c hc => of_decide_eq_true (h.2 c (by simp [hc]))
        exact add_pos_of_pos_of_nonneg h1 (mul_nonneg t0 this)
    have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hW' F.length).le hy
    linarith [mul_pos hW' pos]
  | (a, b) :: ws, lo, h, hlo => by
    rw [cov, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases lt_or_ge y ((a : ℝ) / W) with ya | ya
    · exfalso
      have : lo < a := by
        have := (div_lt_div_iff_of_pos_right (by exact_mod_cast hW : (0 : ℝ) < W)).mp
          (hlo.trans_lt ya)
        exact_mod_cast this
      exact absurd hy (not_le.mpr
        (pos_of_posOn (h1.resolve_left (not_le.mpr this)) hW this y hlo ya.le))
    · rcases le_or_gt y ((b : ℝ) / W) with yb | yb
      · exact ⟨0, by simp, by simpa using ya, by simpa using yb⟩
      · obtain ⟨o, ho, h3⟩ := cov_sound hW hy h2 yb.le
        exact ⟨o + 1, by simpa using ho, by simpa using h3⟩

lemma posW_sound {W D : ℤ} (hW : 0 < W) {C : List ℤ} {y : ℝ} :
    ∀ {ws : List (ℤ × ℤ)} {w : List ℤ}, posW W C D ws w = true → ∀ o < ws.length,
      ((ws.getD o (0, 0)).1 : ℝ) / W ≤ y → y ≤ ((ws.getD o (0, 0)).2 : ℝ) / W →
        (D : ℝ) * w.getD o 0 ≤ peval C y
  | [], _, _, o, ho, _, _ => absurd ho (Nat.not_lt_zero _)
  | (a, b) :: ws, w, h, o, ho, h1, h2 => by
    rw [posW, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases o with _ | o
    · have := checkOn_sound hW h.1.1 h.1.2 y (by simpa using h1) (by simpa using h2)
      rw [peval_padd] at this
      simp only [peval, mul_zero, add_zero] at this
      push_cast at this
      rcases w with _ | ⟨c, w⟩ <;> simp at this ⊢ <;> linarith
    · have := posW_sound hW h.2 o (by simpa using ho) (by simpa using h1) (by simpa using h2)
      rcases w with _ | ⟨c, w⟩ <;> simpa using this

lemma le_bud : ∀ (b : List ℤ), 0 ≤ bud b ∧ ∀ j, b.getD j 0 ≤ bud b
  | [] => by simp [bud]
  | c :: b => by
    obtain ⟨h0, h1⟩ := le_bud b
    refine ⟨h0.trans (le_max_right _ _), fun j => ?_⟩
    rcases j with _ | j
    · exact le_max_left _ _
    · exact (by simpa using h1 j : _ ≤ bud b).trans (le_max_right _ _)

/-! ### The counts -/

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d k eps : ℕ}
  {sg : V → ℤ}

/-- **Theorem CE.** The windows hold the squares of all eigenvalues but `d` and `-d`; with `2 N_o` of
them in window `o`, every certificate bounds `∑ w_o N_o`. -/
theorem exists_counts {e₀ : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} (h : EvenExcess G d k eps sg)
    (hd : 1 ≤ d) (he : eps ≤ e₀) (hw : winOK d k e₀ DW win = true) : ∃ N : ℕ → ℕ,
      ∑ o ∈ range win.length, N o + 1 = half d k eps ∧ ∀ c, posOK d k e₀ DW win c = true →
        c.D * ∑ o ∈ range win.length, c.w.getD o 0 * (N o : ℤ) ≤ ubd d k e₀ eps c := by
  classical
  obtain ⟨l, i₀, i₁, hne, l₀, l₁, hl, symm, S0, S2⟩ := h.exists_spec hd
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
        have e1 : (eps : ℝ) ≤ e₀ := by exact_mod_cast he
        have e2 := sq_le_sq' (abs_le.mp (hx.trans e1)).1 (abs_le.mp (hx.trans e1)).2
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
  unfold posOK at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨hD, ha⟩, hb⟩, hpos⟩ := hC
  set α : ℝ → ℝ := fun x => peval (lin d 0 C.a) (x ^ 2) with hα
  set β : ℝ → ℝ := fun x => peval (lin d 1 C.b) (x ^ 2) with hβ
  set g : ℝ → ℝ := fun x => α x + β x * ((Hp d k).eval x ^ 2 - e₀) with hg
  have low : (C.D : ℝ) * ∑ o ∈ range r, (C.w.getD o 0 : ℝ) * c o ≤ ∑ j ∈ J, g (l j) := by
    have e1 : ∑ o ∈ range r, (C.w.getD o 0 : ℝ) * c o =
        ∑ j ∈ J, (C.w.getD (ix (l j ^ 2)) 0 : ℝ) := by
      rw [← sum_fiberwise_of_maps_to (g := fun j => ix (l j ^ 2)) (t := range r) fun j hj =>
        mem_range.mpr (ixJ j hj).1]
      refine sum_congr rfl fun o _ => ?_
      rw [sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2], sum_const, nsmul_eq_mul, mul_comm]
    rw [e1, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := posW_sound hW hpos _ (ixJ j hj).1 (ixJ j hj).2.1 (ixJ j hj).2.2
    rw [cpol, peval_padd, peval_pmul, peval_padd, peval_hsq] at this
    simp only [peval, mul_zero, add_zero] at this
    push_cast at this
    simpa only [hg, hα, hβ, sub_eq_add_neg] using this
  have sα : ∑ j, α (l j) = C.a.headD 0 * Fintype.card V := by
    simp only [hα, peval_lin, zero_add]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_congr rfl fun t ht => by rw [S0 t (by have := mem_range.mp ht; omega)]]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]
    rcases C.a with _ | ⟨a, as⟩ <;> simp
  have sβ : ∑ j, β (l j) = 0 := by
    simp only [hβ, peval_lin]
    rw [sum_comm]
    refine sum_eq_zero fun t ht => ?_
    rw [← mul_sum, S0 _ (by have := mem_range.mp ht; omega), ite_eq_right (by omega), mul_zero]
  have sβ2 : ∑ j, β (l j) * (Hp d k).eval (l j) ^ 2 =
      ∑ t ∈ range C.b.length, (C.b.getD t 0 : ℝ) * mt G k sg t +
        2 * β d * ((Hp d k).eval (d : ℝ) ^ 2 - eps ^ 2) := by
    simp only [hβ, peval_lin, sum_mul, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [mul_assoc, ← mul_sum]
    rw [add_comm 1 t, S2 t, Fd]
    ring
  have bm : ∑ t ∈ range C.b.length, (C.b.getD t 0 : ℝ) * mt G k sg t ≤
      bud C.b * (((eps : ℝ) ^ 2 - eps) * Fintype.card V) := by
    obtain ⟨b0, b1⟩ := le_bud C.b
    refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast b1 t : (C.b.getD t 0 : ℝ) ≤ bud C.b) (h.mt_nonneg t)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.sum_mt_le hd hb) (by exact_mod_cast b0)
  have up : ∑ j ∈ J, g (l j) ≤ C.a.headD 0 * Fintype.card V +
      bud C.b * (((eps : ℝ) ^ 2 - eps) * Fintype.card V) - 2 * α d -
        2 * β d * ((eps : ℝ) ^ 2 - e₀) := by
    have e1 : ∑ j, g (l j) = ∑ j, α (l j) + ∑ j, β (l j) * (Hp d k).eval (l j) ^ 2 -
        e₀ * ∑ j, β (l j) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [hg]; ring
    have e2 : g (-d) = g d := by
      simp only [hg, hα, hβ, neg_sq, Hp_neg, mul_pow, ← pow_mul, mul_comm k 2]
      simp
    rw [sumJ, e2, e1, sα, sβ, sβ2]
    simp only [hg]
    linarith
  have z : ∀ p : List ℤ, (zeval p ((d : ℤ) ^ 2) : ℝ) = peval p ((d : ℝ) ^ 2) := fun p => by
    rw [← peval_intCast]; push_cast; rfl
  have cc : ∑ o ∈ range r, (C.w.getD o 0 : ℝ) * c o =
      2 * ∑ o ∈ range r, (C.w.getD o 0 : ℝ) * N o := by
    rw [mul_sum]
    exact sum_congr rfl fun o ho => by rw [hN o ho]; push_cast; ring
  have fin := low.trans up
  rw [cc, n2] at fin
  have : ((C.D * ∑ o ∈ range r, C.w.getD o 0 * (N o : ℤ) : ℤ) : ℝ) ≤
      (ubd d k e₀ eps C : ℝ) := by
    rw [ubd]
    simp only [hα, hβ] at fin
    push_cast [z] at fin ⊢
    linarith
  exact_mod_cast this

lemma sum_le_div {e₀ : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {c : ECert}
    (hc : posOK d k e₀ DW win c = true) {Y U : ℤ} (h : c.D * Y ≤ U) : Y ≤ U / c.D := by
  unfold posOK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (Int.le_ediv_iff_mul_le hc.1.1.1).mpr (by rwa [mul_comm])

/-! ### Pairs -/

/-- **Exclusion by a pair of certificates.** -/
theorem not_pair {e₀ : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {es : List ℕ} {c₁ c₂ : ECert}
    (hd : 3 ≤ d) (_ : 3 ≤ k) (hw : winOK d k e₀ DW win = true)
    (h₁ : posOK d k e₀ DW win c₁ = true) (h₂ : posOK d k e₀ DW win c₂ = true)
    (hn : pairNo d k e₀ es c₁ c₂ = true) (he : eps ∈ es) (h : EvenExcess G d k eps sg) :
    False := by
  unfold pairNo at hn
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn
  have := hn.2 eps he
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  obtain ⟨N, -, H⟩ := exists_counts h (by omega) this.1 hw
  have b1 := sum_le_div h₁ (H c₁ h₁)
  have b2 := sum_le_div h₂ (H c₂ h₂)
  have neg : ∑ o ∈ range win.length, c₂.w.getD o 0 * (N o : ℤ) =
      -∑ o ∈ range win.length, c₁.w.getD o 0 * (N o : ℤ) := by
    rw [← sum_neg_distrib, hn.1]
    refine sum_congr rfl fun o _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases c₁.w[o]? with _ | x <;> simp
  omega

/-! ### Enumeration -/

lemma force_eq (f : ℤ → Bool) (x : ℤ) : force f x = f x := by
  rcases x with (_ | n) | (_ | n) <;> rfl

lemma fmap_eq {α : Type*} (g : α → List ℤ × ℤ) (f : List (List ℤ × ℤ) → Bool) :
    ∀ cs acc, fmap g f cs acc = f ((cs.map g).reverse ++ acc)
  | [], acc => by simp [fmap]
  | c :: cs, acc => by rw [fmap, force_eq, fmap_eq g f cs]; simp

lemma bnd_sound {f : ℤ → ℤ → Bool} {t : ℤ} : ∀ {cs : List (ℤ × ℤ)} {lo hi : ℤ},
    bnd f cs lo hi = true → lo ≤ t → t ≤ hi → (∀ p ∈ cs, p.1 * t ≤ p.2) →
      ∃ lo' hi', f lo' hi' = true ∧ lo' ≤ t ∧ t ≤ hi'
  | [], lo, hi, h, h1, h2, _ => ⟨lo, hi, h, h1, h2⟩
  | (a, b) :: cs, lo, hi, h, h1, h2, H => by
    have hab : a * t ≤ b := H (a, b) (by simp)
    have H' : ∀ p ∈ cs, p.1 * t ≤ p.2 := fun p hp => H p (by simp [hp])
    rw [bnd] at h
    simp only [force_eq] at h
    split_ifs at h with p1 p2 p3 p4
    · exact bnd_sound h h1 ((Int.le_ediv_iff_mul_le p1).mpr (by rwa [mul_comm])) H'
    · exact bnd_sound h h1 h2 H'
    · refine bnd_sound h ?_ h2 H'
      have : -t ≤ b / -a := (Int.le_ediv_iff_mul_le (by omega)).mpr (by rwa [neg_mul_neg, mul_comm])
      omega
    · exact bnd_sound h h1 h2 H'
    · have : a = 0 := by omega
      rw [this, zero_mul] at hab
      rw [Bool.or_eq_true, decide_eq_true_eq] at h
      exact bnd_sound (h.resolve_left (by omega)) h1 h2 H'

lemma allFrom_sound {f : ℤ → Bool} : ∀ {n : ℕ} {lo : ℤ}, allFrom f n lo = true →
    ∀ v, lo ≤ v → v < lo + n → f v = true
  | 0, lo, _, v, h1, h2 => by omega
  | n + 1, lo, h, v, h1, h2 => by
    rw [allFrom, force_eq, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact allFrom_sound h.2 v (by omega) (by omega)

lemma nosol_sound : ∀ (r : ℕ) (cs : List (List ℤ × ℤ)) (s : ℤ), nosol r cs s = true →
    ∀ N : ℕ → ℤ, (∀ o, 0 ≤ N o) → ∑ o ∈ range (r + 2), N o = s →
      (∀ c ∈ cs, ∑ o ∈ range (r + 2), c.1.getD o 0 * N o ≤ c.2) → False
  | 0, cs, s, h, N, h0, hs, H => by
    simp only [sum_range_succ, sum_range_zero, zero_add] at hs H
    rw [nosol] at h
    have n0 := h0 0
    have n1 := h0 1
    obtain ⟨lo, hi, h1, h2, h3⟩ := bnd_sound (t := N 0) h n0 (by omega) fun p hp => by
      obtain ⟨⟨w, L⟩, hc, rfl⟩ := List.mem_map.mp hp
      have := H _ hc
      rw [← hs]
      rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp at this ⊢ <;> linarith
    have := of_decide_eq_true h1
    omega
  | r + 1, cs, s, h, N, h0, hs, H => by
    rw [sum_range_succ'] at hs
    simp only [sum_range_succ' _ (r + 2)] at H
    rw [nosol] at h
    have rest : 0 ≤ ∑ o ∈ range (r + 2), N (o + 1) := sum_nonneg fun o _ => h0 _
    obtain ⟨lo, hi, h1, h2, h3⟩ := bnd_sound (t := N 0) h (h0 0) (by omega) fun p hp => by
      obtain ⟨⟨w, L⟩, hc, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hc, hz⟩ := List.mem_filter.mp hc
      have := H _ hc
      rcases w with _ | ⟨a, w⟩
      · simpa using this
      · have z : ∀ o, w.getD o 0 = 0 := fun o => by
          rw [List.getD_eq_getElem?_getD]
          rcases hw : w[o]? with _ | x
          · rfl
          · simpa using List.all_eq_true.mp hz x (List.mem_of_getElem? hw)
        simp only [List.getD_cons_succ, List.getD_cons_zero, z, zero_mul, sum_const_zero,
          zero_add] at this
        exact this
    have h4 := allFrom_sound h1 (N 0) h2 (by omega)
    rw [force_eq, fmap_eq] at h4
    refine nosol_sound r _ _ h4 (fun o => N (o + 1)) (fun o => h0 _) (by omega) fun c hc => ?_
    rw [List.append_nil, List.mem_reverse] at hc
    obtain ⟨⟨w, L⟩, hm, rfl⟩ := List.mem_map.mp hc
    have := H _ hm
    rcases w with _ | ⟨a, w⟩ <;> simp at this ⊢ <;> linarith

/-- All certificates of the list are positive on the windows. -/
def AllPos (d k e₀ : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) : List ECert → Prop
  | [] => True
  | c :: cs => posOK d k e₀ DW win c = true ∧ AllPos d k e₀ DW win cs

lemma AllPos.of_mem {e₀ : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {c : ECert} :
    ∀ {cs : List ECert}, AllPos d k e₀ DW win cs → c ∈ cs → posOK d k e₀ DW win c = true
  | [], _, hc => by simp at hc
  | a :: cs, hp, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp.1
    · exact of_mem hp.2 hc

/-- **Exclusion by a list of certificates and an enumeration.** -/
theorem not_cuts {e₀ r : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {es : List ℕ} {cs : List ECert}
    (hd : 3 ≤ d) (_ : 3 ≤ k) (hw : winOK d k e₀ DW win = true) (hr : win.length = r + 2)
    (hp : AllPos d k e₀ DW win cs) (hn : cutsNo d k e₀ r es cs = true) (he : eps ∈ es)
    (h : EvenExcess G d k eps sg) : False := by
  unfold cutsNo at hn
  have := List.all_eq_true.mp hn eps he
  rw [Bool.and_eq_true, decide_eq_true_eq, fmap_eq, force_eq] at this
  obtain ⟨N, total, H⟩ := exists_counts h (by omega) this.1 hw
  rw [hr] at total H
  refine nosol_sound r _ _ this.2 (fun o => N o) (fun o => Int.natCast_nonneg _) ?_ fun c hc => ?_
  · rw [← total]; push_cast; ring
  · rw [List.append_nil, List.mem_reverse] at hc
    obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hc
    exact sum_le_div (hp.of_mem hm) (H c (hp.of_mem hm))

end LeapsInBounds.Proofs.CageEven
