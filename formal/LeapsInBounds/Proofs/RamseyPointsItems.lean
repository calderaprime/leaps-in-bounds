import LeapsInBounds.Proofs.RamseyPointsSound
import Mathlib.Tactic.LinearCombination

/-!
# The terms of a certificate are nonnegative, and forbidden colorings do not occur
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

section Base
variable {V : Type} [DecidableEq V] {r b : ℕ} {col : V → V → Fin r} {S : Finset V}

/-- The colors as numbers. -/
def num (col : V → V → Fin r) (a c : V) : ℕ := (col a c).val

omit [DecidableEq V] in
lemma num_lt (col : V → V → Fin r) (a c : V) : num col a c < r := (col a c).isLt

omit [DecidableEq V] in
lemma at_lst (d : V) : ∀ {b : ℕ} (z : Fin b → V) (i : Fin b), at' d (lst z) i = z i
  | 0, _, i => i.elim0
  | b + 1, z, i => by
    rw [lst, at', length_lst]
    induction i using Fin.lastCases with
    | last => rw [ite_eq_left_iff.2 fun h => absurd (Fin.val_last b) h]
    | cast i =>
      rw [ite_eq_right_iff.2 fun h => absurd h (by simpa using i.isLt.ne)]
      exact at_lst d (Fin.init z) i

lemma digit_lst (z : Fin b → V) (u : V) (i : Fin b) :
    digit r (patt r (num col) (lst z) u) i = num col (z i) u := by
  rw [digit_patt (num_lt col) u u _ _ (by rw [length_lst]; exact i.isLt), at_lst]

lemma colOf_lst (sym : ∀ x y, col x y = col y x) (z : Fin b → V) {i j : Fin b} (h : i ≠ j) :
    colOf r (root r (num col) (lst z)) i j = num col (z i) (z j) := by
  rw [colOf_eq (num_lt col) (fun a c => by rw [num, sym]; rfl) (z i) (fun e => h (Fin.ext e))
    (by rw [length_lst]; exact i.isLt) (by rw [length_lst]; exact j.isLt), at_lst, at_lst]

/-- The colors prescribed by `t`. -/
def topt (r b t : ℕ) (i : Fin b) : Option (Fin r) :=
  if h : digit (r + 1) t i < r then some ⟨_, h⟩ else none

lemma topt_some {t : ℕ} {i : Fin b} {c : Fin r} :
    topt r b t i = some c ↔ digit (r + 1) t i = c.val := by
  unfold topt
  split_ifs with h
  · rw [Option.some_inj, Fin.ext_iff]
  · constructor
    · intro e
      exact absurd e (by simp)
    · intro e
      exact absurd (e ▸ c.isLt) h

lemma topt_none {t : ℕ} {i : Fin b} : topt r b t i = none ↔ digit (r + 1) t i = r := by
  have hlt : digit (r + 1) t i < r + 1 := Nat.mod_lt _ (Nat.succ_pos r)
  unfold topt
  split_ifs with h
  · constructor
    · intro e
      exact absurd e (by simp)
    · intro e
      omega
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

lemma fits_iff {t p : ℕ} : ∀ {m : ℕ}, fits r t p m = true ↔
    ∀ i < m, digit (r + 1) t i = r ∨ digit (r + 1) t i = digit r p i
  | 0 => by simp [fits]
  | m + 1 => by
    have e : fits r t p (m + 1) = ((digit (r + 1) t m == r || digit (r + 1) t m == digit r p m) &&
      fits r t p m) := rfl
    rw [e, Bool.and_eq_true, fits_iff, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · intro h
      exact ⟨h m (Nat.lt_succ_self m), fun i hi => h i (hi.trans (Nat.lt_succ_self m))⟩

lemma fits_sees (z : Fin b → V) (t : ℕ) (u : V) :
    fits r t (patt r (num col) (lst z) u) b = true ↔ Sees col z (topt r b t) u := by
  rw [fits_iff]
  constructor
  · intro h i c hc
    have h1 := topt_some.1 hc
    have h2 := h i i.isLt
    rw [digit_lst, h1] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 c.isLt.ne
    · exact Fin.ext h2.symm
  · intro h i hi
    by_cases e : topt r b t ⟨i, hi⟩ = none
    · exact .inl (topt_none.1 e)
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 e
      have h1 := topt_some.1 hc
      have h2 := digit_lst (r := r) (col := col) z u ⟨i, hi⟩
      have h3 := h ⟨i, hi⟩ c hc
      refine .inr ?_
      simp only at h1 h2
      rw [h1, h2, num, h3]

lemma cnt_eq (t : ℕ) (c : Fin r) : cnt (topt r b t) c = cntN r b t c := by
  rw [cnt, cntN, below_eq, card_filter, ← Fin.sum_univ_eq_sum_range
    (fun i => if digit (r + 1) t i = c.val then 1 else 0) b]
  exact sum_congr rfl fun i _ => by simp only [topt_some]

variable {k : Fin r → ℕ} {n : ℕ} {U : (Fin r → ℕ) → ℕ}

lemma sum_ind_le (sym : ∀ x y, col x y = col y x) (free : Free col S k)
    (hU : ∀ k', U k' ≠ 0 → Bound k' (U k')) {z : Fin b → V} (hz : z ∈ tuples S b) {t : ℕ}
    (h : okT r b k U (root r (num col) (lst z)) t = true) :
    ∑ u ∈ rest S z, (ind r b t (patt r (num col) (lst z) u) : ℤ) ≤
      (cap r b k U (root r (num col) (lst z)) t : ℕ) := by
  set ρ := root r (num col) (lst z) with hρ
  simp only [okT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hzS, hzi⟩ := mem_tuples.1 hz
  classical
  let A := (rest S z).filter fun u => Sees col z (topt r b t) u
  let E := (univ.filter fun j : Fin b => isExtra r b ρ t j = true).image z
  have hE : #E = extra r b ρ t := by
    rw [card_image_of_injective _ hzi, extra, below_eq, card_filter,
      ← Fin.sum_univ_eq_sum_range (fun j => if isExtra r b ρ t j = true then 1 else 0) b]
  have hdis : Disjoint A E := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨j, _, rfl⟩ := mem_image.1 hu'
    exact (mem_rest.1 (mem_filter.1 hu).1).2 j rfl
  have hcard : #(A ∪ E) < U (fun c => k c - cntN r b t c) := by
    refine card_common sym free hz (topt r b t) (fun i j hij c hi hj => ?_)
      (fun c => by rw [cnt_eq]; exact h2 c) (by simp only [cnt_eq]; exact hU _ h1) (A ∪ E) ?_ ?_
    · have hi' := topt_some.1 hi
      have hj' := topt_some.1 hj
      have main : ∀ i j : Fin b, i < j → digit (r + 1) t i = c.val → digit (r + 1) t j = c.val →
          col (z i) (z j) = c := by
        intro i j hij hi hj
        rcases h3 j j.isLt i hij with (h | h) | h
        · exact absurd (hi.trans hj.symm) h
        · exact absurd (hi ▸ h) c.isLt.ne
        · rw [hρ, colOf_lst sym z hij.ne, hi] at h
          exact Fin.ext h
      rcases lt_or_gt_of_ne hij with h | h
      · exact main i j h hi' hj'
      · rw [sym]
        exact main j i h hj' hi'
    · intro u hu
      rcases mem_union.1 hu with hu | hu
      · exact (mem_rest.1 (mem_filter.1 hu).1).1
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hu
        exact hzS j
    · intro u hu
      rcases mem_union.1 hu with hu | hu
      · exact ⟨(mem_filter.1 hu).2, fun i _ => (mem_rest.1 (mem_filter.1 hu).1).2 i⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hu
        have hj' := (mem_filter.1 hj).2
        simp only [isExtra, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
          Bool.or_eq_true] at hj'
        have hne : ∀ i : Fin b, topt r b t i ≠ none → i ≠ j := by
          rintro i hi rfl
          exact hi (topt_none.2 hj'.1)
        refine ⟨fun i c hc => ?_, fun i hi e => hne i hi (hzi e)⟩
        have hi := topt_some.1 hc
        have hij := hne i (by rw [hc]; exact Option.some_ne_none c)
        rcases hj'.2 i i.isLt with h | h
        · exact absurd (hi ▸ h) c.isLt.ne
        · rw [hρ, colOf_lst sym z hij, hi] at h
          exact Fin.ext h
  rw [card_union_of_disjoint hdis, hE] at hcard
  have hsum : ∑ u ∈ rest S z, (ind r b t (patt r (num col) (lst z) u) : ℤ) = #A := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold ind
    by_cases h : Sees col z (topt r b t) u
    · rw [ite_eq_left_iff.2 fun h' => absurd ((fits_sees z t u).2 h) h',
        ite_eq_left_iff.2 fun h' => absurd h h']
    · rw [ite_eq_right_iff.2 fun h' => absurd ((fits_sees z t u).1 h') h,
        ite_eq_right_iff.2 fun h' => absurd h' h]
  rw [hsum, cap]
  exact_mod_cast (by omega : #A ≤ U (fun c => k c - cntN r b t c) - 1 - extra r b ρ t)

lemma sq_pos (f : ℕ → ℕ) (c m m1 B B' p q : ℕ) :
    vals [⟨2 * m1, f, f, B⟩, ⟨1, fun p => f p * f p, one, B⟩, ⟨1, one, fun p => f p * f p, B⟩,
      ⟨2 * m * (c * c), one, one, B'⟩] p q =
    2 * m1 * (f p * f q) + (f p * f p + (f q * f q + 2 * m * (c * c))) := by
  simp only [vals, Tm.val, one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one,
    one_mul, add_zero]

lemma sq_neg (f : ℕ → ℕ) (c m B p q : ℕ) :
    vals [⟨2 * m * c, f, one, B⟩, ⟨2 * m * c, one, f, B⟩] p q = 2 * m * c * f p + 2 * m * c * f q := by
  simp only [vals, Tm.val, one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one,
    one_mul, add_zero]

lemma sq_alg {m m1 : ℕ} (h : (m1 : ℤ) = (m : ℤ) - 1) (x y c : ℕ) :
    ((2 * m1 * (x * y) + (x * x + (y * y + 2 * m * (c * c))) : ℕ) : ℤ) -
      ((2 * m * c * x + 2 * m * c * y : ℕ) : ℤ) =
    2 * ((m : ℤ) - 1) * (((x : ℤ) - c) * ((y : ℤ) - c)) +
      (((x : ℤ) - c) * ((x : ℤ) - c) + ((y : ℤ) - c) * ((y : ℤ) - c)) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h]
  ring

lemma fn_sq (hm : 1 ≤ n - b) (ρ a p q : ℕ) : (Item.sq a).fn r b k n U ρ p q =
    2 * (((n - b : ℕ) : ℤ) - 1) * (((field a p : ℤ) - off) * ((field a q : ℤ) - off)) +
      (((field a p : ℤ) - off) * ((field a p : ℤ) - off) +
        ((field a q : ℤ) - off) * ((field a q : ℤ) - off)) := by
  have e : ((n - b - 1 : ℕ) : ℤ) = ((n - b : ℕ) : ℤ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have h1 := sq_pos (field a) off (n - b) (n - b - 1) (2 ^ 48) 1 p q
  have h2 := sq_neg (field a) off (n - b) (2 ^ 24) p q
  have h3 := sq_alg e (field a p) (field a q) off
  rw [← h1, ← h2] at h3
  exact h3

lemma fn_mul (hm : 1 ≤ n - b) (ρ v t t' p q : ℕ) : (Item.mul v t t').fn r b k n U ρ p q =
    v * ((cap r b k U ρ t : ℕ) * ((ind r b t' p : ℤ) + ind r b t' q) -
      ((((n - b : ℕ) : ℤ) - 1) * ((ind r b t p : ℤ) * ind r b t' q + ind r b t' p * ind r b t q) +
        ((ind r b t p : ℤ) * ind r b t' p + ind r b t q * ind r b t' q))) := by
  have e : ((n - b - 1 : ℕ) : ℤ) = ((n - b : ℕ) : ℤ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  simp only [Item.fn, Item.pos, Item.neg, vals, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Tm.val, one, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_zero, e]
  generalize ((n - b : ℕ) : ℤ) = m
  ring

lemma fn_slack (hm : 1 ≤ n - b) (ρ v t t' p q : ℕ) : (Item.slack v t t').fn r b k n U ρ p q =
    v * ((2 * ((cap r b k U ρ t : ℕ) * (cap r b k U ρ t' : ℕ)) + ((n - b : ℕ) : ℤ) *
      ((((n - b : ℕ) : ℤ) - 1) * ((ind r b t p : ℤ) * ind r b t' q + ind r b t' p * ind r b t q) +
        ((ind r b t p : ℤ) * ind r b t' p + ind r b t q * ind r b t' q))) -
      ((n - b : ℕ) : ℤ) * ((cap r b k U ρ t : ℕ) * ((ind r b t' p : ℤ) + ind r b t' q) +
        (cap r b k U ρ t' : ℕ) * ((ind r b t p : ℤ) + ind r b t q))) := by
  have e : ((n - b - 1 : ℕ) : ℤ) = ((n - b : ℕ) : ℤ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  simp only [Item.fn, Item.pos, Item.neg, vals, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Tm.val, one, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_zero,
    Nat.cast_ofNat, e]
  generalize ((n - b : ℕ) : ℤ) = m
  ring

lemma item_nonneg (sym : ∀ x y, col x y = col y x) (free : Free col S k) (hn : #S = n)
    (hb : b + 1 ≤ n) (hU : ∀ k', U k' ≠ 0 → Bound k' (U k')) {z : Fin b → V} (hz : z ∈ tuples S b)
    (it : Item) (h : it.ok r b k U (root r (num col) (lst z)) = true) :
    0 ≤ ∑ u ∈ rest S z, ∑ w ∈ (rest S z).erase u,
      it.fn r b k n U (root r (num col) (lst z)) (patt r (num col) (lst z) u)
        (patt r (num col) (lst z) w) := by
  have hm : #(rest S z) = n - b := by rw [card_rest hz, hn]
  have hm0 : 1 ≤ n - b := by omega
  have hm1 : 1 ≤ #(rest S z) := by omega
  cases it with
  | sq a =>
    have h1 := sq_nonneg' (rest S z) hm1 fun u => (field a (patt r (num col) (lst z) u) : ℤ) - off
    rw [hm] at h1
    simp only [fn_sq hm0]
    exact h1
  | mul v t t' =>
    have h1 := slack_mul (rest S z) hm1 (fun u => (ind r b t (patt r (num col) (lst z) u) : ℤ))
      (fun u => (ind r b t' (patt r (num col) (lst z) u) : ℤ)) _ (sum_ind_le sym free hU hz h)
      fun _ _ => Int.natCast_nonneg _
    rw [hm] at h1
    simp only [fn_mul hm0, ← mul_sum]
    exact mul_nonneg (Int.natCast_nonneg v) h1
  | slack v t t' =>
    obtain ⟨h', h''⟩ := Bool.and_eq_true_iff.1 h
    have h1 := slack_slack (rest S z) hm1 (fun u => (ind r b t (patt r (num col) (lst z) u) : ℤ))
      (fun u => (ind r b t' (patt r (num col) (lst z) u) : ℤ)) _ _ (sum_ind_le sym free hU hz h')
      (sum_ind_le sym free hU hz h'')
    rw [hm] at h1
    simp only [fn_slack hm0, ← mul_sum]
    exact mul_nonneg (Int.natCast_nonneg v) h1

lemma cert_nonneg (sym : ∀ x y, col x y = col y x) (free : Free col S k) (hn : #S = n)
    (hb : b + 1 ≤ n) (hU : ∀ k', U k' ≠ 0 → Bound k' (U k')) {z : Fin b → V} (hz : z ∈ tuples S b) :
    ∀ l : List Block, (∀ B ∈ l, B.items.all (Item.ok r b k U B.ρ) = true) →
    0 ≤ ∑ u ∈ rest S z, ∑ w ∈ (rest S z).erase u, certVal r b k n U (root r (num col) (lst z))
      (patt r (num col) (lst z) u) (patt r (num col) (lst z) w) l
  | [], _ => by simp [certVal]
  | B :: l, h => by
    simp only [certVal]
    by_cases e : root r (num col) (lst z) = B.ρ
    · simp only [ite_eq_left_iff.2 fun h' => absurd e h']
      have h1 := List.all_eq_true.1 (h B List.mem_cons_self)
      rw [← e] at h1 ⊢
      have key : ∀ L : List Item, (∀ it ∈ L, it.ok r b k U (root r (num col) (lst z)) = true) →
          0 ≤ ∑ u ∈ rest S z, ∑ w ∈ (rest S z).erase u, (L.map fun it =>
            it.fn r b k n U (root r (num col) (lst z)) (patt r (num col) (lst z) u)
              (patt r (num col) (lst z) w)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons it L ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons, sum_add_distrib]
          exact add_nonneg (item_nonneg sym free hn hb hU hz it (hL it List.mem_cons_self))
            (ih fun it h => hL it (List.mem_cons_of_mem _ h))
      exact key B.items h1
    · simp only [ite_eq_right_iff.2 fun h' => absurd h' e]
      exact cert_nonneg sym free hn hb hU hz l fun B hB => h B (List.mem_cons_of_mem _ hB)

end Base

/-! ### Forbidden colorings -/

lemma mono_sound {x : ℕ → ℕ → ℕ} {c : ℕ} : ∀ (j top : ℕ) (l : List ℕ), mono x c j top l = true →
    (∀ a ∈ l, top ≤ a) → ∃ T : Finset ℕ, #T = j ∧ (∀ a ∈ T, a < top) ∧
      (∀ a ∈ T, ∀ d ∈ T, a < d → x a d = c) ∧ ∀ a ∈ T, ∀ d ∈ l, x a d = c
  | 0, _, _, _, _ => ⟨∅, rfl, by simp, by simp, by simp⟩
  | j + 1, top, l, h, hl => by
    simp only [mono, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at h
    obtain ⟨u, hu, h1, h2⟩ := h
    obtain ⟨T, hT, h3, h4, h5⟩ := mono_sound j u (u :: l) h2 fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_rfl
      · exact hu.le.trans (hl a ha)
    refine ⟨insert u T, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fun h => absurd (h3 u h) (lt_irrefl u), hT]
    · intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact hu
      · exact (h3 a ha).trans hu
    · intro a ha d hd had
      rcases mem_insert.1 ha with ea | ha' <;> rcases mem_insert.1 hd with ed | hd'
      · exact absurd had (by rw [ea, ed]; exact lt_irrefl _)
      · exact absurd (h3 d hd') (not_lt.2 (ea ▸ had.le))
      · exact h5 a ha' _ (by rw [ed]; exact List.mem_cons_self)
      · exact h4 a ha' d hd' had
    · intro a ha d hd
      rcases mem_insert.1 ha with rfl | ha
      · exact h1 d hd
      · exact h5 a ha d (List.mem_cons_of_mem _ hd)

lemma not_forbidden {r N m : ℕ} {k : Fin r → ℕ} {x : Fin N → Fin N → Fin r}
    (sym : ∀ i j, x i j = x j i) (ha : Allowed k x)
    (hx : ∀ i j : Fin N, i ≠ j → colOf r m i j = (x i j).val) : forbidden r N k m = false := by
  by_contra h
  rw [Bool.not_eq_false, forbidden, List.any_eq_true] at h
  obtain ⟨c, _, h⟩ := h
  obtain ⟨T, hT, h1, h2, _⟩ := mono_sound _ _ _ h (by simp)
  let T' : Finset (Fin N) := T.attach.image fun a => ⟨a.1, h1 a.1 a.2⟩
  refine ha c T' ?_ ?_
  · rw [card_image_of_injective _ fun a d h => Subtype.ext (Fin.mk.inj h), card_attach, hT]
  · intro i hi j hj hij
    obtain ⟨a, _, rfl⟩ := mem_image.1 hi
    obtain ⟨d, _, rfl⟩ := mem_image.1 hj
    have hne : a.1 ≠ d.1 := fun e => hij (Fin.ext e)
    rcases lt_or_gt_of_ne hne with h | h
    · have := h2 _ a.2 _ d.2 h
      rw [hx _ _ hij] at this
      exact Fin.ext this
    · have := h2 _ d.2 _ a.2 h
      rw [hx _ _ hij.symm] at this
      rw [sym]
      exact Fin.ext this

end LeapsInBounds.Proofs.RamseyPoints
