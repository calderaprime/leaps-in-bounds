import LeapsInBounds.Proofs.RamseyPoints
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Patterns as lists of points, orders, and representatives

A tuple is written as the list of its points, the last point first. `patt r x l u` codes the colors
in which `u` sees the points of `l`, `root r x l` the colors inside `l`, both in base `r`. `run N n f`
sums `f` over the lists of `n` distinct numbers below `N`. `Cov r n reps` says that every coloring
of `n` points has an order with code in `reps`; `cov_step` proves it from a table of orders.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

variable {α β : Type} {r N n : ℕ}

/-- The colors in which `u` sees the points of `l`; the head of the list is the highest digit. -/
def patt (r : ℕ) (x : α → α → ℕ) : List α → α → ℕ
  | [], _ => 0
  | z :: l, u => patt r x l u + r ^ l.length * x z u

/-- `n (n - 1) / 2`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + n

/-- The colors inside a list. -/
def root (r : ℕ) (x : α → α → ℕ) : List α → ℕ
  | [] => 0
  | z :: l => root r x l + r ^ tri l.length * patt r x l z

lemma patt_map (f : β → α) (x : α → α → ℕ) (u : β) : ∀ l : List β,
    patt r x (l.map f) (f u) = patt r (fun i j => x (f i) (f j)) l u
  | [] => rfl
  | z :: l => by simp only [List.map_cons, patt, List.length_map, patt_map f x u l]

lemma root_map (f : β → α) (x : α → α → ℕ) : ∀ l : List β,
    root r x (l.map f) = root r (fun i j => x (f i) (f j)) l
  | [] => rfl
  | z :: l => by simp only [List.map_cons, root, List.length_map, patt_map, root_map f x l]

lemma patt_congr {x y : α → α → ℕ} {u : α} : ∀ {l : List α}, (∀ z ∈ l, x z u = y z u) →
    patt r x l u = patt r y l u
  | [], _ => rfl
  | z :: l, h => by
    simp only [patt]
    rw [patt_congr fun z hz => h z (List.mem_cons_of_mem _ hz), h z List.mem_cons_self]

lemma patt_lt {x : α → α → ℕ} (hx : ∀ a b, x a b < r) (u : α) : ∀ l : List α,
    patt r x l u < r ^ l.length
  | [] => by simp [patt]
  | z :: l => by
    have h1 := patt_lt hx u l
    have h2 : x z u + 1 ≤ r := hx z u
    simp only [patt, List.length_cons]
    calc patt r x l u + r ^ l.length * x z u < r ^ l.length * (x z u + 1) := by
          rw [mul_add, mul_one]; omega
      _ ≤ r ^ l.length * r := Nat.mul_le_mul_left _ h2
      _ = r ^ (l.length + 1) := (pow_succ _ _).symm

lemma root_lt {x : α → α → ℕ} (hx : ∀ a b, x a b < r) : ∀ l : List α,
    root r x l < r ^ tri l.length
  | [] => by simp [root, tri]
  | z :: l => by
    have h1 := root_lt hx l
    have h2 : patt r x l z + 1 ≤ r ^ l.length := patt_lt hx z l
    simp only [root, List.length_cons, tri]
    calc root r x l + r ^ tri l.length * patt r x l z < r ^ tri l.length * (patt r x l z + 1) := by
          rw [mul_add, mul_one]; omega
      _ ≤ r ^ tri l.length * r ^ l.length := Nat.mul_le_mul_left _ h2
      _ = r ^ (tri l.length + l.length) := (pow_add _ _ _).symm

/-- The `i`-th digit in base `r`. -/
def digit (r p i : ℕ) : ℕ := p / r ^ i % r

/-- The color of the pair `i, j` in the coloring with code `m`. -/
def colOf (r m i j : ℕ) : ℕ := if i < j then digit r m (tri j + i) else digit r m (tri i + j)

/-- The point at place `i` of a list, places counted from the end. -/
def at' (d : α) : List α → ℕ → α
  | [], _ => d
  | z :: l, i => if i = l.length then z else at' d l i

lemma digit_low {p a b i : ℕ} (hi : i < b) (hr : 0 < r) : digit r (p + r ^ b * a) i = digit r p i := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hi
  unfold digit
  rw [show i + c + 1 = i + (c + 1) by ring, pow_add, mul_assoc,
    Nat.add_mul_div_left _ _ (pow_pos hr i), pow_succ', mul_assoc, Nat.add_mul_mod_self_left]

lemma digit_high {p a b i : ℕ} (hp : p < r ^ b) : digit r (p + r ^ b * a) (b + i) = digit r a i := by
  unfold digit
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega : 0 < r ^ b),
    Nat.div_eq_of_lt hp, zero_add]

lemma digit_patt {x : α → α → ℕ} (hx : ∀ a b, x a b < r) (d u : α) : ∀ (l : List α) (i : ℕ),
    i < l.length → digit r (patt r x l u) i = x (at' d l i) u
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | z :: l, i, h => by
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (hx z u)
    simp only [patt, at']
    split_ifs with e
    · subst e
      have := digit_high (r := r) (a := x z u) (i := 0) (patt_lt hx u l)
      rw [add_zero] at this
      rw [this, digit, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (hx z u)]
    · have hi : i < l.length := by
        rw [List.length_cons] at h
        omega
      rw [digit_low hi hr, digit_patt hx d u l i hi]

lemma colOf_root {x : α → α → ℕ} (hx : ∀ a b, x a b < r) (d : α) : ∀ (l : List α) (i j : ℕ),
    i < j → j < l.length → digit r (root r x l) (tri j + i) = x (at' d l i) (at' d l j)
  | [], i, j, _, h => absurd h (Nat.not_lt_zero j)
  | z :: l, i, j, hij, h => by
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (hx z z)
    simp only [root, at']
    by_cases e : j = l.length
    · subst e
      rw [ite_eq_left_iff.2 (fun h => absurd rfl h), ite_eq_right_iff.2 (fun e => absurd e hij.ne),
        digit_high (root_lt hx l), digit_patt hx d z l i hij]
    · have hj : j < l.length := by
        rw [List.length_cons] at h
        omega
      have hlt : tri j + i < tri l.length := by
        have mono : ∀ a c, a < c → tri a + a ≤ tri c := by
          intro a c hac
          induction c with
          | zero => omega
          | succ c ih =>
            rcases Nat.lt_succ_iff_lt_or_eq.1 hac with h | h
            · have := ih h
              simp only [tri]
              omega
            · subst h
              simp only [tri]
              exact le_rfl
        have := mono j l.length hj
        omega
      rw [ite_eq_right_iff.2 (fun e' => absurd e' (hij.trans hj).ne),
        ite_eq_right_iff.2 (fun e' => absurd e' e), digit_low hlt hr, colOf_root hx d l i j hij hj]

lemma colOf_eq {x : α → α → ℕ} (hx : ∀ a b, x a b < r) (sym : ∀ a b, x a b = x b a) (d : α)
    {l : List α} {i j : ℕ} (hij : i ≠ j) (hi : i < l.length) (hj : j < l.length) :
    colOf r (root r x l) i j = x (at' d l i) (at' d l j) := by
  unfold colOf
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ite_eq_left_iff.2 (fun h' => absurd h h'), colOf_root hx d l i j h hj]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' (not_lt.2 h.le)), colOf_root hx d l j i h hi, sym]

/-- Codes depend only on the colors of distinct points. -/
lemma root_congr {x y : α → α → ℕ} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ c ∈ l, a ≠ c → x a c = y a c) → root r x l = root r y l
  | [], _, _ => rfl
  | z :: l, hl, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    simp only [root]
    rw [root_congr h2 fun a ha c hc => h a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc),
      patt_congr fun a ha => h a (List.mem_cons_of_mem _ ha) z List.mem_cons_self
        fun e => h1 (e ▸ ha)]

/-! ### Sums over orders -/

/-- `h 0 + ... + h (n - 1)`. -/
def below (h : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun n s => s + h n) n

lemma below_succ (h : ℕ → ℕ) (n : ℕ) : below h (n + 1) = below h n + h n := rfl

lemma below_eq (h : ℕ → ℕ) : ∀ n, below h n = ∑ i ∈ range n, h i
  | 0 => rfl
  | n + 1 => by rw [below_succ, below_eq h n, sum_range_succ]

/-- The sum of `f` over the lists of `n` distinct numbers below `N`. -/
def run (N : ℕ) : ℕ → (List ℕ → ℕ) → ℕ
  | 0, f => f []
  | n + 1, f => run N n fun l => below (fun u => if l.contains u then 0 else f (u :: l)) N

/-- The points of a tuple, the last one first. -/
def lst : {n : ℕ} → (Fin n → α) → List α
  | 0, _ => []
  | n + 1, q => q (Fin.last n) :: lst (Fin.init q)

lemma length_lst : ∀ {n : ℕ} (q : Fin n → α), (lst q).length = n
  | 0, _ => rfl
  | n + 1, q => by rw [lst, List.length_cons, length_lst]

lemma mem_lst {a : α} : ∀ {n : ℕ} {q : Fin n → α}, a ∈ lst q ↔ ∃ i, q i = a
  | 0, _ => by simp [lst]
  | n + 1, q => by
    rw [lst, List.mem_cons, mem_lst, Fin.exists_fin_succ']
    simp only [Fin.init]
    constructor
    · rintro (h | h)
      · exact .inr h.symm
      · exact .inl h
    · rintro (h | h)
      · exact .inr h
      · exact .inl h.symm

lemma sum_run : ∀ (n : ℕ) (f : List ℕ → ℕ),
    ∑ q ∈ tuples (univ : Finset (Fin N)) n, (f ((lst q).map Fin.val) : ℤ) = run N n f
  | 0, f => by
    have : tuples (univ : Finset (Fin N)) 0 = {Fin.elim0} := by
      ext q
      rw [mem_tuples, mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    rw [this, sum_singleton]
    rfl
  | n + 1, f => by
    rw [run, ← sum_run n]
    have h := sum_tuples_succ (S := (univ : Finset (Fin N))) (N := n)
      fun z u => (f (u.val :: (lst z).map Fin.val) : ℤ)
    refine Eq.trans h (sum_congr rfl fun z _ => ?_)
    rw [below_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
      (fun u => ((if ((lst z).map Fin.val).contains u then 0 else
        f (u :: (lst z).map Fin.val) : ℕ) : ℤ)) N, rest, ← sum_filter_add_sum_filter_not univ
        (fun u : Fin N => u ∈ univ.image z)]
    refine Eq.trans ?_ (congrArg (· + _) (sum_eq_zero ?_).symm)
    · refine Eq.trans ?_ (zero_add _).symm
      refine sum_congr ?_ fun u hu => ?_
      · ext u
        simp
      · have hu' : ¬ ((lst z).map Fin.val).contains u.val := by
          rw [List.contains_iff_mem, List.mem_map]
          rintro ⟨a, ha, e⟩
          obtain ⟨i, rfl⟩ := mem_lst.1 ha
          have := (mem_filter.1 hu).2
          exact this (mem_image.2 ⟨i, mem_univ _, Fin.ext e⟩)
        rw [ite_eq_right_iff.2 fun h => absurd h hu']
    · intro u hu
      obtain ⟨i, _, e⟩ := mem_image.1 (mem_filter.1 hu).2
      have hu' : ((lst z).map Fin.val).contains u.val := by
        rw [List.contains_iff_mem, List.mem_map]
        exact ⟨u, mem_lst.2 ⟨i, e⟩, rfl⟩
      rw [ite_eq_left_iff.2 fun h => absurd hu' h, Nat.cast_zero]

/-! ### Representatives -/

/-- Every coloring of `n` points has an order with code in `reps`. -/
def Cov (r n : ℕ) (reps : List ℕ) : Prop :=
  ∀ {α : Type} (x : α → α → ℕ), (∀ a b, x a b < r) → (∀ a b, x a b = x b a) →
    ∀ l : List α, l.Nodup → l.length = n → ∃ l' : List α, l'.Perm l ∧ root r x l' ∈ reps

/-- The digits of `d` in base 8, an order of `n` points. -/
def order (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => d % 8 :: order (d / 8) n

/-- `l` is an order of the numbers below `n`. -/
def isOrder (l : List ℕ) (n : ℕ) : Bool :=
  l.length == n && (List.range n).all fun i => l.contains i

/-- Is `m` in the set with bits `mask`? -/
def inMask (mask m : ℕ) : Bool := mask / 2 ^ m % 2 == 1

def maskOf (reps : List ℕ) : ℕ := reps.foldr (fun a s => 2 ^ a ||| s) 0

lemma maskOf_mem {m : ℕ} : ∀ {l : List ℕ}, inMask (maskOf l) m = true → m ∈ l
  | [], h => by simp [maskOf, inMask] at h
  | a :: l, h => by
    have e : ∀ x, inMask x m = x.testBit m := fun x => by
      rw [inMask, Nat.testBit_eq_decide_div_mod_eq]
      rfl
    have ih := @maskOf_mem m l
    rw [e] at h ih
    rw [show maskOf (a :: l) = 2 ^ a ||| maskOf l from rfl, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The kernel computes `n` before it goes on with `f`. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (k + 1)) n

lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- One step: `tab` holds, in base `8 ^ (n + 1)`, an order for each representative on `n` points
and each way to add a point. -/
def stepOk (r n : ℕ) (reps mem : List ℕ) (tab : ℕ) : Bool :=
  force (maskOf mem) fun M => (List.range reps.length).all fun a => (List.range (r ^ n)).all fun e =>
    let l := order (tab / 8 ^ ((n + 1) * (a * r ^ n + e)) % 8 ^ (n + 1)) (n + 1)
    isOrder l (n + 1) && inMask M (root r (colOf r (reps.getD a 0 + r ^ tri n * e)) l)

lemma isOrder_perm {l : List ℕ} {n : ℕ} (h : isOrder l n = true) : l.Perm (List.range n) := by
  simp only [isOrder, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  have hs : List.Subperm (List.range n) l := List.nodup_range.subperm fun i hi => h.2 i hi
  exact (hs.perm_of_length_le (by rw [h.1, List.length_range])).symm

lemma map_at' (d : α) : ∀ l : List α, ((List.range l.length).map (at' d l)).Perm l
  | [] => .refl _
  | z :: l => by
    rw [List.length_cons, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have h1 : (List.range l.length).map (at' d (z :: l)) = (List.range l.length).map (at' d l) :=
      List.map_congr_left fun i hi => by
        rw [at', ite_eq_right_iff.2 fun e => absurd e (List.mem_range.1 hi).ne]
    have h2 : at' d (z :: l) l.length = z := by rw [at', ite_eq_left_iff.2 fun h => absurd rfl h]
    rw [h1, h2]
    exact (List.perm_append_singleton z _).trans ((map_at' d l).cons z)

lemma cov_zero : Cov r 0 [0] := by
  intro α x _ _ l _ hl
  exact ⟨l, .refl _, by rw [List.length_eq_zero_iff.1 hl]; exact List.mem_singleton.2 rfl⟩

theorem cov_step {n : ℕ} {reps mem : List ℕ} {tab : ℕ} (h : Cov r n reps)
    (hs : stepOk r n reps mem tab = true) : Cov r (n + 1) mem := by
  intro α x hx sym l hl hlen
  obtain ⟨v, l0, rfl⟩ : ∃ v l0, l = v :: l0 := by
    cases l with
    | nil => simp at hlen
    | cons v l0 => exact ⟨v, l0, rfl⟩
  obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
  obtain ⟨l1, hp, hm⟩ := h x hx sym l0 h2 (by simpa using hlen)
  have hlen1 : l1.length = n := by rw [hp.length_eq]; simpa using hlen
  obtain ⟨a, ha, he⟩ := List.mem_iff_getElem.1 hm
  have hpl : patt r x l1 v < r ^ n := by
    have := patt_lt hx v l1
    rwa [hlen1] at this
  simp only [stepOk, force_eq, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hs
  obtain ⟨h3, h4⟩ := hs a ha (patt r x l1 v) hpl
  have hcode : reps.getD a 0 + r ^ tri n * patt r x l1 v = root r x (v :: l1) := by
    rw [show reps.getD a 0 = reps[a] by simp [ha], he, root, hlen1]
  rw [hcode] at h4
  set o := order (tab / 8 ^ ((n + 1) * (a * r ^ n + patt r x l1 v)) % 8 ^ (n + 1)) (n + 1)
  have ho : o.Perm (List.range (n + 1)) := isOrder_perm h3
  have hL : (v :: l1).length = n + 1 := by rw [List.length_cons, hlen1]
  have hmap : (o.map (at' v (v :: l1))).Perm (v :: l1) :=
    (ho.map _).trans (by rw [← hL]; exact map_at' v _)
  refine ⟨o.map (at' v (v :: l1)), hmap.trans (hp.cons v), ?_⟩
  rw [root_map]
  have hn : o.Nodup := ho.nodup_iff.2 List.nodup_range
  have hlt : ∀ i ∈ o, i < (v :: l1).length := fun i hi => by
    rw [hL]
    exact List.mem_range.1 (ho.mem_iff.1 hi)
  rw [root_congr hn fun i hi j hj hij => (colOf_eq hx sym v hij (hlt i hi) (hlt j hj)).symm]
  exact maskOf_mem h4

end LeapsInBounds.Proofs.RamseyPoints
