module

public import LeapsInBounds.Proofs.BookRamseyRow4.Local20
public import LeapsInBounds.Proofs.BookRamseyRow4.Words20

@[expose] public section

/-!
# From the colouring to the five words

At a root `u` of maximum degree 17, the exceptional local vertices (local and not good) are listed in the order of
`Words20.vtypes` by their types `(q, a)`; each non-cubic one lists its exceptional neighbours. This is a
configuration of the search `Words20.words20`; the rules it obeys are the lemmas of `Local20`, so it is one of the
five words (`Words20.words_sound`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

namespace Bridge20

/-! ## Lists -/

theorem pick_append {α : Type} {t : α} {rest m l : List α} (hm : ∀ y ∈ m, y = t) (hl : Words20.Pick (t :: rest) l) :
    Words20.Pick (t :: rest) (m ++ l) := by
  induction m with
  | nil => simpa using hl
  | cons y m ih =>
      obtain rfl := hm y (by simp)
      exact Words20.Pick.here (ih (fun z hz => hm z (by simp [hz])))

theorem pick_flatMap {α : Type} (g : α → List α) : ∀ ts : List α, (∀ t, ∀ y ∈ g t, y = t) →
    Words20.Pick ts (ts.flatMap g)
  | [], _ => Words20.Pick.nil _
  | t :: rest, hg => by
      rw [List.flatMap_cons]
      exact pick_append (hg t) (Words20.Pick.skip (pick_flatMap g rest hg))

theorem map_getD_range {α : Type} (xs : List α) (d : α) : (List.range xs.length).map (fun j => xs.getD j d) = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem idx_filter {α : Type} (xs : List α) (d : α) (p : α → Bool) :
    ((List.range xs.length).filter (fun j => p (xs.getD j d))).map (fun j => xs.getD j d) = xs.filter p := by
  conv_rhs => rw [← map_getD_range xs d]
  rw [List.filter_map]; rfl

/-- A sum over a duplicate-free list of the vertices of `P` is the sum over `P`. -/
theorem sum_list {xs : List (Fin 47)} (hn : xs.Nodup) (P : Fin 47 → Bool) (hP : ∀ x, x ∈ xs ↔ P x = true)
    {M : Type} [AddCommMonoid M] (f : Fin 47 → M) : (xs.map f).sum = ∑ y, if P y = true then f y else 0 := by
  rw [← List.sum_toFinset f hn, ← Finset.sum_filter]
  congr 1; ext y; simp [hP]

/-- A sum over the indices of a duplicate-free list, filtered by `p`, is the sum over `P ∧ p`. -/
theorem sum_idx {xs : List (Fin 47)} (hn : xs.Nodup) (P : Fin 47 → Bool) (hP : ∀ x, x ∈ xs ↔ P x = true)
    (p : Fin 47 → Bool) {M : Type} [AddCommMonoid M] (f : Fin 47 → M) :
    (((List.range xs.length).filter (fun j => p (xs.getD j 0))).map (fun j => f (xs.getD j 0))).sum =
      ∑ y, if (P y && p y) = true then f y else 0 := by
  have e : ((List.range xs.length).filter (fun j => p (xs.getD j 0))).map (fun j => f (xs.getD j 0)) =
      (xs.filter p).map f := by
    rw [← idx_filter xs 0 p, List.map_map]; rfl
  rw [e, sum_list (hn.filter p) (fun y => P y && p y)]
  intro x; simp [List.mem_filter, hP]

theorem len_idx {xs : List (Fin 47)} (hn : xs.Nodup) (P : Fin 47 → Bool) (hP : ∀ x, x ∈ xs ↔ P x = true)
    (p : Fin 47 → Bool) :
    (((List.range xs.length).filter (fun j => p (xs.getD j 0))).length : ℤ) =
      ∑ y, if (P y && p y) = true then (1 : ℤ) else 0 := by
  have := sum_idx hn P hP p (fun _ => (1 : ℤ))
  simpa using this

theorem mul_len_le {α : Type} (f : α → ℕ) (c : ℕ) : ∀ l : List α, (∀ t ∈ l, c ≤ f t) → c * l.length ≤ (l.map f).sum
  | [], _ => by simp
  | t :: l, hl => by
      have := mul_len_le f c l (fun s hs => hl s (by simp [hs]))
      have := hl t (by simp)
      simp only [List.length_cons, List.map_cons, List.sum_cons]; rw [Nat.mul_succ]; omega

/-- The rules of `Words20.adm`, as propositions. -/
theorem adm_of (vs : List (ℕ × ℕ)) (T : List (List ℕ))
    (hpar : (vs.map fun p => Words20.rr p.1).sum % 2 = 1)
    (hv : ∀ i < vs.length,
      ((vs.getD i (0, 0)).1 < 3 → (Words20.nbrsT vs.length T i).length = (vs.getD i (0, 0)).1) ∧
      (3 ≤ (vs.getD i (0, 0)).1 → (Words20.nbrsT vs.length T i).length ≤ 3) ∧
      ((vs.getD i (0, 0)).1 = 2 → ∀ j l, Words20.nbrsT vs.length T i = [j, l] →
        1 + Words20.rr (vs.getD j (0, 0)).1 + Words20.rr (vs.getD l (0, 0)).1 ≤ (vs.getD i (0, 0)).2) ∧
      ((vs.getD i (0, 0)).1 = 3 → 1 ≤ (vs.getD i (0, 0)).2 ∧
        Words20.top2 ((Words20.nbrsT vs.length T i).map fun j => Words20.rr (vs.getD j (0, 0)).1) ≤
          (vs.getD i (0, 0)).2 ∧
        5 + (vs.filter fun p => p.1 == 0).length ≤
          2 * ((Words20.nbrsT vs.length T i).map fun j => Words20.rr (vs.getD j (0, 0)).1).sum +
            2 * (vs.filter fun p => p.1 == 1).length + (vs.filter fun p => p.1 == 2).length) ∧
      ((vs.getD i (0, 0)).1 = 1 → (vs.getD i (0, 0)).2 = 0 → ∀ j, Words20.nbrsT vs.length T i = [j] →
        ¬((vs.getD j (0, 0)).1 = 1 ∧ (vs.getD j (0, 0)).2 = 0))) :
    Words20.adm vs T = true := by
  unfold Words20.adm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨hpar, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv i hi
  generalize Words20.nbrsT vs.length T i = nb at h1 h2 h3 h4 h5 ⊢
  simp only [List.getD_eq_getElem?_getD] at h1 h2 h3 h4 h5 ⊢
  set p := vs[i]?.getD (0, 0) with hp
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases hq : 3 ≤ p.1
    · simp [hq]
    · simp [h1 (by omega)]
  · by_cases hq : 3 ≤ p.1
    · simp [h2 hq]
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
  · by_cases hq : p.1 = 2
    · obtain ⟨j, l, rfl⟩ := List.length_eq_two.mp (by rw [h1 (by omega), hq])
      simpa [hq] using h3 hq j l rfl
    · simp [hq]
  · by_cases hq : p.1 = 3
    · obtain ⟨a1, a2, a3⟩ := h4 hq
      simp [hq, a1, a2, a3]
    · simp [hq]
  · by_cases hq : p.1 = 1
    · by_cases ha : p.2 = 0
      · obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (by rw [h1 (by omega), hq])
        have := h5 hq ha j rfl
        simp only [hq, ha, bne_self_eq_false, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne, ne_eq]
        omega
      · simp [ha]
    · simp [hq]

theorem top2_le (a : ℕ) (f : ℕ → ℕ) : ∀ nb : List ℕ, nb.Nodup → nb.length ≤ 3 → (∀ j ∈ nb, f j ≤ a) →
    (∀ j ∈ nb, ∀ l ∈ nb, j ≠ l → f j + f l ≤ a) → Words20.top2 (nb.map f) ≤ a
  | [], _, _, _, _ => by simp [Words20.top2]
  | [j], _, _, h1, _ => by simpa [Words20.top2] using h1 j (by simp)
  | [j, l], hn, _, _, h2 => by
      have : j ≠ l := by simp at hn; exact hn
      simpa [Words20.top2] using h2 j (by simp) l (by simp) this
  | [j, l, m], hn, _, _, h2 => by
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true] at hn
      have a1 := h2 j (by simp) l (by simp) hn.1.1
      have a2 := h2 j (by simp) m (by simp) hn.1.2
      have a3 := h2 l (by simp) m (by simp) hn.2
      simp only [Words20.top2, List.map_cons, List.map_nil, List.length_cons, List.length_nil, ↓reduceIte,
        List.sum_cons, List.sum_nil, List.foldl_cons, List.foldl_nil, List.headD_cons]
      omega
  | _ :: _ :: _ :: _ :: _, _, hl, _, _ => by simp at hl; omega

/-! ## The encoding -/

/-- An exceptional vertex: local and not good. -/
def excB (A : Fin 47 → Fin 47 → ℤ) (u x : Fin 47) : Bool :=
  A u x == 1 && !(common A u x == 3 && deg A x == deg A u)

theorem excB_iff {A : Fin 47 → Fin 47 → ℤ} {u x : Fin 47} : excB A u x = true ↔ A u x = 1 ∧ ¬ Good A u x := by
  unfold excB Good; simp; tauto

/-- The type `(q, a)` of a local vertex. -/
def tau (A : Fin 47 → Fin 47 → ℤ) (u x : Fin 47) : ℕ × ℕ := ((common A u x).toNat, (deg A u - deg A x).toNat)

/-- The exceptional vertices, in the order of their types. -/
def xsL (A : Fin 47 → Fin 47 → ℤ) (u : Fin 47) : List (Fin 47) :=
  Words20.vtypes.flatMap fun t => (List.finRange 47).filter fun x => excB A u x && tau A u x == t

/-- The neighbour choice of the `i`-th exceptional vertex: none if it is cubic, else its exceptional neighbours. -/
def choice (A : Fin 47 → Fin 47 → ℤ) (u : Fin 47) (i : ℕ) : List ℕ :=
  if (tau A u ((xsL A u).getD i 0)).1 = 3 then []
  else ((List.range (xsL A u).length).filter (· != i)).filter fun j => A ((xsL A u).getD i 0) ((xsL A u).getD j 0) == 1

def TL (A : Fin 47 → Fin 47 → ℤ) (u : Fin 47) : List (List ℕ) := (List.range (xsL A u).length).map (choice A u)

theorem vtypes_iff' : ∀ q ∈ List.range 4, ∀ a ∈ List.range 7, ((q, a) ∈ Words20.vtypes ↔
    (q < 3 ∨ 1 ≤ a) ∧ (q ≠ 2 ∨ 1 ≤ a) ∧ Words20.cost q a ≤ 77) := by decide

theorem vtypes_iff (q : ℕ) (hq : q < 4) (a : ℕ) (ha : a < 7) : ((q, a) ∈ Words20.vtypes ↔
    (q < 3 ∨ 1 ≤ a) ∧ (q ≠ 2 ∨ 1 ≤ a) ∧ Words20.cost q a ≤ 77) :=
  vtypes_iff' q (List.mem_range.mpr hq) a (List.mem_range.mpr ha)

theorem vtypes_cost : ∀ t ∈ Words20.vtypes, 12 ≤ Words20.cost t.1 t.2 := by decide

theorem vtypes_nodup : Words20.vtypes.Nodup := by decide

theorem cost_cast (q a : ℕ) (hq : q ≤ 3) : ((Words20.cost q a : ℕ) : ℤ) = cost7 q a := by
  interval_cases q <;> simp [Words20.cost, cost7]

theorem nodup_xsL (A : Fin 47 → Fin 47 → ℤ) (u : Fin 47) : (xsL A u).Nodup := by
  unfold xsL
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => (List.nodup_finRange 47).filter _, ?_⟩
  refine (vtypes_nodup.imp ?_)
  intro a b hab x hxa hxb
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hxa hxb
  exact hab (hxa.2.2.symm.trans hxb.2.2)

theorem pick_xsL (A : Fin 47 → Fin 47 → ℤ) (u : Fin 47) : Words20.Pick Words20.vtypes ((xsL A u).map (tau A u)) := by
  unfold xsL
  rw [List.map_flatMap]
  apply pick_flatMap
  intro t y hy
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hy
  obtain ⟨x, ⟨-, -, e⟩, rfl⟩ := hy
  exact e

section K17

variable {A : Fin 47 → Fin 47 → ℤ} (h : Avoiding 3 (20 - 1) A) (u : Fin 47)
  (hmax : ∀ v, deg A v ≤ deg A u) (hk : deg A u = 17)
include h hmax hk

omit hmax hk in
theorem q_cast (x : Fin 47) : ((tau A u x).1 : ℤ) = common A u x := by
  unfold tau; have := q_nonneg h u x; simp only; omega

omit h hk in
theorem a_cast (x : Fin 47) : ((tau A u x).2 : ℤ) = deg A u - deg A x := by
  unfold tau; have := hmax x; simp only; omega

/-- The type of an exceptional vertex is one of `vtypes`. -/
theorem exc_props {x : Fin 47} (hx : excB A u x = true) :
    common A u x ≤ 3 ∧ deg A u - deg A x ≤ 6 ∧ tau A u x ∈ Words20.vtypes := by
  obtain ⟨hux, hng⟩ := excB_iff.mp hx
  have hq3 := h.red_cap u x hux
  have hq0 := q_nonneg h u x
  have ha0 := hmax x
  have nn : ∀ y, 0 ≤ A u y * (deg A u - deg A y) := by
    intro y; rcases h.binary u y with e | e <;> rw [e]
    · simp
    · have := hmax y; linarith
  have ha6 : deg A u - deg A x ≤ 6 := by
    have hs := Finset.single_le_sum (fun y _ => nn y) (Finset.mem_univ x)
    rw [hux] at hs; linarith [loss_sum_le h u hmax hk]
  have nc : ∀ y, 0 ≤ A u y * cost7 (common A u y) (deg A u - deg A y) := by
    intro y; rcases h.binary u y with e | e <;> rw [e]
    · simp
    · have := hmax y; have := h.red_cap u y e; have := q_nonneg h u y; unfold cost7; nlinarith
  have hc : cost7 (common A u x) (deg A u - deg A x) ≤ 77 := by
    have hs := Finset.single_le_sum (fun y _ => nc y) (Finset.mem_univ x)
    rw [hux, one_mul] at hs; linarith [cost_budget h u hk]
  -- a vertex `B` has loss at least 1, by the two-page bound at its two local neighbours
  have hB : common A u x = 2 → 1 ≤ deg A u - deg A x := by
    intro hq2
    have hpos : common A u x ≠ 0 := by omega
    unfold common at hpos
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
    have huy : A u y = 1 := by rcases h.binary u y with e | e <;> simp_all
    have hyx : A y x = 1 := by rcases h.binary y x with e | e <;> simp_all
    obtain ⟨z, hzy, huz, hzx⟩ := other_page h huy hyx (by omega)
    have hxy : A x y = 1 := by rw [h.symm]; exact hyx
    have hxz : A x z = 1 := by rw [h.symm]; exact hzx
    have := loss_ge h u hmax hk hux huy huz hxy hxz (Ne.symm hzy)
    have := h.red_cap u y huy
    have := h.red_cap u z huz
    omega
  have hL : common A u x = 3 → 1 ≤ deg A u - deg A x := by
    intro hq3'
    by_contra hlt
    exact hng ⟨hux, hq3', by omega⟩
  refine ⟨hq3, ha6, ?_⟩
  have e1 := q_cast h u x
  have e2 := a_cast u hmax x
  rw [show tau A u x = ((tau A u x).1, (tau A u x).2) from rfl]
  rw [vtypes_iff _ (by omega) _ (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  have := cost_cast (tau A u x).1 (tau A u x).2 (by omega)
  rw [e1, e2] at this
  omega

theorem mem_xsL (x : Fin 47) : x ∈ xsL A u ↔ excB A u x = true := by
  unfold xsL
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨t, -, hx, -⟩; exact hx
  · intro hx; exact ⟨_, (exc_props h u hmax hk hx).2.2, hx, rfl⟩

omit hk in
theorem cost_nonneg (y : Fin 47) : 0 ≤ A u y * cost7 (common A u y) (deg A u - deg A y) := by
  rcases h.binary u y with e | e <;> rw [e]
  · simp
  · have := hmax y; have := h.red_cap u y e; have := q_nonneg h u y; unfold cost7; nlinarith

omit h hmax hk in
theorem getD_mem {i : ℕ} (hi : i < (xsL A u).length) : (xsL A u).getD i 0 ∈ xsL A u := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_mem]

omit h hmax hk in
theorem vs_getD {i : ℕ} (hi : i < (xsL A u).length) :
    ((xsL A u).map (tau A u)).getD i (0, 0) = tau A u ((xsL A u).getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

omit h hmax hk in
theorem TL_getD {i : ℕ} (hi : i < (xsL A u).length) : (TL A u).getD i [] = choice A u i := by
  simp [TL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

omit h hmax hk in
theorem mem_choice {i j : ℕ} (hi : (tau A u ((xsL A u).getD i 0)).1 ≠ 3) :
    j ∈ choice A u i ↔ j < (xsL A u).length ∧ j ≠ i ∧ A ((xsL A u).getD i 0) ((xsL A u).getD j 0) = 1 := by
  unfold choice
  simp only [hi, ↓reduceIte, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq]
  tauto

/-- The exceptional vertices cost at most 77. -/
theorem hcost_xsL : (((xsL A u).map (tau A u)).map fun p => Words20.cost p.1 p.2).sum ≤ 77 := by
  rw [List.map_map, sum_list (nodup_xsL A u) (excB A u) (mem_xsL h u hmax hk)]
  have hz : ((∑ y, if excB A u y = true then (Function.comp (fun p : ℕ × ℕ => Words20.cost p.1 p.2) (tau A u)) y
      else 0 : ℕ) : ℤ) ≤ 77 := by
    push_cast
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (cost_budget h u hk)
    split_ifs with hy
    · obtain ⟨hq3, -, -⟩ := exc_props h u hmax hk hy
      have hc := cost_cast (tau A u y).1 (tau A u y).2 (by have := q_cast h u y; omega)
      rw [q_cast h u y, a_cast u hmax y] at hc
      simp only [Function.comp, hc, (excB_iff.mp hy).1, one_mul, le_refl]
    · exact cost_nonneg h u hmax y
  exact_mod_cast hz

/-- At most six exceptional vertices. -/
theorem hlen_xsL : ((xsL A u).map (tau A u)).length ≤ 6 := by
  have h12 := mul_len_le (fun p : ℕ × ℕ => Words20.cost p.1 p.2) 12 ((xsL A u).map (tau A u)) (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact vtypes_cost _ (exc_props h u hmax hk ((mem_xsL h u hmax hk x).mp hx)).2.2)
  have := hcost_xsL h u hmax hk
  omega

/-- A non-cubic exceptional vertex lists exactly its local degree of exceptional neighbours. -/
theorem choice_len {i : ℕ} (hi : i < (xsL A u).length) (hq : (tau A u ((xsL A u).getD i 0)).1 ≠ 3) :
    (choice A u i).length = (tau A u ((xsL A u).getD i 0)).1 := by
  have e1 : choice A u i = (List.range (xsL A u).length).filter
      fun j => A ((xsL A u).getD i 0) ((xsL A u).getD j 0) == 1 := by
    unfold choice
    simp only [hq, ↓reduceIte, List.filter_filter]
    apply List.filter_congr
    intro j _
    by_cases hj : j = i
    · subst hj; rw [h.loopless]; rfl
    · rw [show (j != i) = true from bne_iff_ne.mpr hj, Bool.and_true]
  rw [e1]
  set x := (xsL A u).getD i 0 with hxdef
  have hx := (mem_xsL h u hmax hk x).mp (getD_mem u hi)
  have hux := (excB_iff.mp hx).1
  have e2 := len_idx (nodup_xsL A u) (excB A u) (mem_xsL h u hmax hk) (fun y => A x y == 1)
  have e3 : (∑ y, if (excB A u y && A x y == 1) = true then (1 : ℤ) else 0) = common A u x := by
    unfold common
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h.symm y x]
    rcases h.binary u y with ey | ey <;> rcases h.binary x y with exy | exy
    · simp [excB, ey, exy]
    · simp [excB, ey, exy]
    · simp [excB, ey, exy]
    · have hg : excB A u y = true := by
        rw [excB_iff]; refine ⟨ey, fun hg => hq ?_⟩
        have hyx : A y x = 1 := by rw [h.symm]; exact exy
        have := good_nbr h u hmax hk hg hux hyx
        have := q_cast h u x
        omega
      simp [hg, ey, exy]
  have := q_cast h u x
  omega

/-- The choices are the ones the search makes. -/
theorem hc_xsL (m : ℕ) (hm : m < ((xsL A u).map (tau A u)).length) :
    (TL A u).getD m [] ∈ Words20.opts ((xsL A u).map (tau A u)) m ∧
      Words20.consistent ((xsL A u).map (tau A u)) ((TL A u).take m) m ((TL A u).getD m []) = true := by
  rw [List.length_map] at hm
  rw [TL_getD u hm]
  constructor
  · unfold Words20.opts
    rw [vs_getD u hm]
    by_cases hq : (tau A u ((xsL A u).getD m 0)).1 = 3
    · unfold choice; simp only [hq, ↓reduceIte, List.mem_singleton]
    · simp only [hq, ↓reduceIte, List.length_map]
      apply Words20.mem_chooseL _ _ (choice_len h u hmax hk hm hq)
      unfold choice; simp only [hq, ↓reduceIte]; exact List.filter_sublist
  · unfold Words20.consistent
    rw [vs_getD u hm]
    by_cases hq : (tau A u ((xsL A u).getD m 0)).1 = 3
    · simp only [hq, beq_self_eq_true, Bool.true_or]
    · simp only [hq, beq_iff_eq, false_or, List.all_eq_true, List.mem_range, Bool.or_eq_true]
      intro j hj
      have hje : j < (xsL A u).length := by omega
      rw [vs_getD u hje]
      by_cases hqj : (tau A u ((xsL A u).getD j 0)).1 = 3
      · exact Or.inl hqj
      · right
        rw [List.getD_eq_getElem?_getD]
        simp only [List.getElem?_take, hj, ↓reduceIte]
        rw [← List.getD_eq_getElem?_getD, TL_getD u hje]
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_choice u hq,
          mem_choice u hqj, h.symm ((xsL A u).getD m 0)]
        constructor
        · rintro ⟨-, h2, h3⟩; exact ⟨hm, Ne.symm h2, h3⟩
        · rintro ⟨-, h2, h3⟩; exact ⟨hje, Ne.symm h2, h3⟩

/-! ## The rules at the exceptional vertices -/

omit h hmax hk in
theorem choice_cubic {i : ℕ} (hq : (tau A u ((xsL A u).getD i 0)).1 = 3) : choice A u i = [] := by
  unfold choice; simp only [hq, ↓reduceIte]

omit h hmax hk in
theorem mem_choice' {i j : ℕ} : j ∈ choice A u i ↔ (tau A u ((xsL A u).getD i 0)).1 ≠ 3 ∧
    j < (xsL A u).length ∧ j ≠ i ∧ A ((xsL A u).getD i 0) ((xsL A u).getD j 0) = 1 := by
  by_cases hq : (tau A u ((xsL A u).getD i 0)).1 = 3
  · rw [choice_cubic u hq]
    simp only [List.not_mem_nil, ne_eq, hq, not_true_eq_false, false_and]
  · rw [mem_choice u hq]; simp only [ne_eq, hq, not_false_eq_true, true_and]

/-- The neighbour test of the search at the `i`-th exceptional vertex. -/
def pN (A : Fin 47 → Fin 47 → ℤ) (u : Fin 47) (i : ℕ) (y : Fin 47) : Bool :=
  (decide ((tau A u ((xsL A u).getD i 0)).1 ≠ 3) || decide ((tau A u y).1 ≠ 3)) && A ((xsL A u).getD i 0) y == 1

omit hmax hk in
theorem nbrs_eq {i : ℕ} (hi : i < (xsL A u).length) :
    Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i =
      (List.range (xsL A u).length).filter fun j => pN A u i ((xsL A u).getD j 0) := by
  unfold Words20.nbrsT Words20.adj
  rw [List.length_map]
  apply List.filter_congr
  intro j hj
  have hje := List.mem_range.mp hj
  rw [TL_getD u hi, TL_getD u hje, Bool.eq_iff_iff]
  unfold pN
  simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, mem_choice']
  rw [h.symm ((xsL A u).getD j 0) ((xsL A u).getD i 0)]
  have hne : A ((xsL A u).getD i 0) ((xsL A u).getD j 0) = 1 → j ≠ i := by
    rintro e rfl; rw [h.loopless] at e; norm_num at e
  constructor
  · rintro (⟨a, -, -, d⟩ | ⟨a, -, -, d⟩)
    · exact ⟨Or.inl a, d⟩
    · exact ⟨Or.inr a, d⟩
  · rintro ⟨a | a, d⟩
    · exact Or.inl ⟨a, hje, hne d, d⟩
    · exact Or.inr ⟨a, hi, Ne.symm (hne d), d⟩

omit hmax hk in
theorem nbrs_nc {i : ℕ} (hi : i < (xsL A u).length) (hq : (tau A u ((xsL A u).getD i 0)).1 ≠ 3) :
    Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i = choice A u i := by
  rw [nbrs_eq h u hi]
  unfold choice
  simp only [hq, ↓reduceIte, List.filter_filter]
  apply List.filter_congr
  intro j _
  unfold pN
  by_cases hj : j = i
  · subst hj; rw [h.loopless]; simp
  · rw [show (j != i) = true from bne_iff_ne.mpr hj, Bool.and_true, decide_eq_true hq, Bool.true_or,
      Bool.true_and]

omit h hmax hk in
theorem nbrs_nodup {i : ℕ} : (Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i).Nodup := by
  unfold Words20.nbrsT; exact List.nodup_range.filter _

omit h hmax hk in
theorem g_inj {j l : ℕ} (hj : j < (xsL A u).length) (hl : l < (xsL A u).length) (hne : j ≠ l) :
    (xsL A u).getD j 0 ≠ (xsL A u).getD l 0 := by
  intro e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl] at e
  exact hne (((nodup_xsL A u).getElem_inj_iff).mp (by simpa using e))

omit hmax hk in
theorem nb_mem {i j : ℕ} (hi : i < (xsL A u).length)
    (hj : j ∈ Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i) :
    j < (xsL A u).length ∧ A ((xsL A u).getD i 0) ((xsL A u).getD j 0) = 1 ∧
      ((tau A u ((xsL A u).getD i 0)).1 ≠ 3 ∨ (tau A u ((xsL A u).getD j 0)).1 ≠ 3) := by
  rw [nbrs_eq h u hi, List.mem_filter, List.mem_range] at hj
  unfold pN at hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
  exact ⟨hj.1, hj.2.2, hj.2.1⟩

omit h hmax hk in
theorem len_filter {xs : List (Fin 47)} (hn : xs.Nodup) (P : Fin 47 → Bool) (hP : ∀ x, x ∈ xs ↔ P x = true)
    (p : Fin 47 → Bool) : ((xs.filter p).length : ℤ) = ∑ y, if (P y && p y) = true then (1 : ℤ) else 0 := by
  have := sum_list (hn.filter p) (fun y => P y && p y) (by intro x; simp [List.mem_filter, hP]) (fun _ => (1 : ℤ))
  simpa using this

omit hmax hk in
theorem rr_cast {y : Fin 47} (hy : A u y = 1) : ((Words20.rr (tau A u y).1 : ℕ) : ℤ) = 3 - common A u y := by
  have := q_cast h u y; have := h.red_cap u y hy; unfold Words20.rr; omega

/-- The number of local vertices of local degree `c < 3` is the number of exceptional ones. -/
theorem count_q (c : ℕ) (hc : c < 3) :
    ((((xsL A u).map (tau A u)).filter fun p => p.1 == c).length : ℤ) =
      ∑ v, A u v * (if common A u v = c then 1 else 0) := by
  rw [List.filter_map, List.length_map]
  rw [len_filter (nodup_xsL A u) (excB A u) (mem_xsL h u hmax hk)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e1 := q_cast h u v
  rcases h.binary u v with e | e
  · simp [excB, e]
  · by_cases hg : Good A u v
    · have hb : excB A u v = false := by
        cases hb : excB A u v
        · rfl
        · exact absurd hg (excB_iff.mp hb).2
      have : common A u v ≠ c := by have := hg.2.1; omega
      simp [hb, e, this]
    · have hb : excB A u v = true := excB_iff.mpr ⟨e, hg⟩
      simp only [hb, Bool.true_and, Function.comp, beq_iff_eq, e, one_mul]
      by_cases hq : common A u v = c
      · rw [ite_eq_left (by omega : (tau A u v).1 = c), ite_eq_left hq]
      · rw [ite_eq_right (by omega : ¬(tau A u v).1 = c), ite_eq_right hq]

/-- **The handshake**: `Σ r` over the exceptional vertices is odd. -/
theorem hpar_xsL : (((xsL A u).map (tau A u)).map fun p => Words20.rr p.1).sum % 2 = 1 := by
  rw [List.map_map, sum_list (nodup_xsL A u) (excB A u) (mem_xsL h u hmax hk)]
  have hz : ((∑ y, if excB A u y = true then (Function.comp (fun p : ℕ × ℕ => Words20.rr p.1) (tau A u)) y
      else 0 : ℕ) : ℤ) = ∑ x, A u x * (3 - common A u x) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases h.binary u y with e | e
    · simp [excB, e]
    · by_cases hg : Good A u y
      · have hb : excB A u y = false := by
          cases hb : excB A u y
          · rfl
          · exact absurd hg (excB_iff.mp hb).2
        simp [hb, e, hg.2.1]
      · have hb : excB A u y = true := excB_iff.mpr ⟨e, hg⟩
        simp only [hb, ↓reduceIte, Function.comp, e, one_mul]
        exact rr_cast h u e
  obtain ⟨m, hm⟩ := r_sum_odd h u hk
  omega

/-- **The bridge**: if the configuration of exceptional vertices is admissible, it is one of the five words. -/
theorem words_xsL (hadm : Words20.adm ((xsL A u).map (tau A u)) (TL A u) = true) :
    Words20.isWord ((xsL A u).map (tau A u)) (TL A u) = true :=
  Words20.words_sound _ (pick_xsL A u) (hlen_xsL h u hmax hk) (hcost_xsL h u hmax hk) (TL A u)
    (by simp [TL]) (hc_xsL h u hmax hk) hadm

/-- The `i`-th exceptional vertex is local and exceptional. -/
theorem xs_exc {i : ℕ} (hi : i < (xsL A u).length) : excB A u ((xsL A u).getD i 0) = true :=
  (mem_xsL h u hmax hk _).mp (getD_mem u hi)

/-- At most three exceptional neighbours. -/
theorem ruleLen {i : ℕ} (hi : i < (xsL A u).length) :
    (Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i).length ≤ 3 := by
  have e2 := len_idx (nodup_xsL A u) (excB A u) (mem_xsL h u hmax hk) (pN A u i)
  rw [← nbrs_eq h u hi] at e2
  have hux := (excB_iff.mp (xs_exc h u hmax hk hi)).1
  have hle : (∑ y, if (excB A u y && pN A u i y) = true then (1 : ℤ) else 0) ≤ common A u ((xsL A u).getD i 0) := by
    unfold common
    refine Finset.sum_le_sum fun y _ => ?_
    rw [h.symm y ((xsL A u).getD i 0)]
    split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      have e := (excB_iff.mp hc.1).1
      have hc2 := hc.2
      unfold pN at hc2; simp only [Bool.and_eq_true, beq_iff_eq] at hc2
      rw [e, hc2.2]; norm_num
    · rcases h.binary u y with a | a <;> rcases h.binary ((xsL A u).getD i 0) y with b | b <;> rw [a, b] <;> norm_num
  have := h.red_cap u _ hux
  omega

/-- The two-page bound at `B`. -/
theorem ruleB {i : ℕ} (hi : i < (xsL A u).length) (hq : (tau A u ((xsL A u).getD i 0)).1 = 2) (j l : ℕ)
    (hnb : Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i = [j, l]) :
    1 + Words20.rr (((xsL A u).map (tau A u)).getD j (0, 0)).1 +
      Words20.rr (((xsL A u).map (tau A u)).getD l (0, 0)).1 ≤ (tau A u ((xsL A u).getD i 0)).2 := by
  have hj := nb_mem h u hi (j := j) (by rw [hnb]; simp)
  have hl := nb_mem h u hi (j := l) (by rw [hnb]; simp)
  have hjl : j ≠ l := by have := nbrs_nodup (A := A) u (i := i); rw [hnb] at this; simpa using this
  rw [vs_getD u hj.1, vs_getD u hl.1]
  have hne := g_inj u hj.1 hl.1 hjl
  have hux := (excB_iff.mp (xs_exc h u hmax hk hi)).1
  have huy := (excB_iff.mp (xs_exc h u hmax hk hj.1)).1
  have huz := (excB_iff.mp (xs_exc h u hmax hk hl.1)).1
  have := loss_ge h u hmax hk hux huy huz hj.2.1 hl.2.1 hne
  have := rr_cast h u huy; have := rr_cast h u huz
  have := q_cast h u ((xsL A u).getD i 0); have := a_cast u hmax ((xsL A u).getD i 0)
  omega

/-- At `L`: the loss is positive, at least the two largest neighbouring `r`, and the walk rule holds. -/
theorem ruleL {i : ℕ} (hi : i < (xsL A u).length) (hq : (tau A u ((xsL A u).getD i 0)).1 = 3) :
    1 ≤ (tau A u ((xsL A u).getD i 0)).2 ∧
      Words20.top2 ((Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i).map
        fun j => Words20.rr (((xsL A u).map (tau A u)).getD j (0, 0)).1) ≤ (tau A u ((xsL A u).getD i 0)).2 ∧
      5 + (((xsL A u).map (tau A u)).filter fun p => p.1 == 0).length ≤
        2 * ((Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i).map
          fun j => Words20.rr (((xsL A u).map (tau A u)).getD j (0, 0)).1).sum +
          2 * (((xsL A u).map (tau A u)).filter fun p => p.1 == 1).length +
            (((xsL A u).map (tau A u)).filter fun p => p.1 == 2).length := by
  have hxe := xs_exc h u hmax hk hi
  have hux := (excB_iff.mp hxe).1
  have eq := q_cast h u ((xsL A u).getD i 0)
  have ea := a_cast u hmax ((xsL A u).getD i 0)
  have hq3 : common A u ((xsL A u).getD i 0) = 3 := by omega
  have ha1 : 1 ≤ (tau A u ((xsL A u).getD i 0)).2 := by
    by_contra hlt
    exact (excB_iff.mp hxe).2 ⟨hux, hq3, by omega⟩
  have hmap : (Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i).map
      (fun j => Words20.rr (((xsL A u).map (tau A u)).getD j (0, 0)).1) =
      (Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i).map
      (fun j => Words20.rr (tau A u ((xsL A u).getD j 0)).1) :=
    List.map_congr_left fun j hj => by rw [vs_getD u (nb_mem h u hi hj).1]
  -- the two-page bound at `L` with one or two neighbours from the list
  have pair : ∀ j ∈ Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i,
      ∀ l ∈ Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i, j ≠ l →
      Words20.rr (tau A u ((xsL A u).getD j 0)).1 + Words20.rr (tau A u ((xsL A u).getD l 0)).1 ≤
        (tau A u ((xsL A u).getD i 0)).2 := by
    intro j hj l hl hjl
    have mj := nb_mem h u hi hj
    have ml := nb_mem h u hi hl
    have huy := (excB_iff.mp (xs_exc h u hmax hk mj.1)).1
    have huz := (excB_iff.mp (xs_exc h u hmax hk ml.1)).1
    have := loss_ge h u hmax hk hux huy huz mj.2.1 ml.2.1 (g_inj u mj.1 ml.1 hjl)
    have := rr_cast h u huy; have := rr_cast h u huz
    omega
  have single : ∀ j ∈ Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i,
      Words20.rr (tau A u ((xsL A u).getD j 0)).1 ≤ (tau A u ((xsL A u).getD i 0)).2 := by
    intro j hj
    have mj := nb_mem h u hi hj
    have huy := (excB_iff.mp (xs_exc h u hmax hk mj.1)).1
    have hyx : A ((xsL A u).getD j 0) ((xsL A u).getD i 0) = 1 := by rw [h.symm]; exact mj.2.1
    obtain ⟨z, hzy, huz, hzx⟩ := other_page h huy hyx (by omega)
    have hxz : A ((xsL A u).getD i 0) z = 1 := by rw [h.symm]; exact hzx
    have := loss_ge h u hmax hk hux huy huz mj.2.1 hxz (Ne.symm hzy)
    have := rr_cast h u huy; have := h.red_cap u z huz
    omega
  refine ⟨ha1, ?_, ?_⟩
  · rw [hmap]
    exact top2_le _ _ _ (nbrs_nodup u) (ruleLen h u hmax hk hi) single pair
  · have hdL : deg A ((xsL A u).getD i 0) < 17 := by omega
    have r10 := rule10 h u hmax hk hux hq3 hdL
    have cI := count_q h u hmax hk 0 (by norm_num)
    have cF := count_q h u hmax hk 1 (by norm_num)
    have cB := count_q h u hmax hk 2 (by norm_num)
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at cI cF cB
    have hs := sum_idx (nodup_xsL A u) (excB A u) (mem_xsL h u hmax hk) (pN A u i)
      (fun y => Words20.rr (tau A u y).1)
    beta_reduce at hs
    rw [← nbrs_eq h u hi] at hs
    have cS : ((((Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i).map
        fun j => Words20.rr (tau A u ((xsL A u).getD j 0)).1).sum : ℕ) : ℤ) =
        ∑ y, A u y * A ((xsL A u).getD i 0) y * (3 - common A u y) := by
      rw [hs]; push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases h.binary u y with a | a
      · simp [excB, a]
      rcases h.binary ((xsL A u).getD i 0) y with b | b
      · have hp : pN A u i y = false := by unfold pN; rw [b]; simp
        rw [hp, b]; simp
      by_cases hqy : common A u y = 3
      · have : pN A u i y = false := by
          have := q_cast h u y
          unfold pN; simp only [ne_eq, hq, not_true_eq_false, decide_false, Bool.false_or, Bool.and_eq_false_iff,
            decide_eq_false_iff_not, Decidable.not_not]; left; omega
        simp [this, hqy]
      · have hb : excB A u y = true := excB_iff.mpr ⟨a, fun hg => hqy hg.2.1⟩
        have : pN A u i y = true := by
          have := q_cast h u y
          unfold pN; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, b, and_true]
          right; omega
        simp only [hb, this, Bool.and_self, ↓reduceIte, a, b, one_mul]
        exact rr_cast h u a
    rw [hmap]
    omega

/-- The triangle identity at two `F` of loss 0. -/
theorem ruleFF {i : ℕ} (hi : i < (xsL A u).length) (hq : (tau A u ((xsL A u).getD i 0)).1 = 1)
    (ha : (tau A u ((xsL A u).getD i 0)).2 = 0) (j : ℕ)
    (hnb : Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) i = [j]) :
    ¬((((xsL A u).map (tau A u)).getD j (0, 0)).1 = 1 ∧ (((xsL A u).map (tau A u)).getD j (0, 0)).2 = 0) := by
  have mj := nb_mem h u hi (j := j) (by rw [hnb]; simp)
  rw [vs_getD u mj.1]
  rintro ⟨hqj, haj⟩
  have hux := (excB_iff.mp (xs_exc h u hmax hk hi)).1
  have huy := (excB_iff.mp (xs_exc h u hmax hk mj.1)).1
  have := q_cast h u ((xsL A u).getD i 0); have := a_cast u hmax ((xsL A u).getD i 0)
  have := q_cast h u ((xsL A u).getD j 0); have := a_cast u hmax ((xsL A u).getD j 0)
  exact ff_rule h u hk hux huy (by omega) (by omega) mj.2.1 (by omega) (by omega)

/-- **The configuration is admissible.** -/
theorem adm_xsL : Words20.adm ((xsL A u).map (tau A u)) (TL A u) = true := by
  refine adm_of _ _ (hpar_xsL h u hmax hk) (fun i hi' => ?_)
  have hi : i < (xsL A u).length := by simpa using hi'
  rw [vs_getD u hi]
  have hq3 := (exc_props h u hmax hk (xs_exc h u hmax hk hi)).1
  have := q_cast h u ((xsL A u).getD i 0)
  refine ⟨fun hq => ?_, fun _ => ruleLen h u hmax hk hi, ruleB h u hmax hk hi, ruleL h u hmax hk hi,
    ruleFF h u hmax hk hi⟩
  rw [nbrs_nc h u hi (by omega)]
  exact choice_len h u hmax hk hi (by omega)

/-- **The five words** at `u`. -/
theorem word_xsL : Words20.isWord ((xsL A u).map (tau A u)) (TL A u) = true :=
  words_xsL h u hmax hk (adm_xsL h u hmax hk)

/-! ## The good component -/

omit hmax hk in
/-- Every local vertex is good or exceptional, not both. -/
theorem split_local (f : Fin 47 → ℤ) :
    (∑ y, if (A u y = 1 ∧ common A u y = 3 ∧ deg A y = deg A u) then f y else 0) +
      (∑ y, if excB A u y = true then f y else 0) = ∑ y, A u y * f y := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases h.binary u y with e | e
  · have hb : excB A u y = false := by simp [excB, e]
    simp [hb, e]
  · by_cases hg : Good A u y
    · have hb : excB A u y = false := by
        cases hb : excB A u y
        · rfl
        · exact absurd hg (excB_iff.mp hb).2
      have hg' : A u y = 1 ∧ common A u y = 3 ∧ deg A y = deg A u := hg
      simp only [hg', and_self, ↓reduceIte, hb, Bool.false_eq_true, add_zero, one_mul]
    · have hb : excB A u y = true := excB_iff.mpr ⟨e, hg⟩
      have hg' : ¬(A u y = 1 ∧ common A u y = 3 ∧ deg A y = deg A u) := hg
      rw [ite_eq_right hg', ite_eq_left hb, e, one_mul, zero_add]

/-- The good local vertices. -/
def goodSet (A : Fin 47 → Fin 47 → ℤ) (u : Fin 47) : Finset (Fin 47) :=
  Finset.univ.filter fun x => A u x = 1 ∧ common A u x = 3 ∧ deg A x = deg A u

omit h hmax hk in
theorem mem_goodSet {x : Fin 47} : x ∈ goodSet A u ↔ Good A u x := by
  unfold goodSet Good; simp

/-- `17 = #good + #exceptional`. -/
theorem card_goodSet : ((goodSet A u).card : ℤ) + (xsL A u).length = 17 := by
  have e1 := split_local h u (fun _ => (1 : ℤ))
  have e2 := sum_list (nodup_xsL A u) (excB A u) (mem_xsL h u hmax hk) (fun _ => (1 : ℤ))
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at e2
  have e3 : ((goodSet A u).card : ℤ) =
      ∑ y, if (A u y = 1 ∧ common A u y = 3 ∧ deg A y = deg A u) then (1 : ℤ) else 0 := by
    unfold goodSet; rw [Finset.natCast_card_filter]
  have e4 : ∑ y, A u y * (1 : ℤ) = 17 := by simp only [mul_one]; rw [← hk]; rfl
  rw [e3]
  linarith

/-- A local neighbour of a good vertex is good or an exceptional cubic vertex. -/
theorem good_closed {x y : Fin 47} (hx : x ∈ goodSet A u) (hy : A u y = 1) (hxy : A x y = 1) :
    y ∈ goodSet A u ∨ (excB A u y = true ∧ (tau A u y).1 = 3) := by
  have hq := good_nbr h u hmax hk (mem_goodSet u |>.mp hx) hy hxy
  by_cases hg : Good A u y
  · exact Or.inl ((mem_goodSet u).mpr hg)
  · right; refine ⟨excB_iff.mpr ⟨hy, hg⟩, ?_⟩
    have := q_cast h u y; omega

omit h hmax hk in
theorem qs_mem {y : Fin 47} (hy : y ∈ xsL A u) : (tau A u y).1 ∈ ((xsL A u).map (tau A u)).map Prod.fst := by
  simp only [List.map_map, List.mem_map, Function.comp]; exact ⟨y, hy, rfl⟩

/-- Words without a cubic exceptional vertex: the good vertices are closed. -/
theorem comp_no3 (h3 : 3 ∉ ((xsL A u).map (tau A u)).map Prod.fst) : GoodComp A u (goodSet A u) := by
  refine ⟨fun x hx => (mem_goodSet u).mp hx, fun x hx y hy hxy => ?_⟩
  rcases good_closed h u hmax hk hx hy hxy with hg | ⟨he, h3y⟩
  · exact hg
  · exact absurd (h3y ▸ qs_mem u ((mem_xsL h u hmax hk y).mpr he)) h3

/-- Words `IFL` and `FBL`: the good vertices with the vertex `L`. -/
theorem comp_L {a b c : Fin 47} (hxs : xsL A u = [a, b, c]) (ha : (tau A u a).1 ≠ 3) (hb : (tau A u b).1 ≠ 3)
    (hc : (tau A u c).1 = 3) (hnb : Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) 2 = [1]) :
    ∃ (C : Finset (Fin 47)) (v0 : Fin 47), C.card = 15 ∧ Comp15 A u C v0 := by
  have he : (xsL A u).length = 3 := by rw [hxs]; rfl
  have g0 : (xsL A u).getD 0 0 = a := by rw [hxs]; rfl
  have g1 : (xsL A u).getD 1 0 = b := by rw [hxs]; rfl
  have g2 : (xsL A u).getD 2 0 = c := by rw [hxs]; rfl
  have hcx : excB A u c = true := (mem_xsL h u hmax hk c).mp (by rw [hxs]; simp)
  have huc := (excB_iff.mp hcx).1
  have hcg := (excB_iff.mp hcx).2
  have hcb : A c b = 1 := by
    have := (nb_mem h u (i := 2) (by omega) (j := 1) (by rw [hnb]; simp)).2.1
    rwa [g2, g1] at this
  have hca : A c a = 0 := by
    have h0 : (0 : ℕ) ∉ Words20.nbrsT ((xsL A u).map (tau A u)).length (TL A u) 2 := by rw [hnb]; simp
    rw [nbrs_eq h u (by omega), List.mem_filter, List.mem_range] at h0
    unfold pN at h0
    rw [g0, g2] at h0
    simp only [ne_eq, hc, not_true_eq_false, decide_false, ha, not_false_eq_true, decide_true, Bool.false_or,
      Bool.true_and, beq_iff_eq, not_and] at h0
    rcases h.binary c a with e | e
    · exact e
    · exact absurd e (h0 (by omega))
  have hcard : (goodSet A u).card = 14 := by have := card_goodSet h u hmax hk; rw [he] at this; omega
  have hcn : c ∉ goodSet A u := fun hm => hcg ((mem_goodSet u).mp hm)
  have hdis : Disjoint (goodSet A u) {c} := Finset.disjoint_singleton_right.mpr hcn
  refine ⟨goodSet A u ∪ {c}, c, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hcard, Finset.card_singleton]
  have memC : ∀ x, x ∈ goodSet A u ∪ {c} → x ≠ c → x ∈ goodSet A u := by
    intro x hx hxc
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hx
    · exact absurd (Finset.mem_singleton.mp hx) hxc
  refine ⟨Finset.mem_union_right _ (Finset.mem_singleton_self c), huc,
    fun x hx hxc => (mem_goodSet u).mp (memC x hx hxc), fun x hx hxc y hy hxy => ?_, ?_, ?_⟩
  · rcases good_closed h u hmax hk (memC x hx hxc) hy hxy with hg | ⟨hey, h3y⟩
    · exact Finset.mem_union_left _ hg
    · have hm := (mem_xsL h u hmax hk y).mpr hey
      rw [hxs] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd h3y ha
      · exact absurd h3y hb
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · rw [Finset.sum_union hdis, Finset.sum_singleton, h.loopless, add_zero]
    have e1 := split_local h u (fun y => A c y)
    have e2 := sum_list (nodup_xsL A u) (excB A u) (mem_xsL h u hmax hk) (fun y => A c y)
    rw [hxs] at e2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hca, hcb, h.loopless] at e2
    have e3 : ∑ y, A u y * A c y = 3 := by
      have := q_cast h u c
      have hq3 : common A u c = 3 := by omega
      unfold common at hq3
      rw [← hq3]; exact Finset.sum_congr rfl fun y _ => by rw [h.symm c y]
    have e4 : ∑ y ∈ goodSet A u, A c y =
        ∑ y, if (A u y = 1 ∧ common A u y = 3 ∧ deg A y = deg A u) then A c y else 0 := by
      unfold goodSet; rw [Finset.sum_filter]
    rw [e4]; linarith
  · have := hmax c
    have := q_cast h u c
    by_contra hge
    exact hcg ⟨huc, by omega, by omega⟩

/-- **The components**: the good vertices form a closed set of 14 or 16 vertices, or 14 with the vertex
`L` of two good neighbours. -/
theorem components17 :
    (∃ C : Finset (Fin 47), C.card = 14 ∧ GoodComp A u C) ∨
    (∃ (C : Finset (Fin 47)) (v0 : Fin 47), C.card = 15 ∧ Comp15 A u C v0) ∨
    (∃ C : Finset (Fin 47), C.card = 16 ∧ GoodComp A u C) := by
  have hw := word_xsL h u hmax hk
  unfold Words20.isWord at hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
  have hlen : ∀ l : List ℕ, ((xsL A u).map (tau A u)).map Prod.fst = l → (xsL A u).length = l.length := by
    intro l hl; rw [← hl]; simp
  have hcard := card_goodSet h u hmax hk
  rcases hw with ((((hq | hq) | ⟨⟨hq, -⟩, -⟩) | ⟨⟨hq, -⟩, h2⟩) | ⟨⟨⟨hq, -⟩, -⟩, h2⟩)
  · right; right
    refine ⟨goodSet A u, ?_, comp_no3 h u hmax hk (by rw [hq]; simp)⟩
    have := hlen _ hq; simp only [List.length_cons, List.length_nil] at this; omega
  · left
    refine ⟨goodSet A u, ?_, comp_no3 h u hmax hk (by rw [hq]; simp)⟩
    have := hlen _ hq; simp only [List.length_cons, List.length_nil] at this; omega
  · left
    refine ⟨goodSet A u, ?_, comp_no3 h u hmax hk (by rw [hq]; simp)⟩
    have := hlen _ hq; simp only [List.length_cons, List.length_nil] at this; omega
  all_goals
    right; left
    obtain ⟨a, b, c, hxs⟩ := List.length_eq_three.mp (hlen _ hq)
    rw [hxs] at hq
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hq
    exact comp_L h u hmax hk hxs (by omega) (by omega) (by omega) h2

end K17

end Bridge20

end LeapsInBounds.Proofs.BookRamseyRow4
