module

public import LeapsInBounds.Proofs.BookRamseyGen.HistCov
public import LeapsInBounds.Proofs.BookRamseyGen.R3Row

/-!
# Book Ramsey cells: the leaf enumeration with the weighted triangle rows

`covR` is `covA` (`HistCov`) with one more accumulator for each cut parameter `t` of a list `ts`: the partial sum of
the weighted triangle row `∑ n_d r3G t d` (`R3Row`). A branch is cut off as in `covA`, or when for some `t` the partial sum plus the
largest remaining value times the remaining count is negative: then every completion violates the row `R3_t`, which
holds in every graph of the cell (`r3_hist`). At a leaf the test `cov` runs only if every row is nonnegative.

`covR_enumA`: every histogram listed by `enumA` violates one of the rows or passes `cov`. `upper_of_covR` has the same
form as `upper_of_cov`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- The weighted triangle row at the cut parameter `t / 3`, at degree `d`. -/
def r3N (t : ℤ) (d : ℕ) : ℤ := r3G t (d : ℤ)

/-- Some row `t` of `ts` with accumulator `a` (the two lists in parallel) has `a + (max over ds) * left < 0`. -/
def r3Cut : List ℤ → List ℕ → ℕ → List ℤ → Bool
  | t :: ts, ds, left, a :: aG => decide (a + maxL (ds.map (r3N t)) * (left : ℤ) < 0) || r3Cut ts ds left aG
  | _, _, _, _ => false

/-- The accumulators after choosing `k` vertices of degree `d`. -/
def r3Step : List ℤ → ℕ → ℕ → List ℤ → List ℤ
  | t :: ts, d, k, a :: aG => (a + r3N t d * (k : ℤ)) :: r3Step ts d k aG
  | _, _, _, _ => []

/-- `k l`, with the entries of `l` evaluated first. -/
def forceZs {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | z :: l, k => forceInt z (fun z' => forceZs l (fun l' => k (z' :: l')))

omit [Cell] in
theorem forceZs_eq {α : Type} : ∀ (l : List ℤ) (k : List ℤ → α), forceZs l k = k l
  | [], _ => rfl
  | z :: l, k => by simp only [forceZs, forceInt_eq, forceZs_eq l]

theorem r3Cut_map (g : ℤ → ℤ) (ds : List ℕ) (left : ℕ) : ∀ ts : List ℤ,
    r3Cut ts ds left (ts.map g) = true → ∃ t ∈ ts, g t + maxL (ds.map (r3N t)) * (left : ℤ) < 0
  | [], h => by simp [r3Cut] at h
  | t :: ts, h => by
    simp only [List.map_cons, r3Cut, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨t, List.mem_cons_self .., h⟩
    · obtain ⟨t', ht', h'⟩ := r3Cut_map g ds left ts h
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

theorem r3Step_map (g : ℤ → ℤ) (d k : ℕ) : ∀ ts : List ℤ,
    r3Step ts d k (ts.map g) = ts.map (fun t => g t + r3N t d * (k : ℤ))
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, r3Step, r3Step_map g d k ts]

/-- `covA` with the triangle-row accumulators `aG` (one for each `t ∈ ts`). -/
def covR (cov : List ℕ → Bool) (ts : List ℤ) : List ℕ → ℕ → ℤ → ℤ → ℤ → List ℤ → List ℕ → Bool
  | [], left, aF, aP, aD, aG, pre =>
      !(decide (left = 0) && decide (aF % 2 = 0) && decide (aP ≤ aF) && decide (aD % 2 = 0)) ||
        r3Cut ts [] 0 aG || cov pre.reverse
  | d :: ds, left, aF, aP, aD, aG, pre =>
      (List.range (left + 1)).all (fun (k : ℕ) =>
        forceInt (aF + fN d * (k : ℤ)) (fun aF' => forceNat (left - k) (fun left' =>
          decide (aF' + maxL (ds.map fN) * (left' : ℤ) < 0) ||
            forceZs (r3Step ts d k aG) (fun aG' =>
              r3Cut ts ds left' aG' ||
                forceInt (aP + pN d * (k : ℤ)) (fun aP' => forceInt (aD + iN d * (k : ℤ)) (fun aD' =>
                  covR cov ts ds left' aF' aP' aD' aG' (k :: pre)))))))

/-- Members of `enumA` have the length of the degree list and the given total. -/
theorem enumA_shape : ∀ (ds : List ℕ) (left : ℕ) (aF aP aD : ℤ) (v : List ℕ), v ∈ enumA ds left aF aP aD →
    v.length = ds.length ∧ v.sum = left
  | [], left, aF, aP, aD, v, hv => by
    simp only [enumA] at hv
    split_ifs at hv with hc
    · simp only [List.mem_singleton] at hv
      subst hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨rfl, by simp [hc.1.1.1]⟩
    · simp at hv
  | d :: ds, left, aF, aP, aD, v, hv => by
    simp only [enumA, List.mem_flatMap, List.mem_range, forceInt_eq, forceNat_eq] at hv
    obtain ⟨k, hk, hv⟩ := hv
    split_ifs at hv
    · simp at hv
    · simp only [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      obtain ⟨h1, h2⟩ := enumA_shape ds _ _ _ _ w hw
      refine ⟨by simp [h1], ?_⟩
      simp only [List.sum_cons, h2]
      omega

omit [Cell] in
theorem dotL_le (g : ℕ → ℤ) : ∀ (ds v : List ℕ), v.length = ds.length →
    dotL g ds v ≤ maxL (ds.map g) * ((v.sum : ℕ) : ℤ)
  | [], [], _ => by simp [dotL]
  | d :: ds, k :: v, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := dotL_le g ds v h
    have hd : g d ≤ maxL ((d :: ds).map g) := le_maxL _ _ (by simp)
    have hs : maxL (ds.map g) ≤ maxL ((d :: ds).map g) ∨ ds = [] := by
      rcases ds with _ | ⟨e, ds⟩
      · right; rfl
      · left
        simp only [List.map_cons, maxL]
        exact le_max_right _ _
    simp only [dotL, List.sum_cons, Nat.cast_add]
    rcases hs with hs | rfl
    · have h0 : (0 : ℤ) ≤ ((v.sum : ℕ) : ℤ) := Int.natCast_nonneg _
      have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hd hk, mul_le_mul_of_nonneg_right hs h0]
    · simp only [List.length_nil, List.length_eq_zero_iff] at h
      subst h
      simp only [dotL, List.sum_nil, Nat.cast_zero, add_zero]
      exact mul_le_mul_of_nonneg_right hd (Int.natCast_nonneg _)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Every histogram listed by `enumA` violates one of the rows of `ts` or passes `cov`. -/
theorem covR_enumA (cov : List ℕ → Bool) (ts : List ℤ) : ∀ (ds : List ℕ) (left : ℕ) (aF aP aD : ℤ)
    (g : ℤ → ℤ) (pre : List ℕ), covR cov ts ds left aF aP aD (ts.map g) pre = true →
    ∀ v ∈ enumA ds left aF aP aD, (∃ t ∈ ts, g t + dotL (r3N t) ds v < 0) ∨ cov (pre.reverse ++ v) = true
  | [], left, aF, aP, aD, g, pre, h, v, hv => by
    simp only [enumA] at hv
    split_ifs at hv with hc
    · simp only [List.mem_singleton] at hv
      subst hv
      simp only [covR, hc, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
      rcases h with h | h
      · left
        obtain ⟨t, ht, h⟩ := r3Cut_map g [] 0 ts h
        exact ⟨t, ht, by simpa [dotL] using h⟩
      · right; simpa using h
    · simp at hv
  | d :: ds, left, aF, aP, aD, g, pre, h, v, hv => by
    simp only [enumA, List.mem_flatMap, List.mem_range, forceInt_eq, forceNat_eq] at hv
    obtain ⟨k, hk, hv⟩ := hv
    split_ifs at hv with hp
    · simp at hv
    · simp only [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      simp only [covR, List.all_eq_true, List.mem_range, forceInt_eq, forceNat_eq, forceZs_eq] at h
      have hk' := h k hk
      simp only [hp, decide_false, Bool.false_or, r3Step_map, Bool.or_eq_true] at hk'
      have shape := enumA_shape ds _ _ _ _ w hw
      rcases hk' with hc | hc
      · left
        obtain ⟨t, ht, hlt⟩ := r3Cut_map (fun t => g t + r3N t d * (k : ℤ)) ds (left - k) ts hc
        refine ⟨t, ht, ?_⟩
        have hb := dotL_le (r3N t) ds w shape.1
        rw [shape.2] at hb
        simp only [dotL]
        linarith
      · have := covR_enumA cov ts ds _ _ _ _ (fun t => g t + r3N t d * (k : ℤ)) (k :: pre) hc w hw
        rcases this with ⟨t, ht, hlt⟩ | hcov
        · left
          refine ⟨t, ht, ?_⟩
          simp only [dotL]
          linarith
        · right
          simpa [List.reverse_cons, List.append_assoc] using hcov

omit [Cell] in
theorem dotL_map (g : ℕ → ℤ) (k : ℕ → ℕ) : ∀ ds : List ℕ,
    dotL g ds (ds.map k) = (ds.map (fun d => (k d : ℤ) * g d)).sum
  | [] => rfl
  | d :: ds => by simp only [List.map_cons, dotL, List.sum_cons, dotL_map g k ds]; ring

/-- A histogram that violates a weighted triangle row has no graph. -/
theorem noHist_of_r3 (vals hv : List ℕ) (hnd : vals.Nodup) (hlen : hv.length = vals.length) (t : ℤ)
    (h : dotL (r3N t) vals hv < 0) : NoHist vals hv := by
  intro G _ red blue deg hcnt
  classical
  have hv' : hv = vals.map (nDeg G) := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have := hcnt i (by simpa [hlen] using h1)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [hlen] using h1),
      List.getElem?_eq_getElem h1, Option.getD_some] at this
    simp only [List.getElem_map, nDeg]
    exact this.symm
  have hr := r3_hist G vals hnd deg red blue t
  rw [hv', dotL_map] at h
  have e : (vals.map (fun d => (nDeg G d : ℤ) * r3N t d)).sum =
      (vals.map (fun d => (nDeg G d : ℤ) * r3G t (d : ℤ))).sum := rfl
  linarith

/-- If the window is complete, every leaf of the enumeration that satisfies the weighted triangle rows of `ts` passes `cov`, and
`cov` excludes its histogram, then `R(B_m, B_n) ≤ N`. -/
theorem upper_of_covR (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (ts : List ℤ) (cov : List ℕ → Bool)
    (hw : histWin vals fs ps M = true) (hc : covR cov ts vals Cell.N 0 0 0 (ts.map (fun _ => 0)) [] = true)
    (hno : ∀ hv, cov hv = true → NoHist vals hv) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  have hnd : vals.Nodup := by
    simp only [histWin, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.1.1.1.1
  apply upper_of_acc vals fs ps M (enumA vals Cell.N 0 0 0)
  · simp only [histAcc, decide_true, Bool.and_true]
    exact hw
  · intro hv hmem
    rcases covR_enumA cov ts vals _ _ _ _ (fun _ => 0) [] hc hv hmem with ⟨t, _, hlt⟩ | hcov
    · exact noHist_of_r3 vals hv hnd (enumA_shape _ _ _ _ _ _ hmem).1 t (by simpa using hlt)
    · exact hno hv (by simpa using hcov)

/-! ## Cutting the enumeration at prefixes -/

/-- The triangle-row accumulators of a prefix `pre` of counts. -/
def r3Acc (ts : List ℤ) (vals pre : List ℕ) : List ℤ := ts.map (fun t => dotL (r3N t) vals pre)

/-- The subtree of `covR` below the prefix `pre`. -/
def nodeR (cov : List ℕ → Bool) (ts : List ℤ) (vals pre : List ℕ) : Bool :=
  covR cov ts (vals.drop pre.length) (Cell.N - pre.sum) (dotL fN vals pre) (dotL pN vals pre) (dotL iN vals pre)
    (r3Acc ts vals pre) pre.reverse

/-- The prefix `pre` is cut off by the budget test or by one of the weighted triangle rows. -/
def prunedR (ts : List ℤ) (vals pre : List ℕ) : Bool :=
  decide (dotL fN vals pre + maxL ((vals.drop pre.length).map fN) * ((Cell.N - pre.sum : ℕ) : ℤ) < 0) ||
    r3Cut ts (vals.drop pre.length) (Cell.N - pre.sum) (r3Acc ts vals pre)

theorem nodeR_root (cov : List ℕ → Bool) (ts : List ℤ) (vals : List ℕ) :
    nodeR cov ts vals [] = covR cov ts vals Cell.N 0 0 0 (ts.map (fun _ => 0)) [] := by
  simp only [nodeR, r3Acc, List.length_nil, List.drop_zero, List.sum_nil, Nat.sub_zero, List.reverse_nil]
  cases vals <;> rfl

/-- A node is checked if each child is pruned or checked. -/
theorem nodeR_of_children (cov : List ℕ → Bool) (ts : List ℤ) (vals pre : List ℕ) (hlen : pre.length < vals.length)
    (h : ∀ k, k ≤ Cell.N - pre.sum → prunedR ts vals (pre ++ [k]) = true ∨ nodeR cov ts vals (pre ++ [k]) = true) :
    nodeR cov ts vals pre = true := by
  have hd : vals.drop pre.length = vals[pre.length] :: vals.drop (pre.length + 1) := List.drop_eq_getElem_cons hlen
  have hacc : ∀ k, r3Step ts vals[pre.length] k (r3Acc ts vals pre) = r3Acc ts vals (pre ++ [k]) := by
    intro k
    simp only [r3Acc, r3Step_map, dotL_snoc _ vals pre k hlen]
  unfold nodeR
  rw [hd]
  simp only [covR, List.all_eq_true, List.mem_range, forceInt_eq, forceNat_eq, forceZs_eq, Bool.or_eq_true,
    decide_eq_true_eq]
  intro k hk
  have e1 : ((pre ++ [k]).length) = pre.length + 1 := by simp
  have e2 : (pre ++ [k]).sum = pre.sum + k := by simp
  have e3 : (pre ++ [k]).reverse = k :: pre.reverse := by simp
  have e4 : Cell.N - pre.sum - k = Cell.N - (pre.sum + k) := by omega
  rw [hacc k, e4]
  rcases h k (by omega) with hp | hn
  · simp only [prunedR, Bool.or_eq_true, decide_eq_true_eq, e1, e2, dotL_snoc fN vals pre k hlen] at hp
    rcases hp with hp | hp
    · left; exact hp
    · right; left; exact hp
  · right; right
    simp only [nodeR, e1, e2, e3, dotL_snoc fN vals pre k hlen, dotL_snoc pN vals pre k hlen,
      dotL_snoc iN vals pre k hlen] at hn
    exact hn

/-- The unpruned prefixes of length `pre.length + P` below `pre`. -/
def frontierR (ts : List ℤ) (vals : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, pre => [pre]
  | P + 1, pre => (List.range (Cell.N - pre.sum + 1)).flatMap (fun k =>
      if prunedR ts vals (pre ++ [k]) then [] else frontierR ts vals P (pre ++ [k]))

/-- A node is checked if every unpruned prefix `P` levels below it is checked. -/
theorem nodeR_of_frontier (cov : List ℕ → Bool) (ts : List ℤ) (vals : List ℕ) : ∀ (P : ℕ) (pre : List ℕ),
    pre.length + P ≤ vals.length → (∀ q ∈ frontierR ts vals P pre, nodeR cov ts vals q = true) →
    nodeR cov ts vals pre = true
  | 0, pre, _, h => h pre (by simp [frontierR])
  | P + 1, pre, hl, h => by
    apply nodeR_of_children cov ts vals pre (by omega)
    intro k hk
    by_cases hp : prunedR ts vals (pre ++ [k]) = true
    · left; exact hp
    · right
      refine nodeR_of_frontier cov ts vals P (pre ++ [k]) (by simp; omega) (fun q hq => h q ?_)
      simp only [frontierR, List.mem_flatMap, List.mem_range]
      exact ⟨k, by omega, by simp [hp, hq]⟩

/-- `upper_of_covR` with the enumeration cut at the prefixes `L ⊇ frontierR ts vals P []`. -/
theorem upper_of_frontier (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (ts : List ℤ) (cov : List ℕ → Bool) (P : ℕ)
    (L : List (List ℕ)) (hw : histWin vals fs ps M = true) (hP : P ≤ vals.length)
    (hL : frontierR ts vals P [] = L) (hn : ∀ q ∈ L, nodeR cov ts vals q = true)
    (hno : ∀ hv, cov hv = true → NoHist vals hv) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  refine upper_of_covR vals fs ps M ts cov hw ?_ hno
  rw [← nodeR_root]
  exact nodeR_of_frontier cov ts vals P [] (by simpa using hP) (fun q hq => hn q (hL ▸ hq))

end LeapsInBounds.Proofs.BookRamseyGen
