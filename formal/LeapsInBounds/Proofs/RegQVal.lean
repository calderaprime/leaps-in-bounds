module

public import LeapsInBounds.Proofs.RegQMap
import Mathlib.Order.PiLex
import Mathlib.Tactic

/-!
# The region of a short cycle in a regular graph, 3: every graph satisfies the clause families

`val T ks G Φ`: the meaning of the variables. `Setup.inputs`: for the map `Φ` of the region of a cycle of
length `g` in a graph with `Geo G n g r d`, the valuation `val` satisfies all families of `Inputs`.
`exists_setup`: every cycle of length `g` has such a map, with the children in the order of the keys.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.RegQ

open SimpleGraph Finset SatKernel LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles
open LeapsInBounds.Proofs.CubicRegD (allB lo0 cntB fld8)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Counting -/

lemma cntB_eq (f : ℕ → Bool) : ∀ n, cntB n f = #((range n).filter fun i => f i = true)
  | 0 => rfl
  | n + 1 => by
    have : cntB (n + 1) f = cond (f n) (cntB n f + 1) (cntB n f) := rfl
    have ih := cntB_eq f n
    rw [this, ih, range_add_one, filter_insert]
    cases h : f n with
    | true => rw [cond_true, if_pos rfl, card_insert_of_notMem (by simp)]
    | false => rw [cond_false, if_neg (by simp)]

lemma geo_eq (q : ℕ) : ∀ t, geo q t = ∑ j ∈ range t, q ^ j
  | 0 => rfl
  | t + 1 => by
    have : geo q (t + 1) = geo q t + q ^ t := rfl
    rw [this, geo_eq q t, sum_range_succ]

lemma moore_eq (r t : ℕ) : moore r t = 1 + r * ∑ j ∈ range t, (r - 1) ^ j := by
  have : moore r t = r * geo (r - 1) t + 1 := rfl
  rw [this, geo_eq, add_comm]

lemma wsum_eq (q d P : ℕ) : ∀ k, wsum q d P (k + 1) = ∑ f ∈ Ico 1 (k + 1), geo q (d - f) * fld8 P f
  | 0 => rfl
  | k + 1 => by
    have : wsum q d P (k + 1 + 1) = wsum q d P (k + 1) + geo q (d - (k + 1)) * fld8 P (k + 1) := rfl
    rw [this, wsum_eq q d P k]; exact (sum_Ico_succ_top (by omega) _).symm

/-! ### The valuation -/

/-- What `cnt s t` counts. -/
def ctP (T : RegT) (G : SimpleGraph V) (Φ : ℕ → V) (s t x : ℕ) : Prop :=
  (t = 0 ∧ rep T.K Φ (Φ x) ≠ x) ∨
    (t ≠ 0 ∧ fixB T s t x = false ∧ rep T.K Φ (Φ x) = x ∧ G.dist (Φ x) (Φ s) ≤ t)

/-- What `xc s f` counts. -/
def xcP (T : RegT) (G : SimpleGraph V) [DecidableRel G.Adj] (Φ : ℕ → V) (s f i : ℕ) : Prop :=
  rep T.K Φ (Φ (i / (T.r - 1))) = i / (T.r - 1) ∧ f ≤ G.dist (Φ s) (Φ (i / (T.r - 1))) ∧
    i % (T.r - 1) + 2 ≤ nIn G (Φ s) f (Φ (i / (T.r - 1)))

open Classical in
/-- The meaning of the variables. -/
def val (T : RegT) (ks : List ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (Φ : ℕ → V) : Var → Prop
  | .le a b f => G.dist (Φ a) (Φ b) ≤ f
  | .red x => rep T.K Φ (Φ x) ≠ x
  | .pt w z => rep T.K Φ (Φ w) = z ∧ z ≠ w ∧ (T.K ≤ w → rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0)
  | .cnt s t lo hi j => j ≤ #((Ico lo hi).filter (ctP T G Φ s t))
  | .eq x a i => ∀ j < i, ∀ c : ℕ, ks[j]? = some c → G.dist (Φ c) (Φ (T.nb x a)) = G.dist (Φ c) (Φ (T.nb x (a + 1)))
  | .xc s f lo hi j => j ≤ #((Ico lo hi).filter (xcP T G Φ s f))

/-- Truth of a literal. -/
def lit (W : Var → Prop) (q : Bool × Var) : Prop := if q.1 then W q.2 else ¬ W q.2

@[simp] lemma lit_true {W : Var → Prop} {v : Var} : lit W (true, v) ↔ W v := by simp [lit]
@[simp] lemma lit_false {W : Var → Prop} {v : Var} : lit W (false, v) ↔ ¬ W v := by simp [lit]

theorem refutes_of {W : Var → Prop} {l : List (Bool × Var)} (h : ∃ q ∈ l, lit W q) : Refutes W l := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    obtain ⟨b, v⟩ := q
    have hr : Refutes W ((b, v) :: l) = (Bool.rec (W v → Refutes W l) (¬ W v → Refutes W l) b : Prop) := rfl
    rw [hr]
    simp only [List.mem_cons, exists_eq_or_imp] at h
    cases b with
    | true =>
      intro hv
      rcases h with h | h
      · exact absurd (lit_true.mp h) hv
      · exact ih h
    | false =>
      intro hv
      rcases h with h | h
      · exact absurd hv (lit_false.mp h)
      · exact ih h

/-- To prove a clause, suppose that all its literals are false. -/
theorem refutes_of_not {W : Var → Prop} {l : List (Bool × Var)} (h : (∀ q ∈ l, ¬ lit W q) → False) : Refutes W l :=
  refutes_of (by by_contra hno; push Not at hno; exact h hno)

lemma lits_mem' {p : ℕ → Bool} {f : ℕ → Bool × Var} {q : Bool × Var} : ∀ (n : ℕ) (a : List (Bool × Var)),
    ((∃ i < n, p i = true ∧ f i = q) ∨ q ∈ a) → q ∈ lits p f n a := by
  intro n
  induction n with
  | zero =>
    intro a h
    rcases h with ⟨i, hi, -⟩ | h
    · omega
    · exact h
  | succ n ih =>
    intro a h
    have : lits p f (n + 1) a = lits p f n (cond (p n) (f n :: a) a) := rfl
    rw [this]
    apply ih
    rcases h with ⟨i, hi, h1, h2⟩ | h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h3 | rfl
      · exact Or.inl ⟨i, h3, h1, h2⟩
      · rw [h1, ← h2]; exact Or.inr List.mem_cons_self
    · right
      cases p n with
      | true => exact List.mem_cons_of_mem _ h
      | false => exact h

lemma lits_mem {p : ℕ → Bool} {f : ℕ → Bool × Var} {n i : ℕ} {a : List (Bool × Var)} (hi : i < n) (h : p i = true) :
    f i ∈ lits p f n a := lits_mem' n a (Or.inl ⟨i, hi, h, rfl⟩)

lemma lits_mem_tail {p : ℕ → Bool} {f : ℕ → Bool × Var} {n : ℕ} {q : Bool × Var} {a : List (Bool × Var)} (h : q ∈ a) :
    q ∈ lits p f n a := lits_mem' n a (Or.inr h)

lemma keyB_iff : ∀ {l : List ℕ} {i c : ℕ}, keyB l i c = true ↔ l[i]? = some c
  | [], i, c => ⟨fun h => absurd (show false = true from h) (by decide), fun h => absurd h (by simp)⟩
  | k :: l, 0, c => by
    have : keyB (k :: l) 0 c = Nat.beq k c := rfl
    rw [this, beq_iff]; simp
  | k :: l, i + 1, c => by
    have : keyB (k :: l) (i + 1) c = keyB l i c := rfl
    rw [this, keyB_iff]; simp

/-- Everything known about the map of the region. -/
structure Setup (T : RegT) (n : ℕ) (ks : List ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (Φ : ℕ → V) : Prop where
  map : RMap T G (fun _ : V => (0 : ℕ)) Φ
  ok : RegT.Ok T
  geo : Geo G n T.g T.r T.d
  lex : ∀ x < T.K, bitB T.W x = true → ∀ a, (if T.cy x = 0 then 1 else 2) ≤ a → a + 1 < T.r → ∀ (i c : ℕ), ks[i]? = some c →
    (∀ j < i, ∀ c' : ℕ, ks[j]? = some c' → G.dist (Φ c') (Φ (T.nb x a)) = G.dist (Φ c') (Φ (T.nb x (a + 1)))) →
    G.dist (Φ c) (Φ (T.nb x a)) ≤ G.dist (Φ c) (Φ (T.nb x (a + 1)))

namespace Setup

variable {T : RegT} {n : ℕ} {ks : List ℕ} {Φ : ℕ → V} (S : Setup T n ks G Φ)
include S

lemma repK (v : V) : rep T.K Φ v < T.K ∧ Φ (rep T.K Φ v) = v := S.map.rep_spec S.ok S.geo v

/-- A node that is not its representative has a possible target. -/
lemma tg {w : ℕ} (hw : w < T.N) (h : rep T.K Φ (Φ w) ≠ w) : tgB T w (rep T.K Φ (Φ w)) = true := by
  obtain ⟨h1, h2⟩ := S.repK (Φ w)
  have h3 : rep T.K Φ (Φ w) < w := by
    rcases Nat.lt_or_ge w T.K with hK | hK
    · exact lt_of_le_of_ne (RMap.rep_le hK) h
    · omega
  simp only [tgB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  refine ⟨h3, h1, ?_⟩
  by_contra hlt
  exact S.map.sep S.ok S.geo h1 hw h3.ne' (by omega) h2.symm

/-- An inner node outside the mask is not redundant. -/
lemma nored {x : ℕ} (hx : x < T.K) (h : cdB T x = false) : rep T.K Φ (Φ x) = x := by
  by_contra hne
  have h3 := S.tg (hx.trans_le S.ok.KN) hne
  simp only [tgB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h3
  have := S.ok.cand x hx h _ h3.1
  omega

/-- Different nodes that are their own representatives have different images. -/
lemma injOn : Set.InjOn Φ {x | rep T.K Φ (Φ x) = x} := fun x hx x' hx' e => by
  rw [← show rep T.K Φ (Φ x) = x from hx, ← show rep T.K Φ (Φ x') = x' from hx', e]

/-- Neighbours within `f` of `s`, counted in the region. -/
lemma nIn_eq (s : V) (f : ℕ) {x : ℕ} (hx : x < T.K) :
    nIn G s f (Φ x) = #((range T.r).filter fun i => G.dist s (Φ (T.nb x i)) ≤ f) :=
  S.map.card_nb S.geo.reg hx fun w => G.dist s w ≤ f

/-- Shorthand for the valuation. -/
local notation "W" => val T ks G Φ

omit S in
@[simp] lemma leV_iff {a b f : ℕ} : W (leV a b f) ↔ G.dist (Φ a) (Φ b) ≤ f := by
  unfold leV
  cases Nat.ble a b with
  | true => exact Iff.rfl
  | false => show G.dist (Φ b) (Φ a) ≤ f ↔ _; rw [SimpleGraph.dist_comm]

omit S in
lemma cnt_iff {s t lo hi j : ℕ} [DecidablePred (ctP T G Φ s t)] :
    W (.cnt s t lo hi j) ↔ j ≤ #((Ico lo hi).filter (ctP T G Φ s t)) := by
  simp only [val]
  congr!

omit S in
lemma xc_iff {s f lo hi j : ℕ} [DecidablePred (xcP T G Φ s f)] :
    W (.xc s f lo hi j) ↔ j ≤ #((Ico lo hi).filter (xcP T G Φ s f)) := by
  simp only [val]
  congr!

/-! ### Distances -/

lemma f_doml (a b f : ℕ) (h : and (Nat.blt a T.K) (and (Nat.blt b T.N) (Nat.blt f (lo0 T.g (T.rd b a)))) = true)
    (h1 : W (leV a b f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  have := S.map.dist_ge S.ok S.geo h.1 h.2.1
  rw [leV_iff, SimpleGraph.dist_comm] at h1
  omega

lemma f_domh (a b f : ℕ) (h : and (Nat.blt a T.K) (and (Nat.blt b T.N)
    (or (Nat.ble T.d f) (Nat.ble (T.rd b a) f))) = true) (h1 : ¬ W (leV a b f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, Nat.ble_eq] at h
  have h2 := S.map.dist_le S.ok S.geo h.1 h.2.1
  have h3 := S.geo.diam (Φ b) (Φ a)
  rw [leV_iff, SimpleGraph.dist_comm] at h1
  omega

omit S in
lemma f_mon (a b f : ℕ) (h1 : W (leV a b f)) (h2 : ¬ W (leV a b (Nat.succ f))) : False := by
  rw [leV_iff] at h1 h2; omega

lemma f_adj (a b e f : ℕ) (h : T.adB a b = true) (h1 : W (leV a e f)) (h2 : ¬ W (leV b e (Nat.succ f))) :
    False := by
  rw [leV_iff, SimpleGraph.dist_comm] at h1 h2
  have := S.geo.tri (Φ e) (S.map.adj_of h)
  omega

lemma f_nbr (a e f : ℕ) (h : Nat.blt a T.K = true) : Refutes W ((false, leV a e (Nat.succ f)) :: (true, leV a e 0) ::
    lits (fun _ => true) (fun i => (true, leV (T.nb a i) e f)) T.r []) := by
  have ha := Nat.blt_eq.mp h
  refine refutes_of_not fun hno => ?_
  have h1 := hno _ List.mem_cons_self
  have h2 := hno _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [lit_false, not_not, leV_iff, SimpleGraph.dist_comm] at h1
  rw [lit_true, leV_iff, SimpleGraph.dist_comm] at h2
  obtain ⟨b, hb, hd⟩ := S.geo.pred (s := Φ e) (a := Φ a) (by omega)
  obtain ⟨i, hi, rfl⟩ := S.map.exists_nb S.geo.reg ha hb
  refine hno _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lits_mem hi rfl))) ?_
  rw [lit_true, leV_iff, SimpleGraph.dist_comm]; omega

omit S in
lemma adB_of {a b : ℕ} (h : T.nbB a b = true) : T.adB a b = true := by
  unfold RegT.adB; rw [h]; rfl

lemma f_uniq (a b₁ b₂ e f : ℕ) (h : and (T.nbB a b₁) (and (T.nbB a b₂) (and (not (Nat.beq b₁ b₂))
    (Nat.blt (Nat.mul 2 (Nat.succ f)) T.g))) = true) (c1 : W (leV b₁ e f)) (c2 : W (leV b₂ e f))
    (c3 : ¬ W (leV a e f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, nbeq_iff, Nat.mul_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [leV_iff, SimpleGraph.dist_comm] at c1 c2 c3
  have a1 := S.map.adj_of (adB_of h1)
  have a2 := S.map.adj_of (adB_of h2)
  have t1 := S.geo.tri (Φ e) a1
  have t2 := S.geo.tri (Φ e) a2
  have := S.geo.n3 (Φ e) _ _ _ a1 a2 (S.map.ne_of h1 h2 h3) (by omega) (by omega)
  omega

lemma f_flat (a b e f : ℕ) (h : and (T.adB a b) (Nat.blt (Nat.succ (Nat.mul 2 (Nat.succ f))) T.g) = true)
    (c1 : W (leV a e (Nat.succ f))) (c2 : W (leV b e (Nat.succ f))) (c3 : ¬ W (leV a e f))
    (c4 : ¬ W (leV b e f)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq] at h
  rw [leV_iff, SimpleGraph.dist_comm] at c1 c2 c3 c4
  have := S.geo.nf (Φ e) _ _ (S.map.adj_of h.1) (by omega)
  omega

lemma f_comm (a b f m₁ m₂ : ℕ) (h : and (Nat.blt a T.K) (and (Nat.blt b T.K) (and (Nat.blt (Nat.mul 2 f) T.g)
      (Nat.blt T.r (Nat.add (cntB T.r (bitB m₁)) (cntB T.r (bitB m₂)))))) = true) :
    Refutes W (lits (bitB m₁) (fun i => (false, leV (T.nb a i) b f)) T.r
      (lits (bitB m₂) (fun i => (true, leV a (T.nb b i) f)) T.r [])) := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq, Nat.add_eq, cntB_eq] at h
  obtain ⟨ha, hb, hf, hm⟩ := h
  refine refutes_of_not fun hno => ?_
  have h1 : #((range T.r).filter fun i => bitB m₁ i = true) ≤
      #((G.neighborFinset (Φ a)).filter fun w => G.dist w (Φ b) ≤ f) := by
    rw [S.map.card_nb S.geo.reg ha fun w => G.dist w (Φ b) ≤ f]
    refine card_le_card fun i hi => ?_
    rw [mem_filter] at hi ⊢
    have := hno _ (lits_mem (mem_range.mp hi.1) hi.2)
    rw [lit_false, not_not, leV_iff] at this
    exact ⟨hi.1, this⟩
  have h2 : #((range T.r).filter fun i => bitB m₂ i = true) +
      #((G.neighborFinset (Φ b)).filter fun w => G.dist (Φ a) w ≤ f) ≤ T.r := by
    rw [S.map.card_nb S.geo.reg hb fun w => G.dist (Φ a) w ≤ f, ← card_union_of_disjoint]
    · refine (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (card_range _).le
    · refine disjoint_left.mpr fun i hi hi' => ?_
      rw [mem_filter] at hi hi'
      have := hno _ (lits_mem_tail (lits_mem (mem_range.mp hi.1) hi.2))
      rw [lit_true, leV_iff] at this
      exact this hi'.2
  have := S.geo.comm (Φ a) (Φ b) f hf
  omega

/-! ### Counters -/

lemma f_nored (x : ℕ) (h : and (Nat.blt x T.K) (not (cdB T x)) = true) (h1 : W (.red x)) : False := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  exact h1 (S.nored h.1 h.2)

omit S in
lemma f_lfb (x s t lo hi : ℕ) (h : and (Nat.blt 0 t) (and (not (fixB T s t x))
    (and (Nat.ble lo x) (Nat.blt x hi))) = true) (h1 : ¬ W (.red x)) (h2 : W (leV x s t))
    (h3 : ¬ W (.cnt s t lo hi 1)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Nat.ble_eq] at h
  obtain ⟨ht, hf, hl, hh⟩ := h
  rw [leV_iff] at h2
  apply h3
  rw [cnt_iff]
  refine card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hh⟩, Or.inr ⟨by omega, hf, not_not.mp h1, h2⟩⟩⟩

omit S in
lemma f_lfr (x lo hi : ℕ) (h : and (Nat.ble lo x) (Nat.blt x hi) = true) (h1 : W (.red x))
    (h3 : ¬ W (.cnt 0 0 lo hi 1)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  apply h3
  rw [cnt_iff]
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_Ico.mpr h, Or.inl ⟨rfl, h1⟩⟩⟩

omit S in
lemma card_split (p : ℕ → Prop) [DecidablePred p] {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    #((Ico lo hi).filter p) = #((Ico lo mid).filter p) + #((Ico mid hi).filter p) := by
  rw [← Ico_union_Ico_eq_Ico h1 h2, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive lo mid hi))

omit S in
lemma f_wid (s t lo hi lo' hi' j : ℕ) (h : and (Nat.ble lo' lo) (Nat.ble hi hi') = true)
    (h1 : W (.cnt s t lo hi j)) (h2 : ¬ W (.cnt s t lo' hi' j)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rw [cnt_iff] at h1 h2
  exact h2 (h1.trans (card_le_card (filter_subset_filter _ (Ico_subset_Ico h.1 h.2))))

omit S in
lemma f_sum (s t lo mid hi i j k : ℕ) (h : and (Nat.ble lo mid) (and (Nat.ble mid hi)
    (Nat.ble k (Nat.add i j))) = true) (h1 : W (.cnt s t lo mid i)) (h2 : W (.cnt s t mid hi j))
    (h3 : ¬ W (.cnt s t lo hi k)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [cnt_iff] at h1 h2 h3
  rw [card_split _ h.1 h.2.1] at h3
  omega

omit S in
lemma f_xwid (s f lo hi lo' hi' j : ℕ) (h : and (Nat.ble lo' lo) (Nat.ble hi hi') = true)
    (h1 : W (.xc s f lo hi j)) (h2 : ¬ W (.xc s f lo' hi' j)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rw [xc_iff] at h1 h2
  exact h2 (h1.trans (card_le_card (filter_subset_filter _ (Ico_subset_Ico h.1 h.2))))

omit S in
lemma f_xsum (s f lo mid hi i j k : ℕ) (h : and (Nat.ble lo mid) (and (Nat.ble mid hi)
    (Nat.ble k (Nat.add i j))) = true) (h1 : W (.xc s f lo mid i)) (h2 : W (.xc s f mid hi j))
    (h3 : ¬ W (.xc s f lo hi k)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [xc_iff] at h1 h2 h3
  rw [card_split _ h.1 h.2.1] at h3
  omega

lemma f_totb (s t m : ℕ) (h : and (Nat.blt 0 t) (and (Nat.blt s T.K) (Nat.blt (moore T.r t)
    (Nat.add m (cntB T.K (fixB T s t))))) = true) (h1 : W (.cnt s t 0 T.K m)) : False := by
  classical
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
  obtain ⟨ht, hs, h⟩ := h
  have h1' : m ≤ #((Ico 0 T.K).filter (ctP T G Φ s t)) := cnt_iff.mp h1
  rw [cntB_eq, moore_eq] at h
  set A := (Ico 0 T.K).filter (ctP T G Φ s t)
  set B := (range T.K).filter fun x => fixB T s t x = true
  have hA : ∀ x ∈ A, fixB T s t x = false ∧ rep T.K Φ (Φ x) = x ∧ G.dist (Φ x) (Φ s) ≤ t := by
    intro x hx
    rcases (mem_filter.mp hx).2 with h2 | h2
    · omega
    · exact h2.2
  have hB : ∀ x ∈ B, fixB T s t x = true ∧ rep T.K Φ (Φ x) = x ∧ G.dist (Φ x) (Φ s) ≤ t := by
    intro x hx
    obtain ⟨h2, h3⟩ := mem_filter.mp hx
    have h4 := h3
    simp only [fixB, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h4
    exact ⟨h3, S.nored (mem_range.mp h2) h4.1, (S.map.dist_le S.ok S.geo hs
      ((mem_range.mp h2).trans_le S.ok.KN)).trans h4.2⟩
  have hd : Disjoint A B := disjoint_left.mpr fun x hx hx' => by
    have h2 := (hB x hx').1
    rw [(hA x hx).1] at h2; exact absurd h2 (by decide)
  have hc := card_union_of_disjoint hd
  have hi : #((A ∪ B).image Φ) = #(A ∪ B) := card_image_of_injOn (S.injOn.mono fun x hx => by
    rcases mem_union.mp hx with h2 | h2
    · exact (hA x h2).2.1
    · exact (hB x h2).2.1)
  have hsub : (A ∪ B).image Φ ⊆ univ.filter fun v => G.dist (Φ s) v ≤ t := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    rw [mem_filter, SimpleGraph.dist_comm]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with h2 | h2
    · exact (hA x h2).2.2
    · exact (hB x h2).2.2
  have := card_le_card hsub
  have := S.geo.ball_le (Φ s) t
  omega

lemma f_totr (m : ℕ) (h : Nat.blt T.K (Nat.add m n) = true) (h1 : W (.cnt 0 0 0 T.K m)) : False := by
  classical
  simp only [Nat.blt_eq, Nat.add_eq] at h
  have h1' : m ≤ #((Ico 0 T.K).filter (ctP T G Φ 0 0)) := cnt_iff.mp h1
  have h2 : (Ico 0 T.K).filter (ctP T G Φ 0 0) = (range T.K).filter fun x => ¬ rep T.K Φ (Φ x) = x := by
    rw [range_eq_Ico]
    refine filter_congr fun x _ => ⟨fun h => ?_, fun h => Or.inl ⟨rfl, h⟩⟩
    rcases h with h | h
    · exact h.2
    · exact absurd rfl h.1
  rw [h2] at h1'
  have h3 := card_filter_add_card_filter_not (s := range T.K) (fun x => rep T.K Φ (Φ x) = x)
  rw [card_range] at h3
  have h4 : Fintype.card V ≤ #((range T.K).filter fun x => rep T.K Φ (Φ x) = x) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun v => rep T.K Φ v) (fun v _ => ?_) (fun v _ v' _ e => ?_)
    · obtain ⟨h5, h6⟩ := S.repK v
      simp only [coe_filter, Set.mem_setOf_eq, mem_range]
      exact ⟨h5, by rw [h6]⟩
    · rw [← (S.repK v).2, ← (S.repK v').2]; exact congrArg Φ e
  rw [S.geo.card] at h4
  omega

/-! ### The excess -/

omit S in
lemma mask_le {p : ℕ → Prop} [DecidablePred p] {r m : ℕ} (h : ∀ i < r, bitB m i = true → p i) :
    cntB r (bitB m) ≤ #((range r).filter p) := by
  rw [cntB_eq]
  refine card_le_card fun i hi => ?_
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, h i (mem_range.mp hi.1) hi.2⟩

lemma f_xlf (x s f m b lo hi : ℕ) (h : and (Nat.blt x T.K) (and (Nat.blt (Nat.succ b) (cntB T.r (bitB m)))
      (and (Nat.blt (Nat.succ b) T.r) (and (Nat.ble lo (Nat.add (Nat.mul (Nat.pred T.r) x) b))
        (Nat.blt (Nat.add (Nat.mul (Nat.pred T.r) x) b) hi)))) = true) :
    Refutes W ((true, .red x) :: (true, leV x s f) :: (true, .xc s (Nat.succ f) lo hi 1) ::
      lits (bitB m) (fun i => (false, leV (T.nb x i) s (Nat.succ f))) T.r []) := by
  classical
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.pred_eq_sub_one, Nat.succ_eq_add_one] at h
  obtain ⟨hx, hm, hb, hl, hh⟩ := h
  refine refutes_of_not fun hno => ?_
  have h1 := hno _ List.mem_cons_self
  have h2 := hno _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 := hno _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [lit_true] at h1 h2 h3
  rw [leV_iff, SimpleGraph.dist_comm] at h2
  apply h3
  rw [xc_iff]
  refine card_pos.mpr ⟨(T.r - 1) * x + b, mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hh⟩, ?_⟩⟩
  have hd : ((T.r - 1) * x + b) / (T.r - 1) = x := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hr : ((T.r - 1) * x + b) % (T.r - 1) = b := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold xcP
  rw [hd, hr]
  refine ⟨not_not.mp h1, by omega, ?_⟩
  rw [S.nIn_eq _ _ hx]
  refine le_trans (by omega) (mask_le (m := m) fun i hi hb => ?_)
  have := hno _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lits_mem hi hb))))
  rwa [lit_false, not_not, leV_iff, SimpleGraph.dist_comm] at this

/-- All items of `(s, f)` together are at most the excess. -/
lemma items_le (s f : ℕ) [DecidablePred (xcP T G Φ s f)] :
    #((Ico 0 ((T.r - 1) * T.K)).filter (xcP T G Φ s f)) ≤ exc G (Φ s) f := by
  classical
  have hr2 := S.ok.r2
  set R := (range T.K).filter fun x => rep T.K Φ (Φ x) = x ∧ f ≤ G.dist (Φ s) (Φ x)
  have hmem : ∀ i ∈ (Ico 0 ((T.r - 1) * T.K)).filter (xcP T G Φ s f), i / (T.r - 1) ∈ R := by
    intro i hi
    obtain ⟨h1, h2, h3, -⟩ := mem_filter.mp hi
    rw [mem_Ico] at h1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul h1.2), h2, h3⟩
  rw [card_eq_sum_card_fiberwise (f := fun i => i / (T.r - 1)) (t := R) hmem]
  have h1 : ∀ x ∈ R, #(((Ico 0 ((T.r - 1) * T.K)).filter (xcP T G Φ s f)).filter fun i => i / (T.r - 1) = x) ≤
      nIn G (Φ s) f (Φ x) - 1 := by
    intro x _
    rw [← card_range (nIn G (Φ s) f (Φ x) - 1)]
    refine card_le_card_of_injOn (fun i => i % (T.r - 1)) (fun i hi => ?_) (fun i hi j hj e => ?_)
    · obtain ⟨h2, h3⟩ := mem_filter.mp hi
      obtain ⟨-, -, -, h4⟩ := mem_filter.mp h2
      rw [h3] at h4
      exact mem_coe.mpr (mem_range.mpr (show i % (T.r - 1) < nIn G (Φ s) f (Φ x) - 1 by omega))
    · have h2 := (mem_filter.mp hi).2
      have h3 := (mem_filter.mp hj).2
      rw [← Nat.div_add_mod i (T.r - 1), ← Nat.div_add_mod j (T.r - 1), h2, h3]
      exact congrArg _ e
  refine (sum_le_sum h1).trans ?_
  rw [← sum_image (s := R) (g := Φ) (f := fun v => nIn G (Φ s) f v - 1)
    (S.injOn.mono fun x hx => (mem_filter.mp hx).2.1)]
  refine sum_le_sum_of_subset fun v hv => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩

lemma f_totx (s P : ℕ) (h : Nat.blt (moore T.r T.d) (Nat.add n (wsum (Nat.pred T.r) T.d P T.d)) = true) :
    Refutes W (lits (fun f => and (Nat.blt 0 f) (Nat.blt 0 (fld8 P f)))
      (fun f => (false, .xc s f 0 (Nat.mul (Nat.pred T.r) T.K) (fld8 P f))) T.d []) := by
  classical
  simp only [Nat.blt_eq, Nat.add_eq, Nat.pred_eq_sub_one] at h
  refine refutes_of_not fun hno => ?_
  have hr2 := S.ok.r2
  have h1 : ∀ f, 1 ≤ f → f < T.d → fld8 P f ≤ exc G (Φ s) f := by
    intro f hf hd
    rcases Nat.eq_zero_or_pos (fld8 P f) with h0 | h0
    · omega
    · have := hno _ (lits_mem hd (by
        rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hf, h0⟩))
      rw [lit_false, not_not, xc_iff] at this
      exact this.trans (S.items_le s f)
  obtain ⟨k, hk⟩ | h0 : (∃ k, T.d = k + 1) ∨ T.d = 0 := by
    rcases Nat.eq_zero_or_pos T.d with h | h
    · exact Or.inr h
    · exact Or.inl ⟨T.d - 1, by omega⟩
  · have h2 := S.geo.excess (Φ s) k
    have h3 := card_eq_sum_layers (G := G) (Φ s) T.d (S.geo.diam (Φ s))
    rw [S.geo.card, hk] at h3
    rw [← h3] at h2
    rw [hk, wsum_eq, moore_eq] at h
    have h4 : ∑ f ∈ Ico 1 (k + 1), RegQ.geo (T.r - 1) (k + 1 - f) * fld8 P f ≤
        ∑ f ∈ Ico 1 (k + 1), (∑ j ∈ range (k + 1 - f), (T.r - 1) ^ j) * exc G (Φ s) f := by
      refine sum_le_sum fun f hf => ?_
      rw [mem_Ico] at hf
      rw [geo_eq]
      exact Nat.mul_le_mul_left _ (h1 f hf.1 (by omega))
    have h5 : ((T.r - 1 : ℕ) : ℤ) = (T.r : ℤ) - 1 := by push_cast [Nat.cast_sub (show 1 ≤ T.r by omega)]; ring
    have h6 : (n : ℤ) + ((∑ f ∈ Ico 1 (k + 1), (∑ j ∈ range (k + 1 - f), (T.r - 1) ^ j) * exc G (Φ s) f : ℕ) : ℤ) =
        ((1 + T.r * ∑ j ∈ range (k + 1), (T.r - 1) ^ j : ℕ) : ℤ) := by
      push_cast [h5]; exact h2
    have h7 : n + ∑ f ∈ Ico 1 (k + 1), (∑ j ∈ range (k + 1 - f), (T.r - 1) ^ j) * exc G (Φ s) f =
        1 + T.r * ∑ j ∈ range (k + 1), (T.r - 1) ^ j := by exact_mod_cast h6
    omega
  · rw [h0] at h
    have : wsum (T.r - 1) 0 P 0 = 0 := rfl
    rw [this, moore_eq, range_zero, sum_empty] at h
    have h2 := S.geo.ball_le (Φ s) 0
    rw [filter_true_of_mem (fun v _ => by have := S.geo.diam (Φ s) v; omega), card_univ, S.geo.card, range_zero, sum_empty] at h2
    omega

/-! ### Repeated nodes -/

/-- The pointer of a node that is not its representative. -/
lemma pt_mem {w : ℕ} (hw : w < T.N) (h : rep T.K Φ (Φ w) ≠ w)
    (h2 : T.K ≤ w → rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0) :
    ∃ q ∈ lits (tgB T w) (fun z => (true, Var.pt w z)) T.K [], lit W q :=
  ⟨_, lits_mem (S.repK _).1 (S.tg hw h), lit_true.mpr ⟨rfl, h, h2⟩⟩

lemma f_ptc (w : ℕ) (h : Nat.blt w T.K = true) :
    Refutes W ((false, .red w) :: lits (tgB T w) (fun z => (true, .pt w z)) T.K []) := by
  have hw := Nat.blt_eq.mp h
  apply refutes_of
  by_cases h1 : rep T.K Φ (Φ w) = w
  · exact ⟨_, List.mem_cons_self, lit_false.mpr (not_not.mpr h1)⟩
  · obtain ⟨q, hq, h2⟩ := S.pt_mem (hw.trans_le S.ok.KN) h1 (fun h => by omega)
    exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩

lemma f_ptlf (w : ℕ) (h : and (Nat.ble T.K w) (Nat.blt w T.N) = true) :
    Refutes W ((true, .red (T.nb w 0)) :: lits (tgB T w) (fun z => (true, .pt w z)) T.K []) := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  apply refutes_of
  by_cases h1 : rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0
  · obtain ⟨q, hq, h2⟩ := S.pt_mem h.2 (by have := (S.repK (Φ w)).1; omega) (fun _ => h1)
    exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩
  · exact ⟨_, List.mem_cons_self, lit_true.mpr h1⟩

omit S in
lemma f_rdc (w z : ℕ) (h1 : W (.pt w z)) (h2 : ¬ W (.red w)) : False :=
  h1.2.1 (h1.1.symm.trans (not_not.mp h2))

omit S in
lemma f_rdl (w z p : ℕ) (h : and (Nat.ble T.K w) (Nat.beq (T.nb w 0) p) = true) (h1 : W (.pt w z))
    (h2 : W (.red p)) : False := by
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff] at h
  obtain ⟨h3, rfl⟩ := h
  exact h2 (h1.2.2 h3)

/-- The target of a pointer has the same image and is its own representative. -/
lemma pt_spec {w z : ℕ} (h : W (.pt w z)) : z < T.K ∧ Φ z = Φ w ∧ rep T.K Φ (Φ z) = z ∧ z ≠ w := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨h3, h4⟩ := S.repK (Φ w)
  rw [h1] at h3 h4
  exact ⟨h3, h4, by rw [h4, h1], h2⟩

lemma f_rep (w z : ℕ) (h1 : W (.pt w z)) (h2 : W (.red z)) : False := h2 (S.pt_spec h1).2.2.1

lemma f_cpu (w z s f : ℕ) (h1 : W (.pt w z)) (h2 : W (leV w s f)) (h3 : ¬ W (leV z s f)) : False := by
  rw [leV_iff] at h2 h3
  rw [(S.pt_spec h1).2.1] at h3
  exact h3 h2

lemma f_cpd (w z s f : ℕ) (h1 : W (.pt w z)) (h2 : W (leV z s f)) (h3 : ¬ W (leV w s f)) : False := by
  rw [leV_iff] at h2 h3
  rw [(S.pt_spec h1).2.1] at h2
  exact h3 h2

omit S in
lemma f_one (w z₁ z₂ : ℕ) (h : not (Nat.beq z₁ z₂) = true) (h1 : W (.pt w z₁)) (h2 : W (.pt w z₂)) :
    False := nbeq_iff.mp h (h1.1.symm.trans h2.1)

lemma f_sib (x w₁ w₂ z : ℕ) (h : and (not (Nat.beq w₁ w₂)) (and (T.nbB x w₁) (T.nbB x w₂)) = true)
    (h1 : W (.pt w₁ z)) (h2 : W (.pt w₂ z)) : False := by
  simp only [Bool.and_eq_true, nbeq_iff] at h
  exact S.map.ne_of h.2.1 h.2.2 h.1 ((S.pt_spec h1).2.1.symm.trans (S.pt_spec h2).2.1)

lemma f_sees (w z : ℕ) (h : and (Nat.blt 0 w) (Nat.blt w T.N) = true) :
    Refutes W ((false, .pt w z) :: (true, .red (T.nb w 0)) ::
      lits (fun i => tgB T (T.nb z i) (T.nb w 0)) (fun i => (true, .pt (T.nb z i) (T.nb w 0))) T.r []) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  apply refutes_of
  by_cases h1 : W (.pt w z)
  swap
  · exact ⟨_, List.mem_cons_self, lit_false.mpr h1⟩
  by_cases h2 : rep T.K Φ (Φ (T.nb w 0)) = T.nb w 0
  swap
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, lit_true.mpr h2⟩
  obtain ⟨hz, he, hzr, hzw⟩ := S.pt_spec h1
  -- the parent of `w`
  have hp : T.nbB (T.nb w 0) w = true := S.ok.par w h.2 (by omega)
  have hpK := (RegT.nbB_iff.mp hp).1
  have hadj : G.Adj (Φ z) (Φ (T.nb w 0)) := by rw [he]; exact (S.map.adj_of (adB_of hp)).symm
  obtain ⟨i, hi, hu⟩ := S.map.exists_nb S.geo.reg hz hadj
  have hzu : T.nbB z (T.nb z i) = true := RegT.nbB_iff.mpr ⟨hz, i, hi, rfl⟩
  have huN : T.nb z i < T.N := S.ok.lt z hz i hi
  have hne : T.nb z i ≠ T.nb w 0 := by
    intro e
    rw [e] at hzu
    exact S.map.ne_of (S.ok.nbB_symm hzu hpK) hp hzw he
  have hr : rep T.K Φ (Φ (T.nb z i)) = T.nb w 0 := by rw [hu, h2]
  have hpt : W (.pt (T.nb z i) (T.nb w 0)) := ⟨hr, hne.symm, fun hK => by
    rw [S.ok.nb_leaf hzu hK, hzr]⟩
  have htg : tgB T (T.nb z i) (T.nb w 0) = true := by
    have := S.tg huN (by rw [hr]; exact hne.symm)
    rwa [hr] at this
  exact ⟨(true, .pt (T.nb z i) (T.nb w 0)), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (lits_mem (p := fun i => tgB T (T.nb z i) (T.nb w 0)) (f := fun i => (true, .pt (T.nb z i) (T.nb w 0))) hi htg)),
    lit_true.mpr hpt⟩

/-! ### The order of the children -/

omit S in
lemma f_eq0 (x a : ℕ) (h : ¬ W (.eq x a 0)) : False := h fun j hj => absurd hj (Nat.not_lt_zero j)

lemma lex_aux {x a w₁ w₂ c i : ℕ} (h : and (kidB T x a w₁ w₂) (keyB ks i c) = true) (h1 : W (.eq x a i)) :
    T.nb x a = w₁ ∧ T.nb x (a + 1) = w₂ ∧ ks[i]? = some c ∧ G.dist (Φ w₁) (Φ c) ≤ G.dist (Φ w₂) (Φ c) := by
  simp only [kidB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff, keyB_iff, Nat.succ_eq_add_one] at h
  obtain ⟨⟨hx, hw, h0, ha, rfl, rfl⟩, hi⟩ := h
  have h0' : (if T.cy x = 0 then 1 else 2) ≤ a := by
    by_cases hc : T.cy x = 0
    · rw [if_pos hc]; rw [hc] at h0; exact h0
    · rw [if_neg hc]
      have hb : Nat.beq (T.cy x) 0 = false := by rw [← Bool.not_eq_true, beq_iff]; exact hc
      rw [hb] at h0; exact h0
  have := S.lex x hx hw a h0' ha i c hi h1
  rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := Φ (T.nb x (a + 1)))]
  exact ⟨rfl, rfl, hi, this⟩

lemma f_lexa (x a w₁ w₂ c i f : ℕ) (h : and (kidB T x a w₁ w₂) (keyB ks i c) = true) (h1 : W (.eq x a i))
    (h2 : W (leV w₂ c f)) (h3 : ¬ W (leV w₁ c f)) : False := by
  obtain ⟨-, -, -, h4⟩ := S.lex_aux h h1
  rw [leV_iff] at h2 h3
  exact h3 (h4.trans h2)

lemma f_lexb (x a w₁ w₂ c i f : ℕ) (h : and (kidB T x a w₁ w₂) (keyB ks i c) = true) (h1 : W (.eq x a i))
    (h2 : W (leV w₂ c (Nat.succ f))) (h3 : ¬ W (leV w₁ c f)) (h5 : ¬ W (.eq x a (Nat.succ i))) : False := by
  obtain ⟨rfl, rfl, hi, h4⟩ := S.lex_aux h h1
  rw [leV_iff] at h2 h3
  apply h5
  intro j hj c' hc'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h6 | rfl
  · exact h1 j h6 c' hc'
  · rw [hi, Option.some.injEq] at hc'
    subst hc'
    rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (v := Φ (T.nb x (a + 1)))]
    omega

/-- **Every graph satisfies the clause families.** -/
theorem inputs : Inputs T n ks W where
  doml := S.f_doml
  domh := S.f_domh
  mon := f_mon
  adj := S.f_adj
  nbr := S.f_nbr
  uniq := S.f_uniq
  flat := S.f_flat
  comm := S.f_comm
  nored := S.f_nored
  lfb := f_lfb
  lfr := f_lfr
  wid := f_wid
  sum := f_sum
  totb := S.f_totb
  totr := S.f_totr
  ptc := S.f_ptc
  ptlf := S.f_ptlf
  rdc := fun w z _ => f_rdc w z
  rdl := f_rdl
  rep := S.f_rep
  cpu := S.f_cpu
  cpd := S.f_cpd
  sees := S.f_sees
  one := f_one
  sib := S.f_sib
  eq0 := f_eq0
  lexa := S.f_lexa
  lexb := S.f_lexb
  xlf := S.f_xlf
  xwid := f_xwid
  xsum := f_xsum
  totx := S.f_totx

/-- The families with the assumptions of a case. -/
theorem cinp {pos neg : List Var} {m e : ℕ} {z : Bool} (hp : ∀ i, Nat.blt i pos.length = true → W (nthV pos i))
    (hn : ∀ i, Nat.blt i neg.length = true → ¬ W (nthV neg i))
    (hf : 0 < m → ∀ s x : V, (if z = true then G.dist s x = e else e < G.dist s x) → nIn G s e x < m) :
    CInp T n ks pos neg m e z W where
  base := S.inputs
  pos := fun i hi h => h (hp i hi)
  neg := fun i hi h => hn i hi h
  far := by
    intro x s b h
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff] at h
    obtain ⟨hx, hm, hb⟩ := h
    have key : (if z = true then G.dist (Φ s) (Φ x) = e else e < G.dist (Φ s) (Φ x)) →
        (∀ i < T.r, bitB b i = true → G.dist (Φ s) (Φ (T.nb x i)) ≤ e) → False := by
      intro h1 h2
      have h3 := hf hm (Φ s) (Φ x) h1
      rw [S.nIn_eq _ _ hx] at h3
      have := mask_le (r := T.r) (m := b) h2
      omega
    cases z with
    | true =>
      refine refutes_of_not fun hno => key ?_ fun i hi hb => ?_
      · have h1 := hno _ List.mem_cons_self
        have h2 := hno _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [lit_false, not_not, leV_iff, SimpleGraph.dist_comm] at h1
        rw [lit_true, leV_iff, SimpleGraph.dist_comm, Nat.pred_eq_sub_one] at h2
        rw [if_pos rfl]; omega
      · have := hno _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lits_mem hi hb)))
        rwa [lit_false, not_not, leV_iff, SimpleGraph.dist_comm] at this
    | false =>
      refine refutes_of_not fun hno => key ?_ fun i hi hb => ?_
      · have h1 := hno _ List.mem_cons_self
        rw [lit_true, leV_iff, SimpleGraph.dist_comm] at h1
        rw [if_neg (by decide)]; omega
      · have := hno _ (List.mem_cons_of_mem _ (lits_mem hi hb))
        rwa [lit_false, not_not, leV_iff, SimpleGraph.dist_comm] at this

end Setup

/-! ### Existence -/

/-- The other neighbours of the vertices of a cycle, numbered. -/
lemma exists_pend {r : ℕ} (hr : ∀ v, G.degree v = r) {L : ℕ} (hL : 3 ≤ L) {c : ZMod L → V} (hc : IsCycleMap G L c)
    {κ : Type*} [LinearOrder κ] (key : V → κ) : ∃ y : ZMod L → ℕ → V,
      (∀ k, ∀ i < r - 2, G.Adj (c k) (y k i) ∧ y k i ≠ c (k + 1) ∧ y k i ≠ c (k - 1)) ∧
      (∀ k, ∀ i < r - 2, ∀ j < r - 2, y k i = y k j → i = j) ∧
      ∀ k i, i + 1 < r - 2 → key (y k i) ≤ key (y k (i + 1)) := by
  have cne : ∀ k : ZMod L, c (k + 1) ≠ c (k - 1) := fun k e => by
    have h1 := hc.inj e
    have h2 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; linear_combination h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have H : ∀ k, ∃ f : ℕ → V, (∀ i < r - 2, G.Adj (c k) (f i) ∧ f i ≠ c (k + 1) ∧ f i ≠ c (k - 1)) ∧
      (∀ i < r - 2, ∀ j < r - 2, f i = f j → i = j) ∧ ∀ i, i + 1 < r - 2 → key (f i) ≤ key (f (i + 1)) := by
    intro k
    obtain ⟨f, h1, h2, h3⟩ := exists_sorted key (c k) (((G.neighborFinset (c k)).erase (c (k - 1))).erase (c (k + 1)))
    have hm : c (k - 1) ∈ G.neighborFinset (c k) := by
      rw [mem_neighborFinset]
      have := hc.adj (k - 1); rw [sub_add_cancel] at this; exact this.symm
    have hp : c (k + 1) ∈ (G.neighborFinset (c k)).erase (c (k - 1)) :=
      mem_erase.mpr ⟨cne k, (mem_neighborFinset _ _ _).mpr (hc.adj k)⟩
    have hcard : #(((G.neighborFinset (c k)).erase (c (k - 1))).erase (c (k + 1))) = r - 2 := by
      rw [card_erase_of_mem hp, card_erase_of_mem hm, card_neighborFinset_eq_degree, hr]; omega
    rw [hcard] at h1 h2 h3
    refine ⟨f, fun i hi => ?_, h2, h3⟩
    have := h1 i hi
    rw [mem_erase, mem_erase, mem_neighborFinset] at this
    exact ⟨this.2.2, this.1, this.2.1⟩
  choose y hy using H
  exact ⟨y, fun k => (hy k).1, fun k => (hy k).2.1, fun k => (hy k).2.2⟩

/-- The keys are nodes of the cycle, or neighbours of nodes of the cycle whose children are not ordered. -/
def ksB (T : RegT) : List ℕ → Bool
  | [] => true
  | k :: l => (anyB T.g fun j => or (Nat.beq (T.sr j) k)
      (and (not (bitB T.W (T.sr j))) (anyB (T.r - 2) fun i => Nat.beq (T.nb (T.sr j) (i + 2)) k))) && ksB T l

lemma ksB_iff {T : RegT} : ∀ {l : List ℕ}, ksB T l = true → ∀ k ∈ l, ∃ j < T.g, T.sr j = k ∨
    (bitB T.W (T.sr j) = false ∧ ∃ i < T.r - 2, T.nb (T.sr j) (i + 2) = k)
  | [], _, k, hk => absurd hk (by simp)
  | k' :: l, h, k, hk => by
    rw [ksB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨j, hj, h1⟩ := anyB_iff.mp h.1
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff, anyB_iff, Bool.not_eq_true'] at h1
      exact ⟨j, hj, h1⟩
    · exact ksB_iff h.2 k hk

/-- **Every cycle of length `g` has a map with everything needed.** The numbering `y₀` of the other neighbours of `c j` is kept
where the children are not ordered. -/
theorem exists_setup {T : RegT} (hT : T.ok = true) (hL : 3 ≤ T.g) {n : ℕ} (geo : Geo G n T.g T.r T.d) {ks : List ℕ}
    (hks : ksB T ks = true) {c : ZMod T.g → V} (hc : IsCycleMap G T.g c) {y₀ : ZMod T.g → ℕ → V}
    (hy : ∀ k, ∀ i < T.r - 2, G.Adj (c k) (y₀ k i) ∧ y₀ k i ≠ c (k + 1) ∧ y₀ k i ≠ c (k - 1))
    (hyi : ∀ k, ∀ i < T.r - 2, ∀ j < T.r - 2, y₀ k i = y₀ k j → i = j) :
    ∃ Φ : ℕ → V, Setup T n ks G Φ ∧ ∀ j < T.g, Φ (T.sr j) = c j ∧
      (bitB T.W (T.sr j) = false → ∀ i < T.r - 2, Φ (T.nb (T.sr j) (i + 2)) = y₀ j i) := by
  have ok := RegT.ok_spec hT
  -- the images of the keys are known beforehand
  have H : ∀ k, ∃ u : V, k ∈ ks → ∀ Φ : ℕ → V, (∀ j < T.g, Φ (T.sr j) = c j ∧
      (bitB T.W (T.sr j) = false → ∀ i < T.r - 2, Φ (T.nb (T.sr j) (i + 2)) = y₀ j i)) → Φ k = u := by
    intro k
    by_cases hk : k ∈ ks
    · obtain ⟨j, hj, rfl | ⟨hb, i, hi, rfl⟩⟩ := ksB_iff hks k hk
      · exact ⟨c j, fun _ Φ h => (h j hj).1⟩
      · exact ⟨y₀ j i, fun _ Φ h => (h j hj).2 hb i hi⟩
    · exact ⟨c 0, fun h => absurd h hk⟩
  choose u hu using H
  let key : V → Lex (Fin ks.length → ℕ) := fun v => toLex fun i => G.dist (u (ks.get i)) v
  obtain ⟨y₁, h1, h2, h3⟩ := exists_pend geo.reg hL hc key
  let y : ZMod T.g → ℕ → V := fun k => if bitB T.W (T.sr k.val) = true then y₁ k else y₀ k
  have hval : ∀ j < T.g, ((j : ZMod T.g)).val = j := fun j hj => ZMod.val_natCast_of_lt hj
  obtain ⟨Φ, m, hs⟩ := exists_rmap hT geo.reg hL hc (y := y) (fun k i hi => by
      by_cases hb : bitB T.W (T.sr k.val) = true
      · simp only [y, if_pos hb]; exact h1 k i hi
      · simp only [y, if_neg hb]; exact hy k i hi) (fun k i hi j hj e => by
      by_cases hb : bitB T.W (T.sr k.val) = true
      · simp only [y, if_pos hb] at e; exact h2 k i hi j hj e
      · simp only [y, if_neg hb] at e; exact hyi k i hi j hj e) key
  have hspec : ∀ j < T.g, Φ (T.sr j) = c j ∧
      (bitB T.W (T.sr j) = false → ∀ i < T.r - 2, Φ (T.nb (T.sr j) (i + 2)) = y₀ j i) := fun j hj =>
    ⟨(hs j hj).1, fun hb i hi => by
      rw [(hs j hj).2 i hi]
      simp only [y, hval j hj, hb, if_neg (show ¬ false = true by decide)]⟩
  -- the key orders by the distances
  have hkey : ∀ v w, key v ≤ key w → ∀ (i k : ℕ), ks[i]? = some k → (∀ j < i, ∀ k' : ℕ, ks[j]? = some k' →
      G.dist (Φ k') v = G.dist (Φ k') w) → G.dist (Φ k) v ≤ G.dist (Φ k) w := by
    intro v w hvw i k hk he
    by_contra hlt
    push Not at hlt
    obtain ⟨hi, hik⟩ := List.getElem?_eq_some_iff.mp hk
    refine absurd hvw (not_le.mpr ⟨⟨i, hi⟩, fun j hj => ?_, ?_⟩)
    · have h4 := he j hj (ks.get j) (List.getElem?_eq_some_iff.mpr ⟨j.2, rfl⟩)
      rw [hu _ (List.get_mem _ _) Φ hspec] at h4
      exact h4.symm
    · have h4 : ks.get ⟨i, hi⟩ = k := hik
      show G.dist (u (ks.get ⟨i, hi⟩)) w < G.dist (u (ks.get ⟨i, hi⟩)) v
      rw [h4, ← hu k (List.mem_of_getElem? hk) Φ hspec]
      exact hlt
  refine ⟨Φ, ⟨⟨m.adj, m.inj, fun _ _ _ _ _ _ => le_rfl⟩, ok, geo, fun x hx hw a h0 ha i k hk he => ?_⟩, hspec⟩
  refine hkey _ _ ?_ i k hk he
  by_cases hc0 : T.cy x = 0
  · rw [if_pos hc0] at h0
    exact m.ord x a hx hc0 h0 ha
  · rw [if_neg hc0] at h0
    obtain ⟨h4, h5⟩ := ok.cyN x (hx.trans_le ok.KN) hc0
    have hj : T.cy x - 1 < T.g := by omega
    have h6 := (hs _ hj).2 (a - 2) (by omega)
    have h7 := (hs _ hj).2 (a - 1) (by omega)
    rw [h5, show a - 2 + 2 = a by omega] at h6
    rw [h5, show a - 1 + 2 = a + 1 by omega] at h7
    rw [h6, h7]
    simp only [y, hval _ hj, h5, if_pos hw]
    have := h3 ((T.cy x - 1 : ℕ) : ZMod T.g) (a - 2) (by omega)
    rwa [show a - 2 + 1 = a - 1 by omega] at this

end LeapsInBounds.Proofs.RegQ
