module

public import LeapsInBounds.Proofs.RegQVal
public import LeapsInBounds.Proofs.RegQTables
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The region of a short cycle in a regular graph, 4: case splits for degree 4, diameter 3

`Ref T n ks pos neg m e z`: the clause families with these assumptions are refuted.
* `no_cycle`: a refutation without assumptions excludes cycles of length `g` in girth `g`.
* `no_cycle6`: girth `6`, three cases: some two 6-cycles share a path of `3` edges; none do, but some two share a path of
  `2` edges; neither. In the second and third case no vertex at distance `3` from `s` has three neighbours at distance `2`.
* `no_cycle5`: girth `5`, three cases: some two 5-cycles share a path of `2` edges; none do, but some two share an
  edge; neither (this case can be split further, `no_cycle5c`). In the second and third case no vertex at distance `2` from `s` has three neighbours within `2` of `s`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.RegQ

open SimpleGraph Finset SatKernel LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

/-- No valuation satisfies the clause families and the assumptions. -/
def Ref (T : RegT) (n : ℕ) (ks : List ℕ) (pos neg : List Var) (m e : ℕ) (z : Bool) : Prop :=
  ∀ W, ¬ CInp T n ks pos neg m e z W

/-- "The neighbours number `i` of `c k` and `j` of `c k'` outside the cycle are within `f`." -/
def pv (T : RegT) (k i k' j f : ℕ) : Var := leV (T.nb (T.sr k) (i + 2)) (T.nb (T.sr k') (j + 2)) f

/-- All these variables for `k' = k + s`, degree `4`. -/
def pvs (T : RegT) (s f : ℕ) : List Var := (List.range T.g).flatMap fun k =>
  [pv T k 0 ((k + s) % T.g) 0 f, pv T k 0 ((k + s) % T.g) 1 f, pv T k 1 ((k + s) % T.g) 0 f, pv T k 1 ((k + s) % T.g) 1 f]

lemma nthV_mem : ∀ {l : List Var} {i : ℕ}, i < l.length → nthV l i ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | v :: l, 0, _ => List.mem_cons_self
  | v :: l, i + 1, h => List.mem_cons_of_mem _ (nthV_mem (l := l) (i := i) (by simpa using h))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The other neighbours of the vertices of a cycle, numbered, with prescribed first ones. -/
lemma exists_pend_with {r : ℕ} (hr : ∀ v, G.degree v = r) (hr3 : 3 ≤ r) {L : ℕ} (hL : 3 ≤ L) {c : ZMod L → V}
    (hc : IsCycleMap G L c) (p : ZMod L → V) (hp : ∀ k, G.Adj (c k) (p k) ∧ p k ≠ c (k + 1) ∧ p k ≠ c (k - 1)) :
    ∃ y : ZMod L → ℕ → V, (∀ k, ∀ i < r - 2, G.Adj (c k) (y k i) ∧ y k i ≠ c (k + 1) ∧ y k i ≠ c (k - 1)) ∧
      (∀ k, ∀ i < r - 2, ∀ j < r - 2, y k i = y k j → i = j) ∧ ∀ k, y k 0 = p k := by
  have H : ∀ k, ∃ f : ℕ → V, (∀ i < r - 2, G.Adj (c k) (f i) ∧ f i ≠ c (k + 1) ∧ f i ≠ c (k - 1)) ∧
      (∀ i < r - 2, ∀ j < r - 2, f i = f j → i = j) ∧ f 0 = p k := by
    intro k
    -- the key puts `p k` first
    obtain ⟨y, h1, h2, h3⟩ := exists_pend hr hL hc fun v => if v = p k then 0 else 1
    refine ⟨y k, h1 k, h2 k, ?_⟩
    have hs : p k ∈ (range (r - 2)).image (y k) := by
      have : (range (r - 2)).image (y k) = ((G.neighborFinset (c k)).erase (c (k - 1))).erase (c (k + 1)) := by
        apply eq_of_subset_of_card_le
        · intro v hv
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
          obtain ⟨h4, h5, h6⟩ := h1 k i (mem_range.mp hi)
          exact mem_erase.mpr ⟨h5, mem_erase.mpr ⟨h6, (mem_neighborFinset _ _ _).mpr h4⟩⟩
        · rw [card_image_of_injOn (fun i hi j hj e => h2 k i (mem_range.mp hi) j (mem_range.mp hj) e), card_range]
          have hm : c (k - 1) ∈ G.neighborFinset (c k) := by
            rw [mem_neighborFinset]
            have := hc.adj (k - 1); rw [sub_add_cancel] at this; exact this.symm
          have hq : c (k + 1) ∈ (G.neighborFinset (c k)).erase (c (k - 1)) :=
            mem_erase.mpr ⟨fun e => by
              have h1 := hc.inj e
              have h2 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; linear_combination h1
              rw [ZMod.natCast_eq_zero_iff] at h2
              have := Nat.le_of_dvd (by norm_num) h2
              omega, (mem_neighborFinset _ _ _).mpr (hc.adj k)⟩
          rw [card_erase_of_mem hq, card_erase_of_mem hm, card_neighborFinset_eq_degree, hr]; omega
      rw [this]
      exact mem_erase.mpr ⟨(hp k).2.1, mem_erase.mpr ⟨(hp k).2.2, (mem_neighborFinset _ _ _).mpr (hp k).1⟩⟩
    obtain ⟨i, hi, he⟩ := mem_image.mp hs
    rw [mem_range] at hi
    have hdown : ∀ i < r - 2, y k i = p k → y k 0 = p k := by
      intro i
      induction i with
      | zero => exact fun _ h => h
      | succ i ih =>
        intro hi he
        refine ih (by omega) ?_
        have := h3 k i hi
        rw [if_pos he] at this
        by_contra hne
        rw [if_neg hne] at this
        exact absurd this (by norm_num)
    exact hdown i hi he
  choose y hy using H
  exact ⟨y, fun k => (hy k).1, fun k => (hy k).2.1, fun k => (hy k).2.2⟩

/-- **The map of a cycle**, with all that the case splits use: the images of the other neighbours of `c j`. -/
theorem exists_map {T : RegT} (hT : T.ok = true) (hL : 3 ≤ T.g) {n : ℕ} (geo : Geo G n T.g T.r T.d) {ks : List ℕ}
    (hks : ksB T ks = true) {c : ZMod T.g → V} (hc : IsCycleMap G T.g c) {y₀ : ZMod T.g → ℕ → V}
    (hy : ∀ k, ∀ i < T.r - 2, G.Adj (c k) (y₀ k i) ∧ y₀ k i ≠ c (k + 1) ∧ y₀ k i ≠ c (k - 1))
    (hyi : ∀ k, ∀ i < T.r - 2, ∀ j < T.r - 2, y₀ k i = y₀ k j → i = j) :
    ∃ Φ : ℕ → V, Setup T n ks G Φ ∧ (∀ j < T.g, Φ (T.sr j) = c j) ∧
      (∀ j < T.g, ∀ i < T.r - 2, bitB T.W (T.sr j) = false → Φ (T.nb (T.sr j) (i + 2)) = y₀ j i) ∧
      ∀ j < T.g, ∀ i < T.r - 2, G.Adj (c j) (Φ (T.nb (T.sr j) (i + 2))) ∧ Φ (T.nb (T.sr j) (i + 2)) ≠ c (j + 1) ∧
        Φ (T.nb (T.sr j) (i + 2)) ≠ c (j - 1) := by
  obtain ⟨Φ, S, hs⟩ := exists_setup hT hL geo hks hc hy hyi
  refine ⟨Φ, S, fun j hj => (hs j hj).1, fun j hj i hi hb => (hs j hj).2 hb i hi, ?_⟩
  intro j hj i hi
  obtain ⟨hK, hcy, hn⟩ := S.ok.cyc j hj
  have hsub : ((T.g - 1 : ℕ) : ZMod T.g) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hnx : Φ (T.sr ((j + 1) % T.g)) = c (j + 1) := by
    rw [(hs _ (Nat.mod_lt _ (by omega))).1, ZMod.natCast_mod]; push_cast; rfl
  have hpv : Φ (T.sr ((j + (T.g - 1)) % T.g)) = c (j - 1) := by
    rw [(hs _ (Nat.mod_lt _ (by omega))).1, ZMod.natCast_mod, Nat.cast_add, hsub, sub_eq_add_neg]
  have ha := S.map.adj _ (i + 2) hK (by omega)
  rw [(hs j hj).1] at ha
  refine ⟨ha, fun e => ?_, fun e => ?_⟩
  · rcases hn with ⟨-, h6⟩ | ⟨-, h6⟩
    · have := S.map.inj _ (i + 2) 1 hK (by omega) (by omega) (by rw [e, h6, hnx]); omega
    · have := S.map.inj _ (i + 2) 0 hK (by omega) (by omega) (by rw [e, h6, hnx]); omega
  · rcases hn with ⟨h6, -⟩ | ⟨h6, -⟩
    · have := S.map.inj _ (i + 2) 0 hK (by omega) (by omega) (by rw [e, h6, hpv]); omega
    · have := S.map.inj _ (i + 2) 1 hK (by omega) (by omega) (by rw [e, h6, hpv]); omega

/-- A refutation against a map that satisfies the assumptions. -/
theorem Ref.false {T : RegT} {n : ℕ} {ks : List ℕ} {pos neg : List Var} {m e : ℕ} {z : Bool} (h : Ref T n ks pos neg m e z)
    {Φ : ℕ → V} (S : Setup T n ks G Φ) (hp : ∀ v ∈ pos, val T ks G Φ v) (hn : ∀ v ∈ neg, ¬ val T ks G Φ v)
    (hf : 0 < m → ∀ s x : V, (if z = true then G.dist s x = e else e < G.dist s x) → nIn G s e x < m) : False :=
  h _ (S.cinp (fun i hi => hp _ (nthV_mem (Nat.blt_eq.mp hi))) (fun i hi => hn _ (nthV_mem (Nat.blt_eq.mp hi))) hf)

/-- **A refutation excludes the shortest cycles**, if every such cycle has a numbering that satisfies the assumptions. -/
theorem no_cycle_of {T : RegT} (hT : T.ok = true) (hL : 3 ≤ T.g) {n : ℕ} (geo : Geo G n T.g T.r T.d) {ks : List ℕ}
    (hks : ksB T ks = true) {pos neg : List Var} {m e : ℕ} {z : Bool} (h : Ref T n ks pos neg m e z)
    {c : ZMod T.g → V} (hc : IsCycleMap G T.g c) {y₀ : ZMod T.g → ℕ → V}
    (hy : ∀ k, ∀ i < T.r - 2, G.Adj (c k) (y₀ k i) ∧ y₀ k i ≠ c (k + 1) ∧ y₀ k i ≠ c (k - 1))
    (hyi : ∀ k, ∀ i < T.r - 2, ∀ j < T.r - 2, y₀ k i = y₀ k j → i = j)
    (hpn : ∀ Φ : ℕ → V, (∀ j < T.g, ∀ i < T.r - 2, bitB T.W (T.sr j) = false → Φ (T.nb (T.sr j) (i + 2)) = y₀ j i) →
      (∀ j < T.g, ∀ i < T.r - 2, G.Adj (c j) (Φ (T.nb (T.sr j) (i + 2))) ∧ Φ (T.nb (T.sr j) (i + 2)) ≠ c (j + 1) ∧
        Φ (T.nb (T.sr j) (i + 2)) ≠ c (j - 1)) → (∀ v ∈ pos, val T ks G Φ v) ∧ ∀ v ∈ neg, ¬ val T ks G Φ v)
    (hf : 0 < m → ∀ s x : V, (if z = true then G.dist s x = e else e < G.dist s x) → nIn G s e x < m) : False := by
  obtain ⟨Φ, S, -, h1, h2⟩ := exists_map hT hL geo hks hc hy hyi
  obtain ⟨hp, hn⟩ := hpn Φ h1 h2
  exact h.false S hp hn hf

/-- Without assumptions. -/
theorem no_cycle {T : RegT} (hT : T.ok = true) (hL : 3 ≤ T.g) {n : ℕ} (geo : Geo G n T.g T.r T.d) {ks : List ℕ}
    (hks : ksB T ks = true) (h : Ref T n ks [] [] 0 0 false) (c : ZMod T.g → V) : ¬ IsCycleMap G T.g c := by
  intro hc
  obtain ⟨y, h1, h2, -⟩ := exists_pend geo.reg hL hc fun _ => 0
  exact no_cycle_of hT hL geo hks h hc h1 h2 (fun _ _ _ => ⟨by simp, by simp⟩) fun h => absurd h (by omega)

/-- The number of nodes bounds the number of vertices. -/
theorem card_le_K {T : RegT} (hT : T.ok = true) (hL : 3 ≤ T.g) {n : ℕ} (geo : Geo G n T.g T.r T.d) {c : ZMod T.g → V}
    (hc : IsCycleMap G T.g c) : n ≤ T.K := by
  obtain ⟨y, h1, h2, -⟩ := exists_pend geo.reg hL hc fun _ => 0
  obtain ⟨Φ, S, -⟩ := exists_setup hT hL geo (ks := []) rfl hc h1 h2
  have hs : (univ : Finset V) ⊆ (range T.K).image Φ := fun v _ => by
    obtain ⟨x, hx, rfl⟩ := S.map.onto S.ok geo v
    exact mem_image.mpr ⟨x, mem_range.mpr hx, rfl⟩
  have := (card_le_card hs).trans card_image_le
  rwa [card_univ, geo.card, card_range] at this

/-! ### Building short cycles -/

/-- A cycle from a list of vertices. -/
lemma cycle_of_list {L : ℕ} [NeZero L] {f : ℕ → V} (ha : ∀ i, i + 1 < L → G.Adj (f i) (f (i + 1))) (h0 : G.Adj (f (L - 1)) (f 0))
    (hi : ∀ i < L, ∀ j < i, f i ≠ f j) : IsCycleMap G L (fun k : ZMod L => f (ZMod.val k)) := by
  constructor
  · intro k
    have hk := ZMod.val_lt k
    show G.Adj (f (ZMod.val k)) (f (ZMod.val (k + 1)))
    rcases Nat.lt_or_ge (ZMod.val k + 1) L with h | h
    · have : k + 1 = ((ZMod.val k + 1 : ℕ) : ZMod L) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast_of_lt h]; exact ha _ h
    · have : k + 1 = 0 := by
        have h1 : ((ZMod.val k + 1 : ℕ) : ZMod L) = 0 := by rw [show ZMod.val k + 1 = L by omega, ZMod.natCast_self]
        push_cast at h1; rwa [ZMod.natCast_zmod_val] at h1
      rw [this, ZMod.val_zero, show ZMod.val k = L - 1 by omega]; exact h0
  · intro k k' e
    apply ZMod.val_injective
    rcases Nat.lt_trichotomy (ZMod.val k) (ZMod.val k') with h | h | h
    · exact absurd e.symm (hi _ (ZMod.val_lt k') _ h)
    · exact h
    · exact absurd e (hi _ (ZMod.val_lt k) _ h)

lemma three_of_card {S : Finset V} (h : 3 ≤ #S) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨T, hT, h3⟩ := exists_subset_card_eq h
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h3
  exact ⟨a, hT (by simp), b, hT (by simp), c, hT (by simp), hab, hac, hbc⟩

/-- A prescribed other neighbour of `c 0` and of `c j`. -/
lemma pend_two {T : RegT} (hL : 3 ≤ T.g) (hr : ∀ v, G.degree v = T.r) (hr3 : 3 ≤ T.r) {c : ZMod T.g → V}
    (hc : IsCycleMap G T.g c) {j : ZMod T.g} (hj : j ≠ 0) {a b : V} (ha : G.Adj (c 0) a ∧ a ≠ c (0 + 1) ∧ a ≠ c (0 - 1))
    (hb : G.Adj (c j) b ∧ b ≠ c (j + 1) ∧ b ≠ c (j - 1)) : ∃ y : ZMod T.g → ℕ → V,
      (∀ k, ∀ i < T.r - 2, G.Adj (c k) (y k i) ∧ y k i ≠ c (k + 1) ∧ y k i ≠ c (k - 1)) ∧
      (∀ k, ∀ i < T.r - 2, ∀ j < T.r - 2, y k i = y k j → i = j) ∧ y 0 0 = a ∧ y j 0 = b := by
  obtain ⟨y₁, h1, -, -⟩ := exists_pend hr hL hc fun _ => 0
  obtain ⟨y, h2, h3, h4⟩ := exists_pend_with hr hr3 hL hc (fun k => if k = 0 then a else if k = j then b else y₁ k 0) (fun k => by
    by_cases hk : k = 0
    · subst hk; rw [if_pos rfl]; exact ha
    · rw [if_neg hk]
      by_cases hk2 : k = j
      · subst hk2; rw [if_pos rfl]; exact hb
      · rw [if_neg hk2]; exact h1 k 0 (by omega))
  exact ⟨y, h2, h3, by rw [h4, if_pos rfl], by rw [h4, if_neg hj, if_pos rfl]⟩

/-! ### Girth 6 -/

/-- If no two 6-cycles share a path of three edges, then no vertex at distance `3` from `s` has three neighbours at distance `2`. -/
lemma far6 {n r : ℕ} (geo : Geo G n 6 r 3) (h : ∀ c : ZMod 6 → V, IsCycleMap G 6 c → ∀ a b, G.Adj (c 0) a →
    a ≠ c 1 → a ≠ c (-1) → G.Adj (c 3) b → b ≠ c 4 → b ≠ c 2 → ¬ G.Adj a b) (s x : V) (hd : 2 < G.dist s x) :
    nIn G s 2 x < 3 := by
  have h3 : G.dist s x = 3 := by have := geo.diam s x; omega
  by_contra hn
  push Not at hn
  obtain ⟨w₁, h1, w₂, h2, w₃, h4, h12, h13, h23⟩ := three_of_card hn
  have hw : ∀ w ∈ (G.neighborFinset x).filter (fun w => G.dist s w ≤ 2), G.Adj x w ∧ G.dist s w = 2 := by
    intro w hw
    rw [mem_filter, mem_neighborFinset] at hw
    have := geo.tri s hw.1
    exact ⟨hw.1, by omega⟩
  obtain ⟨a1, d1⟩ := hw _ h1
  obtain ⟨a2, d2⟩ := hw _ h2
  obtain ⟨a3, d3⟩ := hw _ h4
  obtain ⟨u₁, b1, e1⟩ := geo.pred (s := s) (a := w₁) (by omega)
  obtain ⟨u₂, b2, e2⟩ := geo.pred (s := s) (a := w₂) (by omega)
  obtain ⟨u₃, b3, e3⟩ := geo.pred (s := s) (a := w₃) (by omega)
  rw [d1] at e1; rw [d2] at e2; rw [d3] at e3
  have su : ∀ u, G.dist s u + 1 = 2 → G.Adj s u := fun u hu => dist_eq_one_iff_adj.mp (by omega)
  -- the first steps are different
  have hu : ∀ w w' u, G.Adj x w → G.Adj x w' → w ≠ w' → G.Adj w u → G.Adj w' u → G.dist s u + 1 = 2 → False := by
    intro w w' u hw hw' hne hwu hwu' hsu
    have hux : G.dist u x = 2 := by
      have h5 := geo.tri u hw.symm
      rw [dist_eq_one_iff_adj.mpr hwu.symm] at h5
      have h6 : G.dist s x ≤ G.dist s u + G.dist u x := (geo.conn.preconnected s u).dist_triangle_left x
      omega
    have := geo.n3 u x w w' hw hw' hne (by rw [dist_eq_one_iff_adj.mpr hwu.symm, hux]) (by
      rw [dist_eq_one_iff_adj.mpr hwu'.symm, hux])
    omega
  have n12 : u₁ ≠ u₂ := fun e => hu w₁ w₂ u₁ a1 a2 h12 b1 (e ▸ b2) e1
  have n13 : u₁ ≠ u₃ := fun e => hu w₁ w₃ u₁ a1 a3 h13 b1 (e ▸ b3) e1
  have n23 : u₂ ≠ u₃ := fun e => hu w₂ w₃ u₂ a2 a3 h23 b2 (e ▸ b3) e2
  let f : ℕ → V := fun i => match i with
    | 0 => s | 1 => u₁ | 2 => w₁ | 3 => x | 4 => w₂ | _ => u₂
  have df : ∀ i < 6, G.dist s (f i) = if i ≤ 3 then i else 6 - i := by
    intro i hi
    have d4 : G.dist s u₁ = 1 := by omega
    have d5 : G.dist s u₂ = 1 := by omega
    interval_cases i <;> simp [f, h3, d1, d2, d4, d5]
  have hc : IsCycleMap G 6 (fun k : ZMod 6 => f (ZMod.val k)) := by
    refine cycle_of_list (L := 6) (f := f) (fun i hi => ?_) (su _ e2).symm fun i hi j hj e => ?_
    · have : i < 5 := by omega
      interval_cases i
      · exact su _ e1
      · exact b1.symm
      · exact a1.symm
      · exact a2
      · exact b2
    · have h5 := df i hi
      have h6 := df j (by omega)
      rw [e, h6] at h5
      split_ifs at h5 with k1 k2 k2 <;> try omega
      -- the two arcs
      have : (i = 5 ∧ j = 1) ∨ (i = 4 ∧ j = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n12 e.symm
      · exact h12 e.symm
  exact h _ hc u₃ w₃ (su _ e3) n13.symm n23.symm a3 h23.symm h13.symm b3.symm

/-- **Girth 6 in three cases.** -/
theorem no_cycle6 {n : ℕ} (geo : Geo G n 6 4 3)
    (h3 : Ref Q6_3 n [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false)
    (h2 : Ref Q6_2 n [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false)
    (h1 : Ref Q6 n [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false) (c : ZMod 6 → V) : ¬ IsCycleMap G 6 c := by
  -- the first case
  have k3 : ∀ c : ZMod 6 → V, IsCycleMap G 6 c → ∀ a b, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c 3) b → b ≠ c 4 →
      b ≠ c 2 → ¬ G.Adj a b := by
    intro c hc a b a1 a2 a3 b1 b2 b3 hab
    obtain ⟨y, y1, y2, y3, y4⟩ := pend_two (T := Q6_3) (by decide) geo.reg (by decide) hc (j := (3 : ZMod 6))
      (show (3 : ZMod 6) ≠ 0 by decide)
      (a := a) (b := b) ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine no_cycle_of (T := Q6_3) Q6_3_ok (by decide) geo (by decide +kernel) h3 hc y1 y2 (fun Φ hΦ _ => ⟨?_, by simp⟩)
      fun h => absurd h (by omega)
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    have y3' : y ((0 : ℕ) : ZMod Q6_3.g) 0 = a := y3
    have y4' : y ((3 : ℕ) : ZMod Q6_3.g) 0 = b := y4
    rw [pv, Setup.leV_iff, hΦ 0 (by decide) 0 (by decide) (by decide +kernel), hΦ 3 (by decide) 0 (by decide) (by decide +kernel),
      y3', y4']
    exact (dist_eq_one_iff_adj.mpr hab).le
  have hfar := far6 geo k3
  -- the second case
  have k2 : ∀ c : ZMod 6 → V, IsCycleMap G 6 c → ∀ a b, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c 2) b → b ≠ c 3 →
      b ≠ c 1 → ¬ G.dist a b ≤ 2 := by
    intro c hc a b a1 a2 a3 b1 b2 b3 hab
    obtain ⟨y, y1, y2, y3, y4⟩ := pend_two (T := Q6_2) (by decide) geo.reg (by decide) hc (j := (2 : ZMod 6))
      (show (2 : ZMod 6) ≠ 0 by decide)
      (a := a) (b := b) ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine no_cycle_of (T := Q6_2) Q6_2_ok (by decide) geo (by decide +kernel) h2 hc y1 y2 (fun Φ hΦ _ => ⟨?_, by simp⟩)
      fun _ s x hd => hfar s x hd
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    have y3' : y ((0 : ℕ) : ZMod Q6_2.g) 0 = a := y3
    have y4' : y ((2 : ℕ) : ZMod Q6_2.g) 0 = b := y4
    rw [pv, Setup.leV_iff, hΦ 0 (by decide) 0 (by decide) (by decide +kernel), hΦ 2 (by decide) 0 (by decide) (by decide +kernel),
      y3', y4']
    exact hab
  intro hc
  obtain ⟨y, y1, y2, -⟩ := exists_pend geo.reg (by norm_num) hc fun _ => 0
  refine no_cycle_of (T := Q6) Q6_ok (by decide) geo (by decide +kernel) h1 hc y1 y2 (fun Φ _ hΦ => ⟨by simp, ?_⟩)
    fun _ s x hd => hfar s x hd
  intro v hv hv2
  obtain ⟨k, hk, hv⟩ := List.mem_flatMap.mp hv
  have hk : k < 6 := List.mem_range.mp hk
  have key : ∀ i < 2, ∀ j < 2, ¬ G.dist (Φ (Q6.nb (Q6.sr k) (i + 2))) (Φ (Q6.nb (Q6.sr ((k + 2) % 6)) (j + 2))) ≤ 2 := by
    intro i hi j hj
    obtain ⟨a1, a2, a3⟩ := hΦ k hk i hi
    obtain ⟨b1, b2, b3⟩ := hΦ ((k + 2) % 6) (Nat.mod_lt _ (by norm_num)) j hj
    have hk2 : (((k + 2) % 6 : ℕ) : ZMod 6) = k + 2 := by rw [ZMod.natCast_mod]; push_cast; rfl
    refine k2 _ (hc.shift (k : ZMod 6)) _ _ (by rw [add_zero]; exact a1) a2 (by rw [← sub_eq_add_neg]; exact a3) ?_ ?_ ?_
    · rw [← hk2]; exact b1
    · have : (k : ZMod 6) + 3 = (((k + 2) % 6 : ℕ) : ZMod 6) + 1 := by rw [hk2]; ring
      rw [this]; exact b2
    · have : (k : ZMod 6) + 1 = (((k + 2) % 6 : ℕ) : ZMod 6) - 1 := by rw [hk2]; ring
      rw [this]; exact b3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> rw [pv, Setup.leV_iff] at hv2
  · exact key 0 (by norm_num) 0 (by norm_num) hv2
  · exact key 0 (by norm_num) 1 (by norm_num) hv2
  · exact key 1 (by norm_num) 0 (by norm_num) hv2
  · exact key 1 (by norm_num) 1 (by norm_num) hv2

/-! ### Girth 5 -/

/-- If no two 5-cycles share a path of two edges, then no vertex at distance `2` from `s` has three neighbours within `2` of `s`. -/
lemma far5 {n r : ℕ} (geo : Geo G n 5 r 3) (h : ∀ c : ZMod 5 → V, IsCycleMap G 5 c → ∀ a b, G.Adj (c 0) a →
    a ≠ c 1 → a ≠ c (-1) → G.Adj (c 2) b → b ≠ c 3 → b ≠ c 1 → ¬ G.Adj a b) (s x : V) (hd : G.dist s x = 2) :
    nIn G s 2 x < 3 := by
  by_contra hn
  push Not at hn
  obtain ⟨u, au, du⟩ := geo.pred (s := s) (a := x) (by omega)
  rw [hd] at du
  -- two more neighbours within `2`
  have hu : u ∈ (G.neighborFinset x).filter fun w => G.dist s w ≤ 2 :=
    mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr au, by omega⟩
  have h2 : 1 < #(((G.neighborFinset x).filter fun w => G.dist s w ≤ 2).erase u) := by
    rw [card_erase_of_mem hu]; unfold nIn at hn; omega
  obtain ⟨w₁, m1, w₂, m2, hne⟩ := one_lt_card.mp h2
  have hw : ∀ w ∈ ((G.neighborFinset x).filter fun w => G.dist s w ≤ 2).erase u, G.Adj x w ∧ G.dist s w = 2 ∧ w ≠ u := by
    intro w hw
    rw [mem_erase, mem_filter, mem_neighborFinset] at hw
    obtain ⟨h3, h4, h5⟩ := hw
    refine ⟨h4, ?_, h3⟩
    have := geo.tri s h4
    by_contra h6
    have := geo.n3 s x w u h4 au h3 (by omega) (by omega)
    omega
  obtain ⟨a1, d1, n1⟩ := hw _ m1
  obtain ⟨a2, d2, n2⟩ := hw _ m2
  obtain ⟨u₁, b1, e1⟩ := geo.pred (s := s) (a := w₁) (by omega)
  obtain ⟨u₂, b2, e2⟩ := geo.pred (s := s) (a := w₂) (by omega)
  rw [d1] at e1; rw [d2] at e2
  have su : ∀ u, G.dist s u + 1 = 2 → G.Adj s u := fun u hu => dist_eq_one_iff_adj.mp (by omega)
  -- no triangle, no 4-cycle
  have tri : ∀ p q t : V, G.Adj p q → G.Adj q t → G.Adj p t → False := by
    intro p q t h1 h2 h3
    have := geo.nf p q t h2 (by rw [dist_eq_one_iff_adj.mpr h1, dist_eq_one_iff_adj.mpr h3])
    rw [dist_eq_one_iff_adj.mpr h1] at this; omega
  have quad : ∀ p q q' t : V, G.Adj p q → G.Adj p q' → q ≠ q' → G.Adj q t → G.Adj q' t → t ≠ p → False := by
    intro p q q' t h1 h2 h3 h4 h5 h6
    have hd : G.dist p t = 2 := by
      have h7 := geo.tri p h4
      rw [dist_eq_one_iff_adj.mpr h1] at h7
      have h8 : G.dist p t ≠ 0 := fun h => h6 (geo.eq_of_dist h)
      have h9 : G.dist p t ≠ 1 := fun h => tri p q t h1 h4 (dist_eq_one_iff_adj.mp h)
      omega
    have := geo.n3 p t q q' h4.symm h5.symm h3 (by rw [dist_eq_one_iff_adj.mpr h1, hd]) (by
      rw [dist_eq_one_iff_adj.mpr h2, hd])
    omega
  have k1 : u ≠ u₁ := fun e => tri x w₁ u a1 (e ▸ b1) au
  have k2 : u ≠ u₂ := fun e => tri x w₂ u a2 (e ▸ b2) au
  have k3 : u₁ ≠ u₂ := fun e => quad x w₁ w₂ u₁ a1 a2 hne b1 (e ▸ b2) (fun h => by rw [h, hd] at e1; omega)
  let f : ℕ → V := fun i => match i with
    | 0 => s | 1 => u | 2 => x | 3 => w₁ | _ => u₁
  have hc : IsCycleMap G 5 (fun k : ZMod 5 => f (ZMod.val k)) := by
    refine cycle_of_list (L := 5) (f := f) (fun i hi => ?_) (su _ e1).symm fun i hi j hj e => ?_
    · have : i < 4 := by omega
      interval_cases i
      · exact su _ du
      · exact au.symm
      · exact a1
      · exact b1
    · have g0 : G.dist s (f 0) = 0 := dist_self
      have g1 : G.dist s (f 1) = 1 := by show G.dist s u = 1; omega
      have g2 : G.dist s (f 2) = 2 := hd
      have g3 : G.dist s (f 3) = 2 := d1
      have g4 : G.dist s (f 4) = 1 := by show G.dist s u₁ = 1; omega
      have h7 := congrArg (G.dist s) e
      interval_cases i <;> interval_cases j <;> first | omega | exact a1.ne e.symm | exact k1 e.symm
  exact h _ hc u₂ w₂ (su _ e2) k2.symm k3.symm a2 hne.symm n2 b2.symm

/-- "The first other neighbour of `c k` and child number `i` of the second one are within `f`." -/
def cv (T : RegT) (k i f : ℕ) : Var := leV (T.nb (T.sr k) 2) (T.nb (T.nb (T.sr k) 3) i) f

/-- All these variables, degree `4`. -/
def cvs (T : RegT) (f : ℕ) : List Var := (List.range T.g).flatMap fun k => [cv T k 1 f, cv T k 2 f, cv T k 3 f]

/-- The refutations for the third case of girth `5`: at once, or split further: two 5-cycles share a vertex (three cases, by the child `w` of
the second other neighbour of `c 0` that is within `2` of the first one); none do, but `y 0`, `y 2` have a common neighbour; neither. -/
def Refs5c (n : ℕ) : Prop := Ref Q5 n [0, 1, 5, 8, 2] [] (pvs Q5 1 2) 3 2 true ∨
  ((Ref Q5 n [0, 1, 5, 8, 2] [cv Q5 0 1 2] (pvs Q5 1 2) 3 2 true ∧
    Ref Q5 n [0, 1, 5, 8, 2] [cv Q5 0 2 2] (cv Q5 0 1 2 :: pvs Q5 1 2) 3 2 true ∧
    Ref Q5 n [0, 1, 5, 8, 2] [cv Q5 0 3 2] (cv Q5 0 1 2 :: cv Q5 0 2 2 :: pvs Q5 1 2) 3 2 true) ∧
   Ref Q5_2 n [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 2] (pvs Q5_2 1 2 ++ cvs Q5_2 2) 3 2 true ∧
   Ref Q5 n [0, 1, 5, 8, 2] [] (pvs Q5 1 2 ++ (pvs Q5 2 2 ++ cvs Q5 2)) 3 2 true)

/-- The variables `pvs T s f` are false, if this holds for the graph. -/
lemma pvs_false {T : RegT} (hr : T.r = 4) (hL : 0 < T.g) {n : ℕ} {ks : List ℕ} {Φ : ℕ → V} {c : ZMod T.g → V} (hc : IsCycleMap G T.g c)
    (h2 : ∀ j < T.g, ∀ i < T.r - 2, G.Adj (c j) (Φ (T.nb (T.sr j) (i + 2))) ∧ Φ (T.nb (T.sr j) (i + 2)) ≠ c (j + 1) ∧
        Φ (T.nb (T.sr j) (i + 2)) ≠ c (j - 1)) {s f : ℕ}
    (H : ∀ c : ZMod T.g → V, IsCycleMap G T.g c → ∀ a b, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c s) b → b ≠ c (s + 1) →
      b ≠ c (s - 1) → ¬ G.dist a b ≤ f) : ∀ v ∈ pvs T s f, ¬ val T ks G Φ v := by
  intro v hv hv2
  obtain ⟨k, hk, hv⟩ := List.mem_flatMap.mp hv
  have hk : k < T.g := List.mem_range.mp hk
  have key : ∀ i < 2, ∀ j < 2, ¬ G.dist (Φ (T.nb (T.sr k) (i + 2))) (Φ (T.nb (T.sr ((k + s) % T.g)) (j + 2))) ≤ f := by
    intro i hi j hj
    obtain ⟨a1, a2, a3⟩ := h2 k hk i (by omega)
    obtain ⟨b1, b2, b3⟩ := h2 ((k + s) % T.g) (Nat.mod_lt _ hL) j (by omega)
    have hk2 : (((k + s) % T.g : ℕ) : ZMod T.g) = k + s := by rw [ZMod.natCast_mod]; push_cast; rfl
    refine H _ (hc.shift (k : ZMod T.g)) _ _ (by rw [add_zero]; exact a1) a2 (by rw [← sub_eq_add_neg]; exact a3) ?_ ?_ ?_
    · rw [← hk2]; exact b1
    · have : (k : ZMod T.g) + (s + 1) = (((k + s) % T.g : ℕ) : ZMod T.g) + 1 := by rw [hk2]; ring
      rw [this]; exact b2
    · have : (k : ZMod T.g) + (s - 1) = (((k + s) % T.g : ℕ) : ZMod T.g) - 1 := by rw [hk2]; ring
      rw [this]; exact b3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> rw [pv, Setup.leV_iff] at hv2
  · exact key 0 (by norm_num) 0 (by norm_num) hv2
  · exact key 0 (by norm_num) 1 (by norm_num) hv2
  · exact key 1 (by norm_num) 0 (by norm_num) hv2
  · exact key 1 (by norm_num) 1 (by norm_num) hv2

/-- **The third case of girth 5.** -/
theorem no_cycle5c {n : ℕ} (geo : Geo G n 5 4 3) (hfar : ∀ s x : V, G.dist s x = 2 → nIn G s 2 x < 3)
    (k2 : ∀ c : ZMod 5 → V, IsCycleMap G 5 c → ∀ a b, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c 1) b → b ≠ c 2 →
      b ≠ c 0 → ¬ G.dist a b ≤ 2) (h : Refs5c n) (c : ZMod 5 → V) : ¬ IsCycleMap G 5 c := by
  have k2' : ∀ c : ZMod 5 → V, IsCycleMap G 5 c → ∀ a b, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c (1 : ℕ)) b →
      b ≠ c ((1 : ℕ) + 1) → b ≠ c ((1 : ℕ) - 1) → ¬ G.dist a b ≤ 2 := by
    intro c hc a b a1 a2 a3 b1 b2 b3
    refine k2 c hc a b a1 a2 a3 (by rwa [Nat.cast_one] at b1) (fun e => b2 ?_) (fun e => b3 ?_)
    · rw [e]; rfl
    · rw [e]; rfl
  rcases h with h1 | ⟨⟨r1, r2, r3⟩, r4, r5⟩
  · intro hc
    obtain ⟨y, y1, y2, -⟩ := exists_pend geo.reg (by norm_num) hc fun _ => 0
    obtain ⟨Φ, S, -, -, hΦ⟩ := exists_map (T := Q5) Q5_ok (by decide) geo (ks := [0, 1, 5, 8, 2]) (by decide +kernel) hc y1 y2
    exact h1.false S (by simp) (pvs_false (T := Q5) (n := n) rfl (by decide) hc hΦ k2') fun _ s x hd => hfar s x hd
  -- two 5-cycles with a common vertex
  have k4 : ∀ c : ZMod 5 → V, IsCycleMap G 5 c → ∀ a b w, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c 0) b → b ≠ c 1 →
      b ≠ c (-1) → a ≠ b → G.Adj b w → w ≠ c 0 → ¬ G.dist a w ≤ 2 := by
    intro c hc a b w a1 a2 a3 b1 b2 b3 hab hw hw0 hd
    obtain ⟨y, y1, y2, -⟩ := exists_pend geo.reg (by norm_num) hc fun _ => 0
    obtain ⟨Φ, S, hc0, -, hΦ⟩ := exists_map (T := Q5) Q5_ok (by decide) geo (ks := [0, 1, 5, 8, 2]) (by decide +kernel) hc y1 y2
    have hneg := pvs_false (T := Q5) (n := n) (ks := [0, 1, 5, 8, 2]) (s := 1) (f := 2) rfl (by decide) hc hΦ k2'
    have e0 : Φ 0 = c 0 := hc0 0 (by decide)
    -- `a`, `b` are the images of the nodes `3`, `4`
    have hab' : ∀ v, G.Adj (c 0) v → v ≠ c 1 → v ≠ c (-1) → v = Φ 3 ∨ v = Φ 4 := by
      intro v v1 v2 v3
      obtain ⟨i, hi, hiv⟩ := S.map.exists_nb geo.reg (v := 0) (by decide) (w := v) (by rw [e0]; exact v1)
      have hi : i < 4 := hi
      have n1 : Φ 1 = c 1 := by have := hc0 1 (by decide); rw [Nat.cast_one] at this; exact this
      have n2 : Φ 2 = c (-1) := hc0 4 (by decide)
      interval_cases i
      · exact absurd (hiv.symm.trans n1) v2
      · exact absurd (hiv.symm.trans n2) v3
      · exact Or.inl hiv.symm
      · exact Or.inr hiv.symm
    -- a child of the node `4` within `2` of the node `3`
    have hch : ∃ i, 1 ≤ i ∧ i < 4 ∧ G.dist (Φ 3) (Φ (Q5.nb 4 i)) ≤ 2 := by
      have child : ∀ w, G.Adj (Φ 4) w → w ≠ c 0 → G.dist (Φ 3) w ≤ 2 → ∃ i, 1 ≤ i ∧ i < 4 ∧ G.dist (Φ 3) (Φ (Q5.nb 4 i)) ≤ 2 := by
        intro w hw hw0 hd
        obtain ⟨i, hi, hiw⟩ := S.map.exists_nb geo.reg (v := 4) (by decide) hw
        refine ⟨i, ?_, hi, by rw [hiw]; exact hd⟩
        rcases Nat.eq_zero_or_pos i with rfl | h
        · have h0 : Q5.nb 4 0 = 0 := by decide +kernel
          rw [h0, e0] at hiw
          exact absurd hiw.symm hw0
        · exact h
      rcases hab' a a1 a2 a3 with rfl | rfl <;> rcases hab' b b1 b2 b3 with rfl | rfl
      · exact absurd rfl hab
      · exact child w hw hw0 hd
      · -- the other way round: the vertex between `a` and `w`
        have hw4 : w ≠ Φ 4 := by
          rintro rfl
          -- triangle
          have := geo.nf (c 0) (Φ 3) (Φ 4) hw (by rw [dist_eq_one_iff_adj.mpr b1, dist_eq_one_iff_adj.mpr a1])
          rw [dist_eq_one_iff_adj.mpr b1] at this; omega
        have hne1 : ¬ G.Adj (Φ 4) w := by
          intro h
          -- 4-cycle `c 0, 3, w, 4`
          have hd0 : G.dist (c 0) w = 2 := by
            have h7 := geo.tri (c 0) hw
            rw [dist_eq_one_iff_adj.mpr b1] at h7
            have h8 : G.dist (c 0) w ≠ 0 := fun h => hw0 (geo.eq_of_dist h)
            have h9 : G.dist (c 0) w ≠ 1 := fun h' => by
              have := geo.nf (c 0) (Φ 3) w hw (by rw [dist_eq_one_iff_adj.mpr b1, h'])
              rw [dist_eq_one_iff_adj.mpr b1] at this; omega
            omega
          have := geo.n3 (c 0) w (Φ 3) (Φ 4) hw.symm h.symm hab.symm (by rw [dist_eq_one_iff_adj.mpr b1, hd0])
            (by rw [dist_eq_one_iff_adj.mpr a1, hd0])
          omega
        have hd2 : G.dist (Φ 4) w = 2 := by
          have h0 : G.dist (Φ 4) w ≠ 0 := fun h => hw4 (geo.eq_of_dist h)
          have h1 : G.dist (Φ 4) w ≠ 1 := fun h => hne1 (dist_eq_one_iff_adj.mp h)
          omega
        obtain ⟨p, p1, p2⟩ := geo.pred (s := Φ 4) (a := w) (by omega)
        have p3 : G.Adj (Φ 4) p := dist_eq_one_iff_adj.mp (by omega)
        refine child p p3 ?_ ?_
        · rintro rfl
          -- triangle `c 0, 3, w`
          have := geo.nf w (Φ 3) (c 0) b1.symm (by rw [dist_eq_one_iff_adj.mpr hw.symm, dist_eq_one_iff_adj.mpr p1])
          rw [dist_eq_one_iff_adj.mpr hw.symm] at this; omega
        · have h1 := geo.tri (Φ 3) p1
          rw [dist_eq_one_iff_adj.mpr hw] at h1
          omega
      · exact absurd rfl hab
    -- the first such child
    have hv : ∀ i, val Q5 [0, 1, 5, 8, 2] G Φ (cv Q5 0 i 2) ↔ G.dist (Φ 3) (Φ (Q5.nb 4 i)) ≤ 2 := fun i => Setup.leV_iff
    have hf : 0 < 3 → ∀ s x : V, (if true = true then G.dist s x = 2 else 2 < G.dist s x) → nIn G s 2 x < 3 := fun _ s x hd => hfar s x hd
    by_cases c1 : G.dist (Φ 3) (Φ (Q5.nb 4 1)) ≤ 2
    · exact r1.false S (by simpa [hv] using c1) hneg hf
    by_cases c2 : G.dist (Φ 3) (Φ (Q5.nb 4 2)) ≤ 2
    · refine r2.false S (by simpa [hv] using c2) (fun v hv' => ?_) hf
      rcases List.mem_cons.mp hv' with rfl | hv'
      · rw [hv]; exact c1
      · exact hneg v hv'
    obtain ⟨i, i1, i4, hi⟩ := hch
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact c1 hi
    · exact c2 hi
    refine r3.false S (by simpa [hv] using hi) (fun v hv' => ?_) hf
    rcases List.mem_cons.mp hv' with rfl | hv'
    · rw [hv]; exact c1
    rcases List.mem_cons.mp hv' with rfl | hv'
    · rw [hv]; exact c2
    · exact hneg v hv'
  -- so the variables `cvs` are false
  have cvsf : ∀ (T : RegT), T.r = 4 → ∀ (hg : T.g = 5) (n' : ℕ) (ks : List ℕ) (Φ : ℕ → V) (c : ZMod 5 → V), IsCycleMap G 5 c →
      Setup T n' ks G Φ → (∀ j : ℕ, j < 5 → Φ (T.sr j) = c j) → (∀ j : ℕ, j < 5 → ∀ i < 2, G.Adj (c j) (Φ (T.nb (T.sr j) (i + 2))) ∧
        Φ (T.nb (T.sr j) (i + 2)) ≠ c (j + 1) ∧ Φ (T.nb (T.sr j) (i + 2)) ≠ c (j - 1)) →
      (∀ j < 5, T.nb (T.sr j) 3 < T.K ∧ T.nb (T.nb (T.sr j) 3) 0 = T.sr j) → ∀ v ∈ cvs T 2, ¬ val T ks G Φ v := by
    intro T hr hg n' ks Φ c hc S hc0 hΦ hK v hv hv2
    obtain ⟨k, hk, hv⟩ := List.mem_flatMap.mp hv
    have hk : k < 5 := by have := List.mem_range.mp hk; omega
    obtain ⟨a1, a2, a3⟩ := hΦ k hk 0 (by norm_num)
    obtain ⟨b1, b2, b3⟩ := hΦ k hk 1 (by norm_num)
    obtain ⟨hK1, hK2⟩ := hK k hk
    have key : ∀ i, 1 ≤ i → i < 4 → ¬ G.dist (Φ (T.nb (T.sr k) 2)) (Φ (T.nb (T.nb (T.sr k) 3) i)) ≤ 2 := by
      intro i i1 i4
      refine k4 _ (hc.shift (k : ZMod 5)) _ (Φ (T.nb (T.sr k) 3)) _ (by rw [add_zero]; exact a1) a2 (by rw [← sub_eq_add_neg]; exact a3)
        (by rw [add_zero]; exact b1) b2 (by rw [← sub_eq_add_neg]; exact b3) (fun e => ?_) (S.map.adj _ i hK1 (by omega)) (fun e => ?_)
      · have := S.map.inj _ 2 3 (S.ok.cyc k (by omega)).1 (by omega) (by omega) e; omega
      · rw [add_zero] at e
        have := S.map.inj _ i 0 hK1 (by omega) (by omega) (by rw [hK2, hc0 k hk]; exact e); omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> rw [cv, Setup.leV_iff] at hv2
    · exact key 1 (by norm_num) (by norm_num) hv2
    · exact key 2 (by norm_num) (by norm_num) hv2
    · exact key 3 (by norm_num) (by norm_num) hv2
  -- a common neighbour of `y 0`, `y 2`
  have k5 : ∀ c : ZMod 5 → V, IsCycleMap G 5 c → ∀ a b, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c (2 : ℕ)) b → b ≠ c ((2 : ℕ) + 1) →
      b ≠ c ((2 : ℕ) - 1) → ¬ G.dist a b ≤ 2 := by
    intro c hc a b a1 a2 a3 b1 b2 b3 hab
    obtain ⟨y, y1, y2, y3, y4⟩ := pend_two (T := Q5_2) (by decide) geo.reg (by decide) hc (j := (2 : ZMod 5))
      (show (2 : ZMod 5) ≠ 0 by decide) (a := a) (b := b) ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    obtain ⟨Φ, S, hc0, hs, hΦ⟩ := exists_map (T := Q5_2) Q5_2_ok (by decide) geo (ks := [0, 1, 5, 8, 2]) (by decide +kernel) hc y1 y2
    refine r4.false S (fun v hv => ?_) (fun v hv => ?_) fun _ s x hd => hfar s x hd
    · rw [List.mem_singleton] at hv
      subst hv
      have y3' : y ((0 : ℕ) : ZMod Q5_2.g) 0 = a := y3
      have y4' : y ((2 : ℕ) : ZMod Q5_2.g) 0 = b := y4
      rw [pv, Setup.leV_iff, hs 0 (by decide) 0 (by decide) (by decide +kernel), hs 2 (by decide) 0 (by decide) (by decide +kernel), y3', y4']
      exact hab
    · rcases List.mem_append.mp hv with hv | hv
      · exact pvs_false (T := Q5_2) (n := n) rfl (by decide) hc hΦ k2' v hv
      · exact cvsf Q5_2 rfl rfl n _ Φ c hc S hc0 hΦ (by decide +kernel) v hv
  intro hc
  obtain ⟨y, y1, y2, -⟩ := exists_pend geo.reg (by norm_num) hc fun _ => 0
  obtain ⟨Φ, S, hc0, -, hΦ⟩ := exists_map (T := Q5) Q5_ok (by decide) geo (ks := [0, 1, 5, 8, 2]) (by decide +kernel) hc y1 y2
  refine r5.false S (by simp) (fun v hv => ?_) fun _ s x hd => hfar s x hd
  rcases List.mem_append.mp hv with hv | hv
  · exact pvs_false (T := Q5) (n := n) rfl (by decide) hc hΦ k2' v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact pvs_false (T := Q5) (n := n) rfl (by decide) hc hΦ k5 v hv
  · exact cvsf Q5 rfl rfl n _ Φ c hc S hc0 hΦ (by decide +kernel) v hv

/-- **Girth 5 in three cases.** -/
theorem no_cycle5 {n : ℕ} (geo : Geo G n 5 4 3)
    (h3 : Ref Q5_2 n [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false)
    (h2 : Ref Q5_1 n [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true)
    (h1 : Refs5c n) (c : ZMod 5 → V) : ¬ IsCycleMap G 5 c := by
  have k3 : ∀ c : ZMod 5 → V, IsCycleMap G 5 c → ∀ a b, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c 2) b → b ≠ c 3 →
      b ≠ c 1 → ¬ G.Adj a b := by
    intro c hc a b a1 a2 a3 b1 b2 b3 hab
    obtain ⟨y, y1, y2, y3, y4⟩ := pend_two (T := Q5_2) (by decide) geo.reg (by decide) hc (j := (2 : ZMod 5))
      (show (2 : ZMod 5) ≠ 0 by decide)
      (a := a) (b := b) ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine no_cycle_of (T := Q5_2) Q5_2_ok (by decide) geo (by decide +kernel) h3 hc y1 y2 (fun Φ hΦ _ => ⟨?_, by simp⟩)
      fun h => absurd h (by omega)
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    have y3' : y ((0 : ℕ) : ZMod Q5_2.g) 0 = a := y3
    have y4' : y ((2 : ℕ) : ZMod Q5_2.g) 0 = b := y4
    rw [pv, Setup.leV_iff, hΦ 0 (by decide) 0 (by decide) (by decide +kernel), hΦ 2 (by decide) 0 (by decide) (by decide +kernel),
      y3', y4']
    exact (dist_eq_one_iff_adj.mpr hab).le
  have hfar := far5 geo k3
  have k2 : ∀ c : ZMod 5 → V, IsCycleMap G 5 c → ∀ a b, G.Adj (c 0) a → a ≠ c 1 → a ≠ c (-1) → G.Adj (c 1) b → b ≠ c 2 →
      b ≠ c 0 → ¬ G.dist a b ≤ 2 := by
    intro c hc a b a1 a2 a3 b1 b2 b3 hab
    obtain ⟨y, y1, y2, y3, y4⟩ := pend_two (T := Q5_1) (by decide) geo.reg (by decide) hc (j := (1 : ZMod 5))
      (show (1 : ZMod 5) ≠ 0 by decide)
      (a := a) (b := b) ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine no_cycle_of (T := Q5_1) Q5_1_ok (by decide) geo (by decide +kernel) h2 hc y1 y2 (fun Φ hΦ _ => ⟨?_, by simp⟩)
      fun _ s x hd => hfar s x hd
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    have y3' : y ((0 : ℕ) : ZMod Q5_1.g) 0 = a := y3
    have y4' : y ((1 : ℕ) : ZMod Q5_1.g) 0 = b := y4
    rw [pv, Setup.leV_iff, hΦ 0 (by decide) 0 (by decide) (by decide +kernel), hΦ 1 (by decide) 0 (by decide) (by decide +kernel),
      y3', y4']
    exact hab
  exact no_cycle5c geo hfar k2 h1 c

end LeapsInBounds.Proofs.RegQ
