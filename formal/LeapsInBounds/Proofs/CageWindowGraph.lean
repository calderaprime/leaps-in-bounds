module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.RegularMatrix
import Mathlib.Tactic

/-!
# Regular graphs of odd girth, slightly above the Moore bound: walks

`Excess G d D e`: `G` is connected and `d`-regular of girth at least `2D + 1`, with `M(d, D) + e`
vertices, `M(d, D) = 1 + d (1 + (d-1) + … + (d-1)^(D-1))`.

* `nbw_unique`: two non-backtracking walks with the same ends and total length less than the girth
  are equal (both are paths, and two different paths would contain a short cycle).
* `far G D x y = 1 - N(x, y)`, where `N` counts the non-backtracking walks of length at most `D`:
  it is `1` if the distance of `x` and `y` is more than `D`, else `0`. Its row sums are `e`.
* `lower_of_no_excess`: if `Excess G d D e` is impossible for all `e < t`, then every `d`-regular
  graph of girth `2D + 1` has at least `M(d, D) + t` vertices. For odd `d` only the even `e` matter
  (`lower_of_no_excess_odd`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Short non-backtracking walks are paths, and unique -/

/-- Two paths with the same ends and total length less than the girth are equal. -/
lemma path_unique {n : ℕ} (hg : (n : ℕ∞) < G.egirth) {a b : V} {p q : G.Walk a b}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : p.length + q.length ≤ n) : p = q := by
  by_contra h
  obtain ⟨_, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have : (c.length : ℕ∞) ≤ n := by exact_mod_cast hcl.trans hlen
  exact absurd (hc.egirth_le_length.trans this) (not_le.mpr hg)

/-- A non-backtracking walk shorter than the girth is a path. -/
lemma exists_path {x : V} : ∀ {j : ℕ} {l : List V}, l ∈ nbw G x j → (j : ℕ∞) < G.egirth →
    ∃ (w : V) (p : G.Walk w x), w = l.headD x ∧ p.IsPath ∧ p.support = l ∧ p.length = j
  | 0, l, h, _ => by
    rw [mem_nbw_zero.mp h]
    exact ⟨x, Walk.nil, rfl, Walk.IsPath.nil, rfl, rfl⟩
  | j + 1, l, h, hg => by
    obtain ⟨u, l', rfl, hl', hadj, hnb⟩ := mem_nbw_succ.mp h
    obtain ⟨w, p, hw, hp, hs, hl⟩ := exists_path hl'
      (lt_of_le_of_lt (by exact_mod_cast Nat.le_succ j) hg)
    rw [← hw] at hadj
    refine ⟨u, Walk.cons hadj.symm p, rfl, ?_, by rw [Walk.support_cons, hs],
      by rw [Walk.length_cons, hl]⟩
    rw [Walk.cons_isPath_iff]
    refine ⟨hp, fun hu => hnb ?_⟩
    have huw : u ≠ w := hadj.ne.symm
    have heq := path_unique hg (hp.takeUntil hu) (q := Walk.cons hadj Walk.nil)
      (by simpa using huw.symm)
      (by have := p.length_takeUntil_le_length hu; simp; omega)
    have hsnd : u = p.snd := by
      rw [← p.snd_takeUntil huw hu, heq]; simp
    rw [← hs]
    cases p with
    | nil => simp at hu; exact absurd hu huw
    | cons a q =>
      rw [hsnd]
      cases q <;> simp

/-- **Two non-backtracking walks with the same ends and total length less than the girth are
equal.** -/
theorem nbw_unique {x : V} {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (hg : ((j₁ + j₂ : ℕ) : ℕ∞) < G.egirth)
    (he : l₁.headD x = l₂.headD x) : l₁ = l₂ := by
  obtain ⟨w₁, p, e₁, hp, s₁, n₁⟩ := exists_path h₁
    (lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right j₁ j₂) hg)
  obtain ⟨w₂, q, e₂, hq, s₂, n₂⟩ := exists_path h₂
    (lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left j₂ j₁) hg)
  obtain rfl : w₁ = w₂ := by rw [e₁, e₂, he]
  rw [← s₁, ← s₂, path_unique hg hp hq (by rw [n₁, n₂])]

lemma nbwLE_unique {D : ℕ} (hg : ((2 * D : ℕ) : ℕ∞) < G.egirth) {x : V} {l₁ l₂ : List V}
    (h₁ : l₁ ∈ nbwLE G x D) (h₂ : l₂ ∈ nbwLE G x D) (he : l₁.headD x = l₂.headD x) : l₁ = l₂ := by
  obtain ⟨j₁, hj₁, m₁⟩ := mem_biUnion.mp h₁
  obtain ⟨j₂, hj₂, m₂⟩ := mem_biUnion.mp h₂
  rw [mem_range] at hj₁ hj₂
  exact nbw_unique m₁ m₂ (lt_of_le_of_lt (by exact_mod_cast (by omega : j₁ + j₂ ≤ 2 * D)) hg) he

/-- At most one walk of length at most `D` joins two vertices. -/
lemma mult_le_one {D : ℕ} (hg : ((2 * D : ℕ) : ℕ∞) < G.egirth) (x y : V) :
    mult (G := G) x D y ≤ 1 := by
  unfold mult
  refine card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨ha, ea⟩ := mem_filter.mp ha
  obtain ⟨hb, eb⟩ := mem_filter.mp hb
  exact nbwLE_unique hg ha hb (ea.trans eb.symm)

/-- There is no closed non-backtracking walk of length `1, …, 2D`. -/
lemma walkNum_self {D : ℕ} (hg : ((2 * D : ℕ) : ℕ∞) < G.egirth) {i : ℕ} (h0 : i ≠ 0)
    (hi : i ≤ 2 * D) (x : V) : walkNum G i x x = 0 := by
  unfold walkNum
  rw [card_eq_zero, filter_eq_empty_iff]
  intro l hl e
  have := nbw_unique hl (mem_nbw_zero.mpr rfl : [x] ∈ nbw G x 0)
    (lt_of_le_of_lt (by exact_mod_cast (by omega : i + 0 ≤ 2 * D)) hg) (by rw [e]; rfl)
  have hlen := length_of_mem_nbw hl
  rw [this, List.length_singleton] at hlen
  omega

/-! ### Far pairs -/

variable (G) in
/-- `1` if no non-backtracking walk of length at most `D` joins `x` and `y`, else `0`. -/
noncomputable def far (D : ℕ) (x y : V) : ℕ := 1 - mult (G := G) x D y

lemma far_symm (D : ℕ) (x y : V) : far G D x y = far G D y x := by
  unfold far; rw [mult_symm]

lemma far_le_one (D : ℕ) (x y : V) : far G D x y ≤ 1 := Nat.sub_le _ _

lemma mult_self_pos (D : ℕ) (x : V) : 1 ≤ mult (G := G) x D x :=
  card_pos.mpr ⟨[x], mem_filter.mpr ⟨mem_nbwLE (mem_nbw_zero.mpr rfl) (Nat.zero_le D), rfl⟩⟩

lemma far_self (D : ℕ) (x : V) : far G D x x = 0 := by
  have := mult_self_pos (G := G) D x
  unfold far; omega

/-- A walk of length `i ≤ D` from `x` to `y` shows that they are not far. -/
lemma walkNum_mul_far {D i : ℕ} (hi : i ≤ D) (x y : V) : walkNum G i x y * far G D x y = 0 := by
  rcases Nat.eq_zero_or_pos (walkNum G i x y) with h | h
  · rw [h, zero_mul]
  · have : 1 ≤ mult (G := G) x D y := by
      rw [mult_eq_sum_walkNum]
      exact h.trans_le (single_le_sum (f := fun i => walkNum G i x y) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega)))
    have : far G D x y = 0 := by unfold far; omega
    rw [this, mul_zero]

/-- A connected `d`-regular graph of girth at least `2D + 1` with `M(d, D) + e` vertices. -/
structure Excess (G : SimpleGraph V) [DecidableRel G.Adj] (d D e : ℕ) : Prop where
  conn : G.Connected
  regular : G.IsRegularOfDegree d
  girth : ((2 * D : ℕ) : ℕ∞) < G.egirth
  card : Fintype.card V = moore d D + e

namespace Excess

variable {d D e : ℕ} (h : Excess G d D e)
include h

lemma mult_add_far (x y : V) : mult (G := G) x D y + far G D x y = 1 := by
  have := mult_le_one h.girth x y
  unfold far; omega

/-- **The row sums of `far` are `e`.** -/
theorem sum_far (x : V) : ∑ y, far G D x y = e := by
  have h1 : ∑ y, (mult (G := G) x D y + far G D x y) = Fintype.card V := by
    rw [sum_congr rfl fun y _ => h.mult_add_far x y, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [sum_add_distrib, sum_mult, card_nbwLE h.regular, h.card] at h1
  omega

end Excess

/-! ### From cages to `Excess` -/

/-- The ends of the walks of length at most `D` from `x`. -/
noncomputable def ends (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (D : ℕ) : Finset V :=
  (nbwLE G x D).image fun l => l.headD x

lemma card_ends {d D : ℕ} (hreg : G.IsRegularOfDegree d) (hg : ((2 * D : ℕ) : ℕ∞) < G.egirth)
    (x : V) : #(ends G x D) = moore d D := by
  rw [ends, card_image_of_injOn, card_nbwLE hreg]
  exact fun a ha b hb e => nbwLE_unique hg ha hb e

lemma reachable_of_mem_ends {D : ℕ} (hg : ((2 * D : ℕ) : ℕ∞) < G.egirth) {x y : V}
    (hy : y ∈ ends G x D) : G.Reachable y x := by
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
  obtain ⟨j, hj, m⟩ := mem_biUnion.mp hl
  rw [mem_range] at hj
  obtain ⟨w, p, e, -⟩ := exists_path m
    (lt_of_le_of_lt (by exact_mod_cast (by omega : j ≤ 2 * D)) hg)
  exact e ▸ p.reachable

/-- **All excesses below `t` excluded: `n(d, 2D+1) ≥ M(d, D) + t`.** -/
theorem lower_of_no_excess (d D t N : ℕ) (ht : t ≤ moore d D) (hN : N = moore d D + t)
    (h : ∀ e < t, ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], Excess G d D e → False) :
    Cage.LowerBound d (2 * D + 1) N := by
  intro m hm G ⟨hdeg, hgirth⟩
  classical
  have hreg : G.IsRegularOfDegree d := fun v => by
    rw [← ncard_neighborSet_eq_degree]; exact hdeg v
  have hg : ((2 * D : ℕ) : ℕ∞) < G.egirth := by
    rw [hgirth]; exact_mod_cast Nat.lt_succ_self (2 * D)
  obtain ⟨v⟩ : Nonempty (Fin m) := by
    by_contra c
    have : G.IsAcyclic := fun v => (c ⟨v⟩).elim
    rw [← egirth_eq_top] at this
    rw [this] at hgirth
    exact ENat.top_ne_natCast _ (by rw [hgirth])
  have hM : moore d D ≤ m := by
    have := card_le_univ (ends G v D)
    rwa [card_ends hreg hg, Fintype.card_fin] at this
  refine h (m - moore d D) (by omega) m G ⟨?_, hreg, hg, by rw [Fintype.card_fin]; omega⟩
  have : Nonempty (Fin m) := ⟨v⟩
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  have disj : Disjoint (ends G x D) (ends G y D) := by
    rw [Finset.disjoint_left]
    exact fun z hx hy =>
      hxy ((reachable_of_mem_ends hg hx).symm.trans (reachable_of_mem_ends hg hy))
  have := card_le_univ (ends G x D ∪ ends G y D)
  rw [card_union_of_disjoint disj, card_ends hreg hg, card_ends hreg hg, Fintype.card_fin] at this
  omega

/-- For odd `d` and `D ≥ 1` only the even excesses matter. -/
theorem lower_of_no_excess_odd (d D t N : ℕ) (hodd : Odd d) (hD : 1 ≤ D) (ht : t ≤ moore d D)
    (hN : N = moore d D + t)
    (h : ∀ e < t, Even e → ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      Excess G d D e → False) : Cage.LowerBound d (2 * D + 1) N := by
  refine lower_of_no_excess d D t N ht hN fun e he m G _ hG => ?_
  rcases Nat.even_or_odd e with even | odd
  · exact h e he even m G hG
  · have hm : Even (Fintype.card (Fin m)) := even_card_of_odd_regular hG.regular hodd
    rw [hG.card, Nat.even_add] at hm
    exact Nat.not_even_iff_odd.mpr odd (hm.mp (even_moore hodd hD))

/-! ### The Moore order, from a degree-diameter bound -/

/-- A graph with `Excess G d D 0` (a Moore graph) has diameter at most `D`. -/
theorem Excess.hasDegreeDiameter {d D : ℕ} (h : Excess G d D 0) :
    DegreeDiameter.HasDegreeDiameter G d D := by
  refine ⟨fun v => ((ncard_neighborSet_eq_degree v).trans (h.regular.degree_eq v)).le,
    fun x y => ?_⟩
  have h0 : far G D y x = 0 := sum_eq_zero_iff.mp (h.sum_far y) x (mem_univ x)
  have h1 := h.mult_add_far y x
  have hpos : 0 < mult (G := G) y D x := by omega
  obtain ⟨l, hl⟩ := card_pos.mp hpos
  obtain ⟨hl, e⟩ := mem_filter.mp hl
  obtain ⟨j, hj, m⟩ := mem_biUnion.mp hl
  rw [mem_range] at hj
  obtain ⟨w, p, ew, -, -, len⟩ := exists_path m
    (lt_of_le_of_lt (by exact_mod_cast (by omega : j ≤ 2 * D)) h.girth)
  rw [e] at ew
  subst ew
  exact ⟨p, by omega⟩

/-- **All excesses `1 ≤ e < t` excluded, and no Moore graph: `n(d, 2D+1) ≥ M(d, D) + t`.** The
Moore order is excluded by any degree-diameter upper bound `u < M(d, D)`. -/
theorem lower_of_no_excess_pos (d D t N u : ℕ) (ht : t ≤ moore d D) (hN : N = moore d D + t)
    (upper : DegreeDiameter.UpperBound d D u) (hu : u < moore d D)
    (h : ∀ e < t, 0 < e → ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      Excess G d D e → False) : Cage.LowerBound d (2 * D + 1) N := by
  refine lower_of_no_excess d D t N ht hN fun e he m G _ hG => ?_
  rcases Nat.eq_zero_or_pos e with rfl | epos
  · have h1 := upper m G hG.hasDegreeDiameter
    have h2 := hG.card
    rw [Fintype.card_fin] at h2
    omega
  · exact h e he epos m G hG

/-- The same for odd `d`: only the even excesses matter. -/
theorem lower_of_no_excess_odd_pos (d D t N u : ℕ) (hodd : Odd d) (hD : 1 ≤ D)
    (ht : t ≤ moore d D) (hN : N = moore d D + t)
    (upper : DegreeDiameter.UpperBound d D u) (hu : u < moore d D)
    (h : ∀ e < t, 0 < e → Even e → ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      Excess G d D e → False) : Cage.LowerBound d (2 * D + 1) N := by
  refine lower_of_no_excess_odd d D t N hodd hD ht hN fun e he even m G _ hG => ?_
  rcases Nat.eq_zero_or_pos e with rfl | epos
  · have h1 := upper m G hG.hasDegreeDiameter
    have h2 := hG.card
    rw [Fintype.card_fin] at h2
    omega
  · exact h e he epos even m G hG

end LeapsInBounds.Proofs.CageWindow
