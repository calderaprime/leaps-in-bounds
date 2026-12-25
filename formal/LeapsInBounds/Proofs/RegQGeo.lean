module

public import LeapsInBounds.Proofs.CubicRegD
public import LeapsInBounds.Proofs.DegreeDiameterMoore
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic

/-!
# The region of a short cycle in a regular graph, 1: distances, layers

`Geo G n g r D`: a connected `r`-regular graph on `n` vertices of diameter at most `D`, with the two distance facts that girth at
least `g` gives (`CubicRegD.facts_of_girth`).
* `Geo.nbp_ge`: a non-backtracking walk of length `d` from `s` to `v` gives `dist s v ≥ min d (g - d)`.
* `Geo.ball_le`: the size of a ball.
* `Geo.comm`: for `2 f < g`, `a` has as many neighbours within `f` of `b` as `b` has within `f` of `a`.
* `Geo.excess`: the weighted sum of the excesses `exc G s f` of the layers around `s` is the Moore bound minus `n`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.RegQ

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles
open LeapsInBounds.Proofs.CubicRegD (NBP facts_of_girth)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The facts used everywhere: `nf`, an edge inside layer `f` needs `2 f + 1 ≥ g`; `n3`, a second
predecessor in layer `f` needs `2 f ≥ g`. -/
structure Geo (G : SimpleGraph V) [DecidableRel G.Adj] (n g r D : ℕ) : Prop where
  conn : G.Connected
  reg : ∀ v, G.degree v = r
  diam : ∀ x w, G.dist x w ≤ D
  card : Fintype.card V = n
  nf : ∀ s a b, G.Adj a b → G.dist s a = G.dist s b → g ≤ 2 * G.dist s a + 1
  n3 : ∀ s a b b', G.Adj a b → G.Adj a b' → b ≠ b' → G.dist s b + 1 = G.dist s a →
    G.dist s b' + 1 = G.dist s a → g ≤ 2 * G.dist s a

/-- **`Geo` from the girth.** -/
theorem geo_of_girth {r D : ℕ} (hc : G.Connected) (hr : ∀ v, G.degree v = r) (hd : ∀ x w, G.dist x w ≤ D) {g : ℕ}
    (hg : ∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c) : Geo G (Fintype.card V) g r D :=
  ⟨hc, hr, hd, rfl, fun s a b hab he => (facts_of_girth hc hg _).1 s a b hab rfl he.symm,
    fun s a b b' hab hab' hne h1 h2 => (facts_of_girth hc hg _).2 s a b b' hab hab' hne h1 h2 rfl⟩

namespace Geo

variable {n g r D : ℕ} (h : Geo G n g r D)
include h

lemma eq_of_dist {s a : V} (hd : G.dist s a = 0) : a = s := by
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at hd
  rcases hd with hd | hd
  · exact hd.symm
  · exact absurd (h.conn.preconnected _ _) hd

lemma tri (s : V) {a b : V} (hab : G.Adj a b) : G.dist s a = G.dist s b ∨
    G.dist s a = G.dist s b + 1 ∨ G.dist s a + 1 = G.dist s b := by
  have := hab.diff_dist_adj (u := s)
  omega

lemma pred {s a : V} (hd : 1 ≤ G.dist s a) : ∃ b, G.Adj a b ∧ G.dist s b + 1 = G.dist s a := by
  have hne : a ≠ s := by rintro rfl; rw [dist_self] at hd; omega
  have hup := one_le_up h.conn hne
  unfold up at hup
  obtain ⟨u, hu⟩ := card_pos.mp hup
  rw [mem_filter, mem_neighborFinset] at hu
  exact ⟨u, hu⟩

/-! ### Non-backtracking walks -/

lemma nbp_adj {s u v : V} {d : ℕ} (hp : NBP G s u v d) : G.Adj v u := by
  cases hp with
  | one hv => exact hv.symm
  | step _ hw _ => exact hw.symm

/-- A non-backtracking walk of length at most `g / 2` is a shortest walk. -/
theorem nbp_dist {s u v : V} {d : ℕ} (hp : NBP G s u v d) :
    2 * d ≤ g → G.dist s v = d ∧ G.dist s u + 1 = d := by
  induction hp with
  | one hv => intro _; exact ⟨dist_eq_one_iff_adj.mpr hv, by rw [dist_self]⟩
  | @step u v w d hp hw hne ih =>
    intro hd
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨?_, by omega⟩
    rcases h.tri s hw with e | e | e
    · have := h.nf s v w hw e; omega
    · have := h.n3 s v w u hw (h.nbp_adj hp) hne e.symm (by omega); omega
    · omega

/-- **The lower bound given by the girth.** -/
theorem nbp_ge {s u v : V} {d : ℕ} (hp : NBP G s u v d) : min d (g - d) ≤ G.dist s v := by
  have key : g ≤ 2 * d → g ≤ G.dist s v + d := by
    induction hp with
    | one hv => intro h1; rw [dist_eq_one_iff_adj.mpr hv]; omega
    | @step u v w d hp hw hne ih =>
      intro hd
      rcases Nat.lt_or_ge (2 * d) g with h1 | h1
      · obtain ⟨h2, h3⟩ := h.nbp_dist hp h1.le
        rcases Nat.lt_or_ge g (2 * (d + 1)) with h4 | h4
        · rcases h.tri s hw with e | e | e
          · omega
          · have := h.n3 s v w u hw (h.nbp_adj hp) hne e.symm (by omega); omega
          · omega
        · have := (h.nbp_dist (hp.step hw hne) h4).1; omega
      · have := ih h1
        rcases h.tri s hw with e | e | e <;> omega
  rcases Nat.lt_or_ge (2 * d) g with h1 | h1
  · rw [(h.nbp_dist hp h1.le).1]; exact min_le_left _ _
  · have := key h1; omega

theorem nbp_le {s u v : V} {d : ℕ} (hp : NBP G s u v d) : G.dist s v ≤ d := by
  induction hp with
  | one hv => exact (dist_eq_one_iff_adj.mpr hv).le
  | @step u v w d hp hw hne ih => rcases h.tri s hw with e | e | e <;> omega

/-! ### Balls -/

/-- The size of a ball. -/
lemma ball_le (s : V) (t : ℕ) :
    #(univ.filter fun v => G.dist s v ≤ t) ≤ 1 + r * ∑ j ∈ range t, (r - 1) ^ j := by
  refine (card_le_card fun v hv => ?_).trans (DegreeDiameterMoore.card_ball_le (fun w => (h.reg w).le) s t)
  rw [mem_filter] at hv
  rw [DegreeDiameterMoore.mem_ball]
  obtain ⟨p, hp⟩ := (h.conn.preconnected v s).exists_walk_length_eq_dist
  exact ⟨p, by rw [hp, SimpleGraph.dist_comm]; exact hv.2⟩

end Geo

/-! ### The matrices "distance `i`" -/

/-- The matrix "distance `i`". -/
noncomputable def dM (G : SimpleGraph V) (i : ℕ) : Matrix V V ℤ := fun a b => if G.dist a b = i then 1 else 0

/-- Neighbours of `a` at distance `i` from `b`. -/
lemma adj_mul_dM (i : ℕ) (a b : V) :
    (G.adjMatrix ℤ * dM G i) a b = #((G.neighborFinset a).filter fun w => G.dist w b = i) := by
  rw [adjMatrix_mul_apply, card_filter]
  push_cast
  exact sum_congr rfl fun w _ => rfl

lemma dM_mul_adj (i : ℕ) (a b : V) :
    (dM G i * G.adjMatrix ℤ) a b = #((G.neighborFinset b).filter fun w => G.dist a w = i) := by
  rw [mul_adjMatrix_apply, card_filter]
  push_cast
  exact sum_congr rfl fun w _ => rfl

namespace Geo

variable {n g r D : ℕ} (h : Geo G n g r D)
include h

/-- The only predecessor. -/
lemma up_eq_one (b a : V) (h1 : 1 ≤ G.dist b a) (h2 : 2 * G.dist b a < g) : up G b a = 1 := by
  refine le_antisymm ?_ (one_le_up h.conn (by rintro rfl; rw [dist_self] at h1; omega))
  unfold up
  refine card_le_one.mpr fun u hu v hv => ?_
  rw [mem_filter, mem_neighborFinset] at hu hv
  by_contra huv
  have := h.n3 b a u v hu.1 hv.1 huv hu.2 hv.2; omega

/-- The neighbours of `a` in the layers around `b`. -/
lemma nbr_layer (a b : V) (i : ℕ) (hi : 2 * (i + 1) < g) :
    (#((G.neighborFinset a).filter fun w => G.dist w b = i) : ℤ) = (if G.dist a b = i + 1 then 1 else 0) +
      (if 1 ≤ i ∧ G.dist a b = i - 1 then (if i = 1 then (r : ℤ) else r - 1) else 0) := by
  have e : ((G.neighborFinset a).filter fun w => G.dist w b = i) = (G.neighborFinset a).filter fun w => G.dist b w = i :=
    filter_congr fun w _ => by rw [SimpleGraph.dist_comm]
  rw [e, SimpleGraph.dist_comm (u := a)]
  have h3 := up_add_side_add_down (G := G) b a
  rw [h.reg a] at h3
  rcases Nat.lt_trichotomy (G.dist b a) i with hlt | heq | hgt
  · rcases Nat.lt_or_ge (G.dist b a + 1) i with h1 | h1
    · rw [if_neg (by omega), if_neg (by omega), filter_eq_empty_iff.mpr]
      · rfl
      · intro w hw hd
        rw [mem_neighborFinset] at hw
        have := h.tri b hw; omega
    · have hdi : G.dist b a = i - 1 := by omega
      have hd : (G.neighborFinset a).filter (fun w => G.dist b w = i) =
          (G.neighborFinset a).filter fun w => G.dist b w = G.dist b a + 1 := by rw [show G.dist b a + 1 = i by omega]
      rw [if_neg (by omega), if_pos ⟨by omega, hdi⟩, hd]
      change ((down G b a : ℕ) : ℤ) = _
      have hs : side G b a = 0 := by
        unfold side
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w hw e
        rw [mem_neighborFinset] at hw
        have := h.nf b a w hw e.symm; omega
      by_cases hi1 : i = 1
      · have hab : a = b := h.eq_of_dist (by omega)
        subst hab
        rw [if_pos hi1]
        have := up_self (G := G) a
        omega
      · rw [if_neg hi1]
        have hu := h.up_eq_one b a (by omega) (by omega)
        omega
  · rw [if_neg (by omega), if_neg (by omega), filter_eq_empty_iff.mpr]
    · rfl
    · intro w hw e
      rw [mem_neighborFinset] at hw
      have := h.nf b a w hw (by omega); omega
  · rw [if_neg (show ¬ (1 ≤ i ∧ G.dist b a = i - 1) by omega), add_zero]
    rcases Nat.lt_or_ge (i + 1) (G.dist b a) with h1 | h1
    · rw [if_neg (by omega), filter_eq_empty_iff.mpr]
      · rfl
      · intro w hw e
        rw [mem_neighborFinset] at hw
        have := h.tri b hw; omega
    · have hdi : G.dist b a = i + 1 := by omega
      have hd : (G.neighborFinset a).filter (fun w => G.dist b w = i) =
          (G.neighborFinset a).filter fun w => G.dist b w + 1 = G.dist b a :=
        filter_congr fun w _ => by omega
      rw [if_pos hdi, hd]
      change ((up G b a : ℕ) : ℤ) = _
      rw [h.up_eq_one b a (by omega) (by omega)]; rfl

/-- `A · A_(i+1) = A_(i+2) + (r - 1) A_i`, with `r` for `i = 0`. -/
lemma adj_mul_dM_eq (i : ℕ) (hi : 2 * (i + 2) < g) :
    dM G (i + 2) = G.adjMatrix ℤ * dM G (i + 1) - (if i = 0 then (r : ℤ) else r - 1) • dM G i := by
  ext a b
  rw [Matrix.sub_apply, adj_mul_dM, h.nbr_layer a b (i + 1) hi, Matrix.smul_apply]
  simp only [dM, Nat.add_sub_cancel, show 1 ≤ i + 1 by omega, true_and, show (i + 1 = 1) = (i = 0) by simp, smul_eq_mul]
  split_ifs <;> simp

/-- Up to half the girth the distance matrices commute with the adjacency matrix. -/
lemma commute_dM : ∀ i, 2 * i < g → Commute (G.adjMatrix ℤ) (dM G i) := by
  have h0 : dM G 0 = 1 := by
    ext a b
    simp only [dM, Matrix.one_apply]
    refine if_congr ⟨fun hd => (h.eq_of_dist hd).symm, fun hd => by rw [hd, dist_self]⟩ rfl rfl
  have h1 : dM G 1 = G.adjMatrix ℤ := by
    ext a b
    simp only [dM, adjMatrix_apply]
    exact if_congr dist_eq_one_iff_adj rfl rfl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i with
    | 0 => rw [h0]; exact Commute.one_right _
    | 1 => rw [h1]
    | i + 2 =>
      rw [h.adj_mul_dM_eq i hi]
      exact ((Commute.refl _).mul_right (ih (i + 1) (by omega) (by omega))).sub_right
        ((ih i (by omega) (by omega)).smul_right _)

/-- **As many neighbours of `a` near `b` as neighbours of `b` near `a`.** -/
theorem comm (a b : V) (f : ℕ) (hf : 2 * f < g) :
    #((G.neighborFinset a).filter fun w => G.dist w b ≤ f) = #((G.neighborFinset b).filter fun w => G.dist a w ≤ f) := by
  have key : ∀ i, i ≤ f → #((G.neighborFinset a).filter fun w => G.dist w b = i) =
      #((G.neighborFinset b).filter fun w => G.dist a w = i) := by
    intro i hi
    have := congrFun (congrFun (h.commute_dM i (by omega)).eq a) b
    rw [adj_mul_dM, dM_mul_adj] at this
    exact_mod_cast this
  have sm : ∀ (s : Finset V) (d : V → ℕ), #(s.filter fun w => d w ≤ f) = ∑ i ∈ range (f + 1), #(s.filter fun w => d w = i) := by
    intro s d
    rw [card_eq_sum_card_fiberwise (f := d) (t := range (f + 1)) (fun w hw => by
      have := (mem_filter.mp hw).2
      exact mem_coe.mpr (mem_range.mpr (by omega)))]
    refine sum_congr rfl fun i hi => ?_
    rw [filter_filter]
    refine congrArg Finset.card (filter_congr fun w _ => ?_)
    have := mem_range.mp hi
    omega
  rw [sm, sm]
  exact sum_congr rfl fun i hi => key i (by have := mem_range.mp hi; omega)

end Geo

/-! ### The excess -/

/-- The number of neighbours of `x` within `f` of `s`. -/
noncomputable def nIn (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (f : ℕ) (x : V) : ℕ :=
  #((G.neighborFinset x).filter fun w => G.dist s w ≤ f)

/-- The excess of the layers from `f` on: `∑ (number of neighbours within f - 1)`. -/
noncomputable def exc (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (f : ℕ) : ℕ :=
  ∑ x ∈ univ.filter fun x => f ≤ G.dist s x, (nIn G s f x - 1)

namespace Geo

variable {n g r D : ℕ} (h : Geo G n g r D)
include h

/-- Counting the edges at a layer. -/
lemma exc_eq (s : V) {f : ℕ} (hf : 1 ≤ f) : (exc G s f : ℤ) + #(layer G s (f + 1)) = (r - 1) * #(layer G s f) := by
  have hpos : ∀ x, 1 ≤ G.dist s x → 1 ≤ up G s x := fun x hx =>
    one_le_up h.conn (by rintro rfl; rw [dist_self] at hx; omega)
  have a1 : ∀ x, G.dist s x = f → nIn G s f x = up G s x + side G s x := fun x hd => by
    unfold nIn up side
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun w _ h1 h2 => by omega), ← filter_or]
    refine congrArg Finset.card (filter_congr fun w hw => ?_)
    rw [mem_neighborFinset] at hw
    have := h.tri s hw
    omega
  have a2 : ∀ x, G.dist s x = f + 1 → nIn G s f x = up G s x := fun x hd => by
    unfold nIn up
    refine congrArg Finset.card (filter_congr fun w hw => ?_)
    rw [mem_neighborFinset] at hw
    have := h.tri s hw
    omega
  have a3 : ∀ x, f + 1 < G.dist s x → nIn G s f x = 0 := fun x hd => by
    unfold nIn
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw e
    rw [mem_neighborFinset] at hw
    have := h.tri s hw
    omega
  have hu : (univ.filter fun x => f ≤ G.dist s x) = (layer G s f ∪ layer G s (f + 1)) ∪
      univ.filter fun x => f + 1 < G.dist s x := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_union, mem_layer]; omega
  have d1 : Disjoint (layer G s f) (layer G s (f + 1)) := disjoint_left.mpr fun x h1 h2 => by
    rw [mem_layer] at h1 h2; omega
  have d2 : Disjoint (layer G s f ∪ layer G s (f + 1)) (univ.filter fun x => f + 1 < G.dist s x) :=
    disjoint_left.mpr fun x h1 h2 => by
      rw [mem_union, mem_layer, mem_layer] at h1; have := (mem_filter.mp h2).2; omega
  have e1 : ((∑ x ∈ layer G s f, (nIn G s f x - 1) : ℕ) : ℤ) =
      ∑ x ∈ layer G s f, (((up G s x + side G s x : ℕ) : ℤ) - 1) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_layer] at hx
    have := hpos x (by omega)
    rw [a1 x hx, Nat.cast_sub (by omega)]; rfl
  have e2 : ((∑ x ∈ layer G s (f + 1), (nIn G s f x - 1) : ℕ) : ℤ) = ∑ x ∈ layer G s (f + 1), ((up G s x : ℤ) - 1) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_layer] at hx
    rw [a2 x hx, Nat.cast_sub (hpos x (by omega))]; rfl
  have e3 : exc G s f = ∑ x ∈ layer G s f, (nIn G s f x - 1) + ∑ x ∈ layer G s (f + 1), (nIn G s f x - 1) := by
    unfold exc
    rw [hu, sum_union d2, sum_union d1, sum_eq_zero (s := univ.filter fun x => f + 1 < G.dist s x) (fun x hx => by
      rw [a3 x (mem_filter.mp hx).2]; rfl), add_zero]
  have e4 : ∑ x ∈ layer G s f, (((up G s x + side G s x : ℕ) : ℤ) + down G s x) = r * #(layer G s f) := by
    rw [sum_congr rfl (g := fun _ => (r : ℤ)) (fun x _ => by
      have := up_add_side_add_down (G := G) s x
      rw [h.reg x] at this
      exact_mod_cast this), sum_const, nsmul_eq_mul, mul_comm]
  have e5 : (∑ x ∈ layer G s f, (down G s x : ℤ)) = ∑ x ∈ layer G s (f + 1), (up G s x : ℤ) := by
    exact_mod_cast sum_down_eq_sum_up (G := G) s f
  rw [sum_add_distrib] at e4
  rw [e3, Nat.cast_add, e1, e2, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith

/-- The layers `0` and `1`. -/
lemma layer_zero_one (s : V) : #(layer G s 0) = 1 ∧ #(layer G s 1) = r := by
  constructor
  · rw [card_eq_one]
    refine ⟨s, ?_⟩
    ext v
    rw [mem_layer, mem_singleton]
    exact ⟨fun hd => h.eq_of_dist hd, fun e => by rw [e, dist_self]⟩
  · rw [← h.reg s, ← card_neighborFinset_eq_degree]
    refine congrArg Finset.card ?_
    ext v
    rw [mem_layer, mem_neighborFinset, dist_eq_one_iff_adj]

/-- **The weighted sum of the excesses.** -/
theorem excess (s : V) : ∀ k, ((∑ i ∈ range (k + 2), #(layer G s i) : ℕ) : ℤ) +
    ∑ f ∈ Ico 1 (k + 1), (∑ j ∈ range (k + 1 - f), ((r : ℤ) - 1) ^ j) * exc G s f =
      1 + r * ∑ j ∈ range (k + 1), ((r : ℤ) - 1) ^ j := by
  have hl : ∀ k, (#(layer G s (k + 1)) : ℤ) + ∑ f ∈ Ico 1 (k + 1), ((r : ℤ) - 1) ^ (k - f) * exc G s f =
      r * ((r : ℤ) - 1) ^ k := by
    intro k
    induction k with
    | zero => simp [(h.layer_zero_one s).2]
    | succ k ih =>
      have h1 := h.exc_eq s (show 1 ≤ k + 1 by omega)
      rw [sum_Ico_succ_top (by omega), Nat.sub_self, pow_zero, one_mul]
      have h2 : ∑ f ∈ Ico 1 (k + 1), ((r : ℤ) - 1) ^ (k + 1 - f) * exc G s f =
          (r - 1) * ∑ f ∈ Ico 1 (k + 1), ((r : ℤ) - 1) ^ (k - f) * exc G s f := by
        rw [mul_sum]
        refine sum_congr rfl fun f hf => ?_
        rw [mem_Ico] at hf
        rw [show k + 1 - f = (k - f) + 1 by omega, pow_succ]; ring
      rw [h2, pow_succ]
      linear_combination h1 + ((r : ℤ) - 1) * ih
  intro k
  induction k with
  | zero =>
    obtain ⟨h0, h1⟩ := h.layer_zero_one s
    simp [sum_range_succ, h0, h1]
  | succ k ih =>
    have h1 := hl (k + 1)
    have h2 : ∑ f ∈ Ico 1 (k + 1), (∑ j ∈ range (k + 1 + 1 - f), ((r : ℤ) - 1) ^ j) * exc G s f =
        ∑ f ∈ Ico 1 (k + 1), (∑ j ∈ range (k + 1 - f), ((r : ℤ) - 1) ^ j) * exc G s f +
          ∑ f ∈ Ico 1 (k + 1), ((r : ℤ) - 1) ^ (k + 1 - f) * exc G s f := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun f hf => ?_
      rw [mem_Ico] at hf
      rw [show k + 1 + 1 - f = (k + 1 - f) + 1 by omega, sum_range_succ]; ring
    have h3 : (∑ i ∈ range (k + 1 + 2), #(layer G s i)) = ∑ i ∈ range (k + 2), #(layer G s i) + #(layer G s (k + 1 + 1)) :=
      sum_range_succ _ _
    have h4 : ∑ f ∈ Ico 1 (k + 1 + 1), (∑ j ∈ range (k + 1 + 1 - f), ((r : ℤ) - 1) ^ j) * exc G s f =
        ∑ f ∈ Ico 1 (k + 1), (∑ j ∈ range (k + 1 + 1 - f), ((r : ℤ) - 1) ^ j) * exc G s f + exc G s (k + 1) := by
      rw [sum_Ico_succ_top (by omega), show k + 1 + 1 - (k + 1) = 1 by omega]; simp
    have h5 : ∑ f ∈ Ico 1 (k + 1 + 1), ((r : ℤ) - 1) ^ (k + 1 - f) * exc G s f =
        ∑ f ∈ Ico 1 (k + 1), ((r : ℤ) - 1) ^ (k + 1 - f) * exc G s f + exc G s (k + 1) := by
      rw [sum_Ico_succ_top (by omega), Nat.sub_self]; simp
    have h6 : ∑ j ∈ range (k + 1 + 1), ((r : ℤ) - 1) ^ j = ∑ j ∈ range (k + 1), ((r : ℤ) - 1) ^ j + ((r : ℤ) - 1) ^ (k + 1) :=
      sum_range_succ _ _
    rw [h3, h4, h2, h6, Nat.cast_add]
    rw [h5] at h1
    linear_combination ih + h1

end Geo

end LeapsInBounds.Proofs.RegQ
