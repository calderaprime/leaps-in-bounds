module

public import LeapsInBounds.Proofs.RegQCases
public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.RegQRefute51
public import LeapsInBounds.Proofs.RegQRefute50
public import LeapsInBounds.Proofs.RegQRefute49
public import LeapsInBounds.Proofs.RegQRefute48
public import LeapsInBounds.Proofs.RegQRefute48b
public import LeapsInBounds.Proofs.RegQRefute48c
public import LeapsInBounds.Proofs.RegQRefute48d
import Mathlib.Tactic

/-!
# Upper bounds for `N(4, 3)`

The Moore bound is `53`; the largest known graph of degree `4` and diameter `3` has `41` vertices.

Let `G` be a connected `4`-regular graph of diameter at most `3` on `n > 45` vertices and `g` its girth. What lies within distance `3` of a
vertex of a cycle of length `g` is the image of a fixed pattern, the region (`RegQMap`), with `K_g = 45, 48, 51, 52, 53` nodes for
`g = 3, …, 7`; so `n ≤ K_g` (`card_le_K`). `Refs n` collects the refutations of the clause families (`RegQDefs`, proved for every graph in
`RegQVal`) for the girths that are left, split into cases by the way in which two shortest cycles meet (`RegQCases`).
* `card_of_girth7`: girth at least `7` means `53` vertices; `not_girth8`: girth `8` is impossible.
* `Refs.excl`: with these refutations there is no such graph on `n` vertices.
* `upper_of`: the bound; a graph with a vertex of degree at most `3` has at most `40` vertices.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.RegQ

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Girth at least `7` and diameter at most `3`: the Moore bound is attained. -/
theorem card_of_girth7 {n : ℕ} (h : Geo G n 7 4 3) (hne : Nonempty V) : n = 53 := by
  obtain ⟨s⟩ := hne
  have h0 : ∀ f, 1 ≤ f → f ≤ 2 → exc G s f = 0 := by
    intro f hf hf2
    refine sum_eq_zero fun x hx => ?_
    have hd := (mem_filter.mp hx).2
    have hd3 := h.diam s x
    have : nIn G s f x ≤ 1 := by
      unfold nIn
      refine card_le_one.mpr fun a ha b hb => ?_
      rw [mem_filter, mem_neighborFinset] at ha hb
      by_contra hab
      have hs : ∀ w, G.Adj x w → G.dist s w ≤ f → G.dist s w + 1 = G.dist s x := by
        intro w hw hwf
        have h1 := h.tri s hw
        have h2 := h.nf s x w hw
        rcases h1 with h1 | h1 | h1
        · have := h2 h1; omega
        · omega
        · omega
      have := h.n3 s x a b ha.1 hb.1 hab (hs a ha.1 ha.2) (hs b hb.1 hb.2)
      omega
    omega
  have h1 := h.excess s 2
  have h2 := card_eq_sum_layers (G := G) s 3 (h.diam s)
  rw [h.card] at h2
  rw [show 2 + 2 = 3 + 1 by rfl, ← h2, sum_eq_zero (fun f hf => by
    rw [mem_Ico] at hf; rw [h0 f hf.1 (by omega)]; simp)] at h1
  norm_num [sum_range_succ] at h1
  exact_mod_cast h1

/-- Girth at least `8` and diameter at most `3` are impossible for more than `17` vertices: a vertex at distance `3` from
`s` would have only one neighbour. -/
theorem not_girth8 {n : ℕ} (h : Geo G n 8 4 3) (hn : 17 < n) : False := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
  obtain ⟨s⟩ := hne
  obtain ⟨w, hw⟩ : ∃ w, G.dist s w = 3 := by
    by_contra hno
    push Not at hno
    have h1 := h.ball_le s 2
    rw [filter_true_of_mem (fun v _ => by have := h.diam s v; have := hno v; omega), card_univ, h.card] at h1
    norm_num [sum_range_succ] at h1
    omega
  have hup := h.up_eq_one s w (by omega) (by omega)
  have hside : side G s w = 0 := by
    unfold side
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu e
    rw [mem_neighborFinset] at hu
    have := h.nf s w u hu e.symm
    omega
  have hdown : down G s w = 0 := by
    unfold down
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u _ e
    have := h.diam s u
    omega
  have := up_add_side_add_down (G := G) s w
  rw [h.reg w] at this
  omega

/-- The refutations for `n` vertices. -/
structure Refs (n : ℕ) : Prop where
  g4 : n ≤ 48 → Ref Q4 n [0, 1, 5, 2] [] [] 0 0 false
  g5 : n ≤ 51 → Ref Q5_2 n [0, 1, 5, 8, 2] [pv Q5_2 0 0 2 0 1] [] 0 0 false ∧
    Ref Q5_1 n [0, 1, 5, 8, 2] [pv Q5_1 0 0 1 0 2] [] 3 2 true ∧ Refs5c n
  g6 : n ≤ 52 → Ref Q6_3 n [0, 1, 5, 17, 8, 2] [pv Q6_3 0 0 3 0 1] [] 0 0 false ∧
    Ref Q6_2 n [0, 1, 5, 17, 8, 2] [pv Q6_2 0 0 2 0 2] [] 3 2 false ∧ Ref Q6 n [0, 1, 5, 17, 8, 2] [] (pvs Q6 2 2) 3 2 false
  g7 : 53 ≤ n → Ref Q7 n [0, 1, 5, 17, 20, 8, 2] [] [] 0 0 false

/-- **No connected 4-regular graph on `n > 45` vertices has diameter at most `3`**, given the refutations. -/
theorem Refs.excl {n : ℕ} (P : Refs n) (h45 : 45 < n) (hc : G.Connected) (hr : ∀ v, G.degree v = 4)
    (hd : ∀ x w, G.dist x w ≤ 3) (hn : Fintype.card V = n) : False := by
  classical
  have geo : ∀ g, (∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c) → Geo G n g 4 3 :=
    fun g hg => hn ▸ geo_of_girth hc hr hd hg
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- the girth is at least `g` for `g = 3, …, 7`
  have step : ∀ g, 3 ≤ g → g ≤ 7 → ∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c := by
    intro g h3
    induction g, h3 using Nat.le_induction with
    | base => intro _ m h1 h2; omega
    | succ g h3 ih =>
      intro h7 m hm1 hm2
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | rfl
      · exact ih' m hm1 hlt
      have hG := geo m ih'
      intro c hcyc
      obtain rfl | rfl | rfl | rfl : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      · have := card_le_K (T := Q3) Q3_ok (by decide) hG hcyc
        have : Q3.K = 45 := rfl
        omega
      · exact no_cycle (T := Q4) Q4_ok (by decide) hG (by decide +kernel) (P.g4 (card_le_K (T := Q4) Q4_ok (by decide) hG hcyc)) c hcyc
      · obtain ⟨r3, r2, r1⟩ := P.g5 (card_le_K (T := Q5) Q5_ok (by decide) hG hcyc)
        exact no_cycle5 hG r3 r2 r1 c hcyc
      · obtain ⟨r3, r2, r1⟩ := P.g6 (card_le_K (T := Q6) Q6_ok (by decide) hG hcyc)
        exact no_cycle6 hG r3 r2 r1 c hcyc
  have h7 := step 7 (by norm_num) le_rfl
  have hG := geo 7 h7
  have h53 := card_of_girth7 hG hne
  refine not_girth8 (geo 8 fun m h3 hm c hcyc => ?_) (by omega)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
  · exact h7 m h3 hlt c hcyc
  · exact no_cycle (T := Q7) Q7_ok (by decide) hG (by decide +kernel) (P.g7 h53.ge) c hcyc

/-- Around a vertex of degree less than the maximum `d`, the ball of radius `t` has at most `1 + (d - 1) + … + (d - 1) ^ t` vertices. -/
lemma card_ball_le_of_degree_lt {d : ℕ} (hdeg : ∀ w, G.degree w ≤ d) (v : V) (hv : G.degree v ≤ d - 1) (t : ℕ) :
    #(DegreeDiameterMoore.ball G v t) ≤ ∑ j ∈ range (t + 1), (d - 1) ^ j := by
  have hlayer : ∀ j, #(DegreeDiameterMoore.ball G v (j + 1) \ DegreeDiameterMoore.ball G v j) ≤ (d - 1) ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      have := card_le_card (DegreeDiameterMoore.layer_one_subset (G := G) v)
      rw [card_neighborFinset_eq_degree] at this
      simpa using this.trans hv
    | succ j ih =>
      refine (DegreeDiameterMoore.card_layer_succ hdeg v j).trans ?_
      rw [pow_succ (d - 1) (j + 1), mul_comm]
      exact Nat.mul_le_mul_right _ ih
  induction t with
  | zero => simpa using DegreeDiameterMoore.card_ball_zero (G := G) v
  | succ t ih =>
    have h1 := card_sdiff_add_card_inter (DegreeDiameterMoore.ball G v (t + 1)) (DegreeDiameterMoore.ball G v t)
    rw [inter_eq_right.mpr (DegreeDiameterMoore.ball_mono (Nat.le_succ t))] at h1
    have := hlayer t
    rw [sum_range_succ]
    omega

end graph

/-- **`N(4, 3) ≤ b`** for `b ≥ 45`, given the refutations for all orders from `b + 1` to the Moore bound `53`. -/
theorem upper_of {b : ℕ} (hb : 45 ≤ b) (P : ∀ n, b < n → n ≤ 53 → Refs n) : DegreeDiameter.UpperBound 4 3 b := by
  intro m G hG
  classical
  have hM := DegreeDiameterMoore.upper 4 3 m G hG
  have hM' : m ≤ 53 := hM.trans (by decide)
  obtain ⟨hdeg0, hdiam0⟩ := id hG
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hdeg (w : Fin m) : G.degree w ≤ 4 := (hnc w).symm.le.trans (hdeg0 w)
  by_contra hlt
  push Not at hlt
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  by_cases hreg : ∀ v, G.degree v = 4
  · exact (P m hlt hM').excl (G := G) (by omega) ⟨fun u v => (hdiam0 u v).choose.reachable⟩ hreg
      (fun x w => by obtain ⟨p, hp⟩ := hdiam0 x w; exact (dist_le p).trans hp) (Fintype.card_fin m)
  · push Not at hreg
    obtain ⟨v, hv⟩ := hreg
    have hv2 : G.degree v ≤ 4 - 1 := by have := hdeg v; omega
    have huniv : DegreeDiameterMoore.ball G v 3 = univ := by
      ext w
      simp only [mem_univ, iff_true, DegreeDiameterMoore.mem_ball]
      exact hdiam0 w v
    have := card_ball_le_of_degree_lt hdeg v hv2 3
    rw [huniv, card_univ, Fintype.card_fin] at this
    norm_num [sum_range_succ] at this
    omega

theorem refs53 : Refs 53 := ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num),
  fun h => absurd h (by norm_num), fun _ => ref53_7⟩

theorem refs52 : Refs 52 := ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num),
  fun _ => ⟨ref52_63, ref52_62, ref52_61⟩, fun h => absurd h (by norm_num)⟩

theorem refs51 : Refs 51 := ⟨fun h => absurd h (by norm_num), fun _ => ⟨ref51_5a, ref51_5b, .inl ref51_5c⟩,
  fun _ => ⟨ref51_63, ref51_62, ref51_61⟩, fun h => absurd h (by norm_num)⟩

theorem refs50 : Refs 50 := ⟨fun h => absurd h (by norm_num), fun _ => ⟨ref50_5a, ref50_5b, .inl ref50_5c⟩,
  fun _ => ⟨ref50_63, ref50_62, ref50_61⟩, fun h => absurd h (by norm_num)⟩

theorem refs49 : Refs 49 := ⟨fun h => absurd h (by norm_num), fun _ => ⟨ref49_5a, ref49_5b, .inl ref49_5c⟩,
  fun _ => ⟨ref49_63, ref49_62, ref49_61⟩, fun h => absurd h (by norm_num)⟩

theorem refs48 : Refs 48 := ⟨fun _ => ref48_4, fun _ => ⟨ref48_5a, ref48_5b, .inr ⟨⟨ref48_5p, ref48_5q, ref48_5r⟩, ref48_5d, ref48_5e⟩⟩,
  fun _ => ⟨ref48_63, ref48_62, ref48_61⟩, fun h => absurd h (by norm_num)⟩

/-- **`N(4, 3) ≤ 47`.** -/
theorem upper_4_3 : DegreeDiameter.UpperBound 4 3 47 := by
  refine upper_of (by norm_num) fun n h1 h2 => ?_
  obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 := by omega
  · exact refs48
  · exact refs49
  · exact refs50
  · exact refs51
  · exact refs52
  · exact refs53

end LeapsInBounds.Proofs.RegQ
