module

public import LeapsInBounds.Proofs.CubicRegDPlan
public import LeapsInBounds.Proofs.CubicRefute42
public import LeapsInBounds.Proofs.CubicRefute40
public import LeapsInBounds.Proofs.CubicRefute40b
public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.DegreeDiameterCubicReduce
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# `N(3, 4) ≤ 38`

A graph of maximum degree `3` and diameter at most `4` has at most `38` vertices (Buset 2000; the proof here is a different one).
The Moore bound is `46`, and a cubic graph has an even number of vertices, so the orders `40, 42, 44, 46` have to be excluded.

Let `g` be the girth. What lies within distance `4` of a vertex of a cycle of length `g` is the image of a fixed pattern, the
region (`CubicRegDMap`), with `K_g = 32, 36, 40, 42, 44, 45, 46` nodes for `g = 3, …, 9`; so the graph has at most `K_g` vertices
(`card_le_K`). For the ten pairs `(n, g)` with `n ≤ K_g` that are left, the clause families that hold in every such graph
(`CubicRegDDefs`, proved in `CubicRegDVal`) are refuted in `CubicRefute42`, `CubicRefute40`, `CubicRefute40b`.
* `card_of_girth9`: girth at least `9` means `46` vertices; `not_girth10`: girth `10` is impossible.
* `upper_3_4`: the bound; at most `31` vertices if some degree is at most `2`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicRegD

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles
  LeapsInBounds.Proofs.DegreeDiameterCubicReduce

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Girth at least `9` and diameter at most `4`: the Moore bound is attained. -/
theorem card_of_girth9 {n : ℕ} (h : Geo G n 9 4) (hne : Nonempty V) : n = 46 := by
  obtain ⟨x⟩ := hne
  have hup : ∀ w, 1 ≤ G.dist x w → up G x w = 1 := by
    intro w hw
    have hwx : w ≠ x := by rintro rfl; rw [dist_self] at hw; omega
    refine le_antisymm ?_ (one_le_up h.conn hwx)
    unfold up
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter, mem_neighborFinset] at ha hb
    by_contra hab
    have := h.n3 x w a b ha.1 hb.1 hab ha.2 hb.2
    have := h.diam x w
    omega
  have hF : ∀ i, 1 ≤ i → CubicLayers.F (G := G) x i = 0 := by
    intro i hi
    refine sum_eq_zero fun w hw => ?_
    rw [mem_layer] at hw
    rw [hup w (by omega)]; norm_num
  have hS : ∀ i ≤ 3, CubicLayers.S (G := G) x i = 0 := by
    intro i hi
    refine sum_eq_zero fun w hw => ?_
    rw [mem_layer] at hw
    have : side G x w = 0 := by
      unfold side
      rw [card_eq_zero, filter_eq_empty_iff]
      intro u hu e
      rw [mem_neighborFinset] at hu
      have := h.nf x w u hu e.symm
      omega
    rw [this]; rfl
  have hg : ∀ j < 3, CubicLayers.g (G := G) x (j + 1) = 0 := by
    intro j hj
    unfold CubicLayers.g
    rw [hF _ (by omega), hF _ (by omega), hS _ (by omega)]; rfl
  have := defect_identity h.conn h.cubic x 4 (h.diam x)
  rw [sum_range_succ, sum_eq_zero (fun j hj => by rw [hg j (mem_range.mp hj), zero_mul]), h.card] at this
  norm_num at this
  exact_mod_cast this

/-- Girth at least `10` and diameter at most `4` are impossible for more than `22` vertices: a vertex at
distance `4` from `x` would have only one neighbour. -/
theorem not_girth10 {n : ℕ} (h : Geo G n 10 4) (hn : 22 < n) : False := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
  obtain ⟨x⟩ := hne
  obtain ⟨w, hw⟩ : ∃ w, G.dist x w = 4 := by
    by_contra hno
    push Not at hno
    have h1 := h.ball_le x 3
    rw [filter_true_of_mem (fun v _ => by have := h.diam x v; have := hno v; omega), card_univ, h.card] at h1
    omega
  have hup : up G x w ≤ 1 := by
    unfold up
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter, mem_neighborFinset] at ha hb
    by_contra hab
    have := h.n3 x w a b ha.1 hb.1 hab ha.2 hb.2
    omega
  have hside : side G x w = 0 := by
    unfold side
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu e
    rw [mem_neighborFinset] at hu
    have := h.nf x w u hu e.symm
    omega
  have hdown : down G x w = 0 := by
    unfold down
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u _ e
    have := h.diam x u
    omega
  have := up_add_side_add_down (G := G) x w
  rw [h.cubic w] at this
  omega

/-- With a cycle of length `g` and girth `g`: at most as many vertices as inner nodes. -/
theorem card_le_K {T : RegT} (hT : T.ok = true) (hg : 3 ≤ T.g) {n : ℕ} (geo : Geo G n T.g T.d)
    {c : ZMod T.g → V} (hc : IsCycleMap G T.g c) : n ≤ T.K := by
  obtain ⟨y, lab⟩ := exists_lab geo.cubic hg hc
  obtain ⟨Φ, m, -⟩ := exists_rmap hT geo.cubic hg lab.cyc
    (fun k => ⟨lab.adj k, lab.ne1 k, lab.ne2 k⟩) (fun _ : V => (0 : ℕ))
  have hs : (univ : Finset V) ⊆ (range T.K).image Φ := fun v _ => by
    obtain ⟨x, hx, rfl⟩ := m.onto hT geo v
    exact mem_image.mpr ⟨x, mem_range.mpr hx, rfl⟩
  have := (card_le_card hs).trans card_image_le
  rwa [card_univ, geo.card, card_range] at this

/-- A refutation excludes the shortest cycles. -/
theorem no_cycle {T : RegT} (hT : T.ok = true) (hC : T.ckCand = true) (hg : 3 ≤ T.g) {n : ℕ} (geo : Geo G n T.g T.d)
    (h : Ref T n [] [] []) (c : ZMod T.g → V) : ¬ IsCycleMap G T.g c :=
  no_girth hT hC hg geo [] [] ⟨[], rfl, h⟩ (by simp) c

/-- **No connected cubic graph on `40`, `42`, `44` or `46` vertices has diameter at most `4`.** -/
theorem excl {n : ℕ} (h40 : 40 ≤ n) (h46 : n ≤ 46) (hev : Even n) (hc : G.Connected) (hcub : IsCubic G)
    (hd : ∀ x w, G.dist x w ≤ 4) (hn : Fintype.card V = n) : False := by
  classical
  have geo : ∀ g, (∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c) → Geo G n g 4 :=
    fun g hg => hn ▸ geo_of_girth hc hcub hd hg
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn4 : n = 40 ∨ n = 42 ∨ n = 44 ∨ n = 46 := by obtain ⟨a, rfl⟩ := hev; omega
  -- the girth is at least `g` for `g = 3, …, 9`
  have step : ∀ g, 3 ≤ g → g ≤ 9 → ∀ m, 3 ≤ m → m < g → ∀ c : ZMod m → V, ¬ IsCycleMap G m c := by
    intro g h3
    induction g, h3 using Nat.le_induction with
    | base => intro _ m h1 h2; omega
    | succ g h3 ih =>
      intro h9 m hm1 hm2
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | rfl
      · exact ih' m hm1 hlt
      have hG := geo m ih'
      intro c hcyc
      obtain rfl | rfl | rfl | rfl | rfl | rfl : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      · have := card_le_K (T := R4_3) R4_3_ok (by decide) hG hcyc
        have : R4_3.K = 32 := rfl
        omega
      · have := card_le_K (T := R4_4) R4_4_ok (by decide) hG hcyc
        have : R4_4.K = 36 := rfl
        omega
      · have := card_le_K (T := R4_5) R4_5_ok (by decide) hG hcyc
        have : R4_5.K = 40 := rfl
        obtain rfl : n = 40 := by omega
        exact no_cycle (T := R4_5) R4_5_ok R4_5_cand (by decide) hG ref40_5 c hcyc
      · have := card_le_K (T := R4_6) R4_6_ok (by decide) hG hcyc
        have : R4_6.K = 42 := rfl
        obtain rfl | rfl : n = 40 ∨ n = 42 := by omega
        · exact no_cycle (T := R4_6) R4_6_ok R4_6_cand (by decide) hG ref40_6 c hcyc
        · exact no_cycle (T := R4_6) R4_6_ok R4_6_cand (by decide) hG ref42_6 c hcyc
      · have := card_le_K (T := R4_7) R4_7_ok (by decide) hG hcyc
        have : R4_7.K = 44 := rfl
        obtain rfl | rfl | rfl : n = 40 ∨ n = 42 ∨ n = 44 := by omega
        · exact no_cycle (T := R4_7) R4_7_ok R4_7_cand (by decide) hG ref40_7 c hcyc
        · exact no_cycle (T := R4_7) R4_7_ok R4_7_cand (by decide) hG ref42_7 c hcyc
        · exact no_cycle (T := R4_7) R4_7_ok R4_7_cand (by decide) hG ref44_7 c hcyc
      · have := card_le_K (T := R4_8) R4_8_ok (by decide) hG hcyc
        have : R4_8.K = 45 := rfl
        obtain rfl | rfl | rfl : n = 40 ∨ n = 42 ∨ n = 44 := by omega
        · exact no_cycle (T := R4_8) R4_8_ok R4_8_cand (by decide) hG ref40_8 c hcyc
        · exact no_cycle (T := R4_8) R4_8_ok R4_8_cand (by decide) hG ref42_8 c hcyc
        · exact no_cycle (T := R4_8) R4_8_ok R4_8_cand (by decide) hG ref44_8 c hcyc
  have h9 := step 9 (by norm_num) le_rfl
  have hG := geo 9 h9
  obtain rfl := card_of_girth9 hG hne
  refine not_girth10 (geo 10 fun m h3 hm c hcyc => ?_) (by omega)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
  · exact h9 m h3 hlt c hcyc
  · exact no_cycle (T := R4_9) R4_9_ok R4_9_cand (by decide) hG ref46_9 c hcyc

end graph

/-- **`N(3, 4) ≤ 38`**: the Moore bound, the parity of a cubic graph, `excl`, and at most `31` vertices if some degree is
at most `2`. -/
theorem upper_3_4 : DegreeDiameter.UpperBound 3 4 38 := by
  intro m G hG
  classical
  have hM := DegreeDiameterMoore.upper 3 4 m G hG
  have hM' : m ≤ 46 := hM.trans (by decide)
  obtain ⟨hdeg0, hdiam0⟩ := id hG
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hdeg (w : Fin m) : G.degree w ≤ 3 := (hnc w).symm.le.trans (hdeg0 w)
  by_contra hlt
  push Not at hlt
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  by_cases hreg : ∀ v, G.degree v = 3
  · have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hev : Even m := by rw [Nat.even_iff]; omega
    exact excl (G := G) (by obtain ⟨a, rfl⟩ := hev; omega) hM' hev
      ⟨fun u v => (hdiam0 u v).choose.reachable⟩ hreg
      (fun x w => by obtain ⟨p, hp⟩ := hdiam0 x w; exact (dist_le p).trans hp) (Fintype.card_fin m)
  · push Not at hreg
    obtain ⟨v, hv⟩ := hreg
    have hv2 : G.degree v ≤ 2 := by have := hdeg v; omega
    have huniv : DegreeDiameterMoore.ball G v 4 = univ := by
      ext w
      simp only [mem_univ, iff_true, DegreeDiameterMoore.mem_ball]
      exact hdiam0 w v
    have := card_ball_le_of_degree_le_two hdeg v hv2 4
    rw [huniv, card_univ, Fintype.card_fin] at this
    norm_num at this
    omega

end LeapsInBounds.Proofs.CubicRegD
