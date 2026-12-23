module

public import LeapsInBounds.Proofs.RegularWindowTwoRows
import Mathlib.Tactic

/-!
# Regular graphs of defect at most `2d + 1`: the girth

`Reg.longPairs3`: in a connected `d`-regular graph (`d ≥ 3`) of diameter at most `k ≥ 4` with
`M(d, k) - e` vertices and `e ≤ 2d + 1`, `LongPairs G (2k - 3)` holds (girth at least `2k - 3`).

`mult x m y` counts the non-backtracking walks of length at most `m` from `x` to `y`.
* `mult_le_nbr`: `mult x m y ≤ mult x (m + 1) v` if `v ~ y` (`stepTo` is injective).
* `mult_le_two`: so `mult x (k - 1) y = s` costs `(s - 1)(d + 1)`, and `s ≤ 2`. This excludes
  triangles.
* `mult x (k - 2) y ≥ 2` costs the ball of radius `2` around `y`. This excludes first the
  `4`-cycles and then all shorter pairs of walks.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

/-! ### Walks to a neighbour -/

/-- `stepTo v` is injective on the walks that end at a neighbour of `v`. -/
lemma stepTo_inj {x v y : V} {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (e₁ : l₁.headD x = y) (e₂ : l₂.headD x = y)
    (e : stepTo v l₁ = stepTo v l₂) : l₁ = l₂ := by
  have c₁ : l₁ = y :: l₁.tail := by rw [← e₁]; exact eq_cons_of_mem h₁
  have c₂ : l₂ = y :: l₂.tail := by rw [← e₂]; exact eq_cons_of_mem h₂
  unfold stepTo at e
  split_ifs at e with a b b
  · rw [c₁, c₂, e]
  · rw [e, c₂] at c₁
    exact (no_back (c₁ ▸ h₁)).elim
  · rw [← e, c₁] at c₂
    exact (no_back (c₂ ▸ h₂)).elim
  · exact (List.cons.inj e).2

/-- A neighbour of `y` is reached at least as often as `y`, with one more step. -/
lemma mult_le_nbr (x : V) (m : ℕ) {y v : V} (hv : G.Adj y v) :
    mult (G := G) x m y ≤ mult (G := G) x (m + 1) v := by
  unfold mult
  refine card_le_card_of_injOn (stepTo v) (fun l hl => ?_) fun l₁ h₁ l₂ h₂ e => ?_
  · obtain ⟨hl, e⟩ := mem_filter.mp (mem_coe.mp hl)
    obtain ⟨j, hj, m1⟩ := mem_biUnion.mp hl
    rw [mem_range] at hj
    obtain ⟨a, i, hi, m2⟩ := stepTo_mem m1 (e ▸ hv)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_nbwLE m2 (by omega), a⟩)
  · obtain ⟨h₁, e₁⟩ := mem_filter.mp (mem_coe.mp h₁)
    obtain ⟨h₂, e₂⟩ := mem_filter.mp (mem_coe.mp h₂)
    obtain ⟨j₁, -, m₁⟩ := mem_biUnion.mp h₁
    obtain ⟨j₂, -, m₂⟩ := mem_biUnion.mp h₂
    exact stepTo_inj m₁ m₂ e₁ e₂ e

lemma mult_mono (x : V) {m m' : ℕ} (hm : m ≤ m') (y : V) :
    mult (G := G) x m y ≤ mult (G := G) x m' y := by
  rw [mult_eq_sum_walkNum, mult_eq_sum_walkNum]
  exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))

/-! ### The ball of radius `2` -/

/-- Without triangles, and with at most `t` common neighbours, the ball of radius `2` has at least
`1 + d + d (d - 1) / t` vertices. -/
lemma ball_two (hreg : G.IsRegularOfDegree d)
    (tri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj c a → False) (c : V) (t : ℕ)
    (ht : ∀ v, v ≠ c → #(G.neighborFinset c ∩ G.neighborFinset v) ≤ t) :
    ∃ W : Finset V, (∀ v ∈ W, v = c ∨ G.Adj c v ∨ ∃ w, G.Adj c w ∧ G.Adj w v) ∧
      (∀ v w, G.Adj c w → G.Adj w v → v ∈ W) ∧ d * (d - 1) + t * (1 + d) ≤ t * #W := by
  set N2 : Finset V := univ.filter fun v => v ≠ c ∧ ∃ w, G.Adj c w ∧ G.Adj w v with hN2
  have deg : ∀ v, #(G.neighborFinset v) = d := fun v => by
    rw [card_neighborFinset_eq_degree, hreg.degree_eq]
  refine ⟨insert c (G.neighborFinset c ∪ N2), ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact Or.inl rfl
    rcases mem_union.mp hv with hv | hv
    · exact Or.inr (Or.inl ((mem_neighborFinset _ _ _).mp hv))
    · exact Or.inr (Or.inr (mem_filter.mp hv).2.2)
  · intro v w h1 h2
    by_cases e : v = c
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, e, w, h1, h2⟩))
  · have key := card_mul_le_card_mul (s := G.neighborFinset c) (t := N2) (m := d - 1) (n := t)
      G.Adj (by
        intro a ha
        rw [mem_neighborFinset] at ha
        have : (G.neighborFinset a).erase c ⊆ N2.bipartiteAbove G.Adj a := by
          intro v hv
          rw [mem_erase, mem_neighborFinset] at hv
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hv.1, a, ha, hv.2⟩, hv.2⟩
        refine le_trans (le_of_eq ?_) (card_le_card this)
        rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr ha.symm), deg]) (by
        intro b hb
        refine le_trans (card_le_card ?_) (ht b (mem_filter.mp hb).2.1)
        intro a ha
        obtain ⟨h1, h2⟩ := mem_filter.mp ha
        exact mem_inter.mpr ⟨h1, (mem_neighborFinset _ _ _).mpr h2.symm⟩)
    rw [deg] at key
    have disj : Disjoint (G.neighborFinset c) N2 := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨-, -, w, h3, h4⟩ := mem_filter.mp h2
      exact tri h3 h4 ((mem_neighborFinset _ _ _).mp h1).symm
    rw [card_insert_of_notMem (by simp [hN2]), card_union_of_disjoint disj, deg]
    have : t * (d + #N2 + 1) = #N2 * t + t * (1 + d) := by ring
    omega

/-- Walks of length `2`. -/
lemma mem_two {c z v : V} (h1 : G.Adj c z) (h2 : G.Adj z v) (hne : c ≠ v) :
    [v, z, c] ∈ nbw G c 2 :=
  mem_nbw_succ.mpr ⟨v, _, rfl, mem_nbw_succ.mpr ⟨z, [c], rfl, mem_nbw_zero.mpr rfl,
    by simpa using h1, by simp⟩, by simpa using h2, by simpa using hne.symm⟩

/-! ### The girth -/

section girth

variable (h : Reg G d k e) (hd : 3 ≤ d) (hk : 4 ≤ k) (he : e ≤ 2 * d + 1)
include h hd hk he

/-- **At most two walks** of length less than `k` with the same ends. -/
lemma mult_le_two (x y : V) : mult (G := G) x (k - 1) y ≤ 2 := by
  by_contra c
  have key := h.sum_le x (insert y (G.neighborFinset y)) (fun _ => 2) (by
    intro v hv
    have : 3 ≤ mult (G := G) x k v := by
      rcases mem_insert.mp hv with rfl | hv
      · exact le_trans (by omega) (mult_mono x (show k - 1 ≤ k by omega) v)
      · have := mult_le_nbr x (k - 1) ((mem_neighborFinset _ _ _).mp hv)
        rw [show k - 1 + 1 = k by omega] at this
        omega
    unfold defect; omega)
  rw [sum_const, card_insert_of_notMem (by simp), card_neighborFinset_eq_degree,
    h.regular.degree_eq, smul_eq_mul] at key
  omega

lemma no_triangle {x a b : V} (hxa : G.Adj x a) (hab : G.Adj a b) (hbx : G.Adj b x) : False := by
  have three : ∀ {p q}, G.Adj x p → G.Adj p q → G.Adj q x → [x, q, p, x] ∈ nbw G x 3 :=
    fun {p q} h1 h2 h3 => mem_nbw_succ.mpr ⟨x, _, rfl, mem_two h1 h2 h3.ne.symm,
      by simpa using h3, by simpa using h1.ne⟩
  have : 2 ≤ defect G (k - 1) x x := two_le_defect (mem_nbw_zero.mpr rfl : [x] ∈ nbw G x 0) (three hxa hab hbx)
    (three hbx.symm hab.symm hxa.symm) (by omega) (by omega) (by omega) (by simp) (by simp)
    (by simp [hab.ne.symm]) rfl rfl rfl
  have := mult_le_two h hd hk he x x
  unfold defect at *; omega

/-- Two vertices have at most two common neighbours. -/
lemma common_le_two {c v : V} (hv : v ≠ c) :
    #(G.neighborFinset c ∩ G.neighborFinset v) ≤ 2 := by
  refine le_trans ?_ (mult_le_two h hd hk he c v)
  unfold mult
  refine card_le_card_of_injOn (fun z => [v, z, c]) (fun z hz => ?_) fun z _ z' _ e => ?_
  · obtain ⟨h1, h2⟩ := mem_inter.mp (mem_coe.mp hz)
    rw [mem_neighborFinset] at h1 h2
    exact mem_coe.mpr (mem_filter.mpr
      ⟨mem_nbwLE (mem_two h1 h2.symm hv.symm) (by omega), rfl⟩)
  · simpa using e

omit h hd he in
/-- Two walks of length at most `k - 2` to `c`: the ball of radius `2` around `c` is reached
twice. -/
lemma two_le_ball {x c v : V} (hc : 2 ≤ mult (G := G) x (k - 2) c)
    (hv : v = c ∨ G.Adj c v ∨ ∃ w, G.Adj c w ∧ G.Adj w v) : 2 ≤ mult (G := G) x k v := by
  have s1 : ∀ w, G.Adj c w → 2 ≤ mult (G := G) x (k - 1) w := fun w hw => by
    have := mult_le_nbr x (k - 2) hw
    rw [show k - 2 + 1 = k - 1 by omega] at this
    omega
  rcases hv with rfl | hv | ⟨w, h1, h2⟩
  · exact hc.trans (mult_mono x (by omega) v)
  · exact (s1 v hv).trans (mult_mono x (by omega) v)
  · have := mult_le_nbr x (k - 1) h2
    rw [show k - 1 + 1 = k by omega] at this
    exact (s1 w h1).trans this

/-- No `4`-cycles. -/
lemma common_le_one {c v : V} (hv : v ≠ c) :
    #(G.neighborFinset c ∩ G.neighborFinset v) ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at ha hb
  obtain ⟨W, hW, hW', card⟩ := ball_two h.regular (no_triangle h hd hk he) c 2
    fun u hu => common_le_two h hd hk he hu
  have hc : 2 ≤ mult (G := G) v (k - 2) c :=
    two_le_mult (mem_nbwLE (mem_two ha.2 ha.1.symm hv) (by omega))
      (mem_nbwLE (mem_two hb.2 hb.1.symm hv) (by omega)) (by simp [hab]) rfl rfl
  have four : ∀ {p q}, G.Adj v p → G.Adj p c → G.Adj c q → G.Adj q v → p ≠ q →
      [v, q, c, p, v] ∈ nbw G v 4 := fun {p q} h1 h2 h3 h4 h5 =>
    mem_nbw_succ.mpr ⟨v, _, rfl, mem_nbw_succ.mpr ⟨q, _, rfl, mem_two h1 h2 hv,
      by simpa using h3, by simpa using h5.symm⟩, by simpa using h4, by simpa using hv⟩
  have hx : 2 ≤ defect G k v v :=
    two_le_defect (mem_nbw_zero.mpr rfl : [v] ∈ nbw G v 0)
      (four ha.2 ha.1.symm hb.1 hb.2.symm hab) (four hb.2 hb.1.symm ha.1 ha.2.symm (Ne.symm hab))
      (by omega) (by omega) (by omega) (by simp) (by simp) (by simp [Ne.symm hab]) rfl rfl rfl
  have key := h.sum_le v W (fun w => 1 + if w = v then 1 else 0) (by
    intro w hw
    split_ifs with c1
    · rw [c1]; exact hx
    · have := two_le_ball hk hc (hW w hw)
      unfold defect; omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite_eq',
    ite_eq_left (hW' v a ha.1 ha.2.symm)] at key
  have : d * 2 ≤ d * (d - 1) := Nat.mul_le_mul_left d (by omega)
  omega

/-- **Girth.** If `d ≥ 3`, `k ≥ 4` and `e ≤ 2d + 1`, two different walks with the same two ends have
total length at least `2k - 3`. -/
theorem Reg.longPairs3 : LongPairs G (2 * k - 3) := by
  refine longPairs_of_balanced fun x L₁ L₂ W₁ W₂ h₁ h₂ hend hp hle hle' hg => ?_
  have hc : 2 ≤ mult (G := G) x (k - 2) (W₁.headD x) :=
    two_le_mult (mem_nbwLE h₁ (by omega)) (mem_nbwLE h₂ (by omega))
      (fun c => hp (by rw [c])) rfl hend.symm
  obtain ⟨W, hW, -, card⟩ := ball_two h.regular (no_triangle h hd hk he) (W₁.headD x) 1
    fun u hu => common_le_one h hd hk he hu
  have := h.card_le x W fun w hw => by
    have := two_le_ball hk hc (hW w hw)
    unfold defect; omega
  have : d * 2 ≤ d * (d - 1) := Nat.mul_le_mul_left d (by omega)
  omega

end girth

end LeapsInBounds.Proofs.RegularWindow
