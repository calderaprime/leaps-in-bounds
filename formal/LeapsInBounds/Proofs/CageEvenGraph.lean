module

public import LeapsInBounds.Proofs.CageEvenDefs
import Mathlib.Tactic

/-!
# A regular graph of even girth slightly above the Moore bound is bipartite

`G` is `d`-regular of girth `2k` with `M + e` vertices, `M = mooreE d k`.

* `card_tree`: for an edge `uv` exactly `M` vertices are within distance `k - 1` of `u` or `v`.
* `not_mem_tree`: a vertex at the same distance from `u` and `v` is not one of them.
* `card_le_of_odd`: on a closed walk of odd length `h` every vertex has the same distance from the
  two ends of some edge, so `G` has at most `h e` vertices.
* `lower_of_no_evenExcess`: if `4k(E + 1) < M` and `e ≤ E + 1`, then a graph that is not bipartite
  has a closed walk of odd length at most `4k - 1`, a contradiction. So `G` is bipartite, `e` is
  even, and excluding `EvenExcess G d k eps sg` for `2 eps ≤ E` gives `n(d, 2k) ≥ M + E + 2`.
-/

public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageEven

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.CageWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The vertices near an edge -/

lemma mem_ends {x y : V} {j : ℕ} :
    y ∈ ends G x j ↔ ∃ i ≤ j, ∃ l ∈ nbw G x i, l.headD x = y := by
  simp only [ends, nbwLE, mem_image, mem_biUnion, mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨l, ⟨i, hi, hl⟩, e⟩ => ⟨i, hi, l, hl, e⟩, fun ⟨i, hi, l, hl, e⟩ => ⟨l, ⟨i, hi, hl⟩, e⟩⟩

lemma mem_ends_comm {x y : V} {j : ℕ} : y ∈ ends G x j ↔ x ∈ ends G y j := by
  have key (a b : V) : b ∈ ends G a j ↔ 0 < mult (G := G) a j b := by
    simp only [ends, mult, card_pos, Finset.Nonempty, mem_filter, mem_image]
  rw [key, key, mult_symm]

lemma ends_mono {x : V} {j : ℕ} : ends G x j ⊆ ends G x (j + 1) := fun _ h => by
  obtain ⟨i, hi, h⟩ := mem_ends.mp h
  exact mem_ends.mpr ⟨i, by omega, h⟩

/-- The walk without its last step. -/
lemma mem_ends_of_second {x v : V} {i j : ℕ} {l : List V} (hl : l ∈ nbw G x i) (hi : i ≤ j + 1)
    (hv : some v = l.tail.head?) : v ∈ ends G x j := by
  cases i with
  | zero => rw [mem_nbw_zero.mp hl] at hv; simp at hv
  | succ i =>
    obtain ⟨u, l', rfl, hl', -, -⟩ := mem_nbw_succ.mp hl
    refine mem_ends.mpr ⟨i, by omega, l', hl', ?_⟩
    rw [List.tail_cons] at hv
    rw [List.headD_eq_head?_getD, ← hv, Option.getD_some]

lemma ends_succ {x u v : V} {j : ℕ} (uv : G.Adj u v) (h : u ∈ ends G x j) :
    v ∈ ends G x (j + 1) := by
  obtain ⟨i, hi, l, hl, rfl⟩ := mem_ends.mp h
  by_cases hv : some v = l.tail.head?
  · exact ends_mono (mem_ends_of_second hl (by omega) hv)
  · exact mem_ends.mpr ⟨i + 1, by omega, v :: l, mem_nbw_succ.mpr ⟨v, l, rfl, hl, uv, hv⟩, rfl⟩

/-- If both ends of an edge are within `j + 1` of `x`, one of them is within `j`. -/
lemma ends_pull {x u v : V} {j : ℕ} (hg : ((2 * j + 3 : ℕ) : ℕ∞) < G.egirth) (uv : G.Adj u v)
    (hu : u ∈ ends G x (j + 1)) (hv : v ∈ ends G x (j + 1)) :
    u ∈ ends G x j ∨ v ∈ ends G x j := by
  obtain ⟨i, hi, l, hl, rfl⟩ := mem_ends.mp hu
  obtain ⟨i', hi', l', hl', rfl⟩ := mem_ends.mp hv
  by_cases h : some (l'.headD x) = l.tail.head?
  · exact Or.inr (mem_ends_of_second hl hi h)
  · have hl2 := mem_nbw_succ.mpr ⟨_, l, rfl, hl, uv, h⟩
    have e := nbw_unique hl2 hl'
      (lt_of_le_of_lt (by exact_mod_cast (by omega : i + 1 + i' ≤ 2 * j + 3)) hg) rfl
    have h1 := length_of_mem_nbw hl2
    rw [e, length_of_mem_nbw hl'] at h1
    exact Or.inl (mem_ends.mpr ⟨i, by omega, l, hl, rfl⟩)

/-- **`M` vertices are near an edge.** -/
theorem card_tree {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) {u v : V}
    (uv : G.Adj u v) : ∀ j, ((2 * j + 1 : ℕ) : ℕ∞) < G.egirth →
    #(ends G u j ∪ ends G v j) = mooreE d (j + 1)
  | 0, _ => by
    have h0 (x : V) : ends G x 0 = {x} := by ext y; simp [mem_ends, nbw, eq_comm]
    rw [h0, h0, mooreE, sum_range_one, pow_zero]
    exact card_pair uv.ne
  | j + 1, hg => by
    have lt {i : ℕ} (hi : i ≤ 2 * j + 3) : (i : ℕ∞) < G.egirth :=
      lt_of_le_of_lt (by exact_mod_cast hi) hg
    have hi : ends G u (j + 1) ∩ ends G v (j + 1) = ends G u j ∪ ends G v j := by
      ext x
      rw [mem_inter, mem_union, mem_ends_comm, mem_ends_comm (x := v),
        mem_ends_comm (x := u) (j := j), mem_ends_comm (x := v) (j := j)]
      refine ⟨fun h => ends_pull (lt le_rfl) uv h.1 h.2, ?_⟩
      rintro (h | h)
      · exact ⟨ends_mono h, ends_succ uv h⟩
      · exact ⟨ends_succ uv.symm h, ends_mono h⟩
    have h := card_union_add_card_inter (ends G u (j + 1)) (ends G v (j + 1))
    rw [hi, card_tree hd hreg uv j (lt (by omega)), card_ends hreg (lt (by omega)),
      card_ends hreg (lt (by omega))] at h
    have e : mooreE d (j + 1 + 1) + mooreE d (j + 1) = 2 * moore d (j + 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
      rw [mooreE, mooreE, moore, sum_range_succ' _ (j + 1), Nat.add_sub_cancel]
      simp only [pow_succ', ← mul_sum, pow_zero]
      ring
    omega

/-! ### Distances -/

lemma mem_ends_iff (hc : G.Connected) {x y : V} {j : ℕ} : y ∈ ends G x j ↔ G.dist x y ≤ j := by
  rw [mem_ends]
  constructor
  · rintro ⟨i, hi, l, hl, rfl⟩
    exact (dist_head_le hc hl).trans hi
  · intro h
    obtain ⟨l, hl, e, -⟩ := exists_nbw_of_dist hc x _ y rfl
    exact ⟨_, h, l, hl, e⟩

/-- A vertex at the same distance from both ends of an edge is far from the edge. -/
lemma not_mem_tree (hc : G.Connected) {j : ℕ} (hg : ((2 * j + 1 : ℕ) : ℕ∞) < G.egirth)
    {x u v : V} (uv : G.Adj u v) (h : G.dist x u = G.dist x v) :
    x ∉ ends G u j ∪ ends G v j := by
  rw [mem_union, mem_ends_comm, mem_ends_comm (x := v), mem_ends_iff hc, mem_ends_iff hc, h,
    or_self]
  intro hx
  obtain ht | ⟨t, ht⟩ : G.dist x v = 0 ∨ ∃ t, G.dist x v = t + 1 := by
    cases G.dist x v <;> simp
  · exact uv.ne ((hc.dist_eq_zero_iff.mp (h.trans ht)).symm.trans (hc.dist_eq_zero_iff.mp ht))
  · have := ends_pull (x := x) (j := t)
      (lt_of_le_of_lt (by exact_mod_cast (by omega : 2 * t + 3 ≤ 2 * j + 1)) hg) uv
      ((mem_ends_iff hc).mpr (by omega)) ((mem_ends_iff hc).mpr (by omega))
    rw [mem_ends_iff hc, mem_ends_iff hc] at this
    omega

lemma exists_dart (x : V) : ∀ {a b : V} (c : G.Walk a b),
    Odd (G.dist x a + G.dist x b + c.length) → ∃ e ∈ c.darts, G.dist x e.fst = G.dist x e.snd
  | _, _, .nil, h => by
    rw [Walk.length_nil, add_zero, ← two_mul] at h
    exact absurd h (Nat.not_odd_iff_even.mpr (even_two_mul _))
  | a, _, .cons (v := a') h p, ho => by
    by_cases he : G.dist x a = G.dist x a'
    · exact ⟨⟨(a, a'), h⟩, by simp, he⟩
    · obtain ⟨e, hm, h'⟩ := exists_dart x p (by
        have := h.diff_dist_adj (u := x)
        rw [Walk.length_cons] at ho
        rw [Nat.odd_iff] at ho ⊢
        omega)
      exact ⟨e, by simp [hm], h'⟩

/-- **A closed walk of odd length `h` gives `n ≤ h (n - M)`.** -/
theorem card_le_of_odd (hc : G.Connected) {d j : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hg : ((2 * j + 1 : ℕ) : ℕ∞) < G.egirth) {r : V} (c : G.Walk r r) (ho : Odd c.length) :
    Fintype.card V ≤ c.length * (Fintype.card V - mooreE d (j + 1)) := by
  classical
  have hsub : (univ : Finset V) ⊆ c.darts.toFinset.biUnion fun e =>
      (ends G e.fst j ∪ ends G e.snd j)ᶜ := fun x _ => by
    obtain ⟨e, he, h⟩ := exists_dart x c (by rw [← two_mul]; exact (even_two_mul _).add_odd ho)
    exact mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
      mem_compl.mpr (not_mem_tree hc hg e.adj h)⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ fun e _ => ?_).trans
    (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans_eq c.length_darts)))
  rw [card_compl, card_tree hd hreg e.adj j hg]

/-! ### The theorem -/

/-- The two classes of a regular bipartite graph have the same size, so its order is even. -/
lemma even_card {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) {sg : V → ℤ}
    (h1 : ∀ x, sg x = 1 ∨ sg x = -1) (h2 : ∀ x y, G.Adj x y → sg x = -sg y) :
    Even (Fintype.card V) := by
  have h : ∑ x, ∑ y ∈ G.neighborFinset x, sg x = -∑ x, ∑ y ∈ G.neighborFinset x, sg x := by
    rw [← sum_neg_distrib]
    simp only [← sum_neg_distrib]
    rw [sum_comm' (t' := univ) (s' := fun y => G.neighborFinset y)
      (by simp [G.adj_comm])]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y hy =>
      h2 _ _ ((G.mem_neighborFinset _ _).mp hy).symm
  simp only [sum_const, card_neighborFinset_eq_degree, hreg.degree_eq, nsmul_eq_mul] at h
  rw [← mul_sum] at h
  have h0 : ∑ x, sg x = 0 := by
    have : (d : ℤ) * ∑ x, sg x = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  have : ((Fintype.card V : ℕ) : ℤ) = ∑ x, (1 + sg x) := by
    rw [sum_add_distrib, h0, add_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [← Int.even_natCast, this]
  exact even_sum _ fun x _ => by rcases h1 x with h | h <;> rw [h] <;> decide

/-- **Excluding the bipartite graphs with `M + 2 eps ≤ M + E` vertices gives
`n(d, 2k) ≥ M + E + 2`.** -/
theorem lower_of_no_evenExcess (d k E N : ℕ) (hd : 3 ≤ d) (hk : 3 ≤ k) (hE : Even E)
    (hs : 4 * k * (E + 1) < mooreE d k) (hN : N = mooreE d k + E + 2)
    (h : ∀ eps, 2 * eps ≤ E → ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (sg : Fin m → ℤ),
      EvenExcess G d k eps sg → False) : Cage.LowerBound d (2 * k) N := by
  intro m hm G ⟨hdeg, hgirth⟩
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hreg : G.IsRegularOfDegree d := fun v => by
    rw [← ncard_neighborSet_eq_degree]; exact hdeg v
  have hg : ((2 * j + 1 : ℕ) : ℕ∞) < G.egirth := by
    rw [hgirth]; exact_mod_cast (by omega : 2 * j + 1 < 2 * (j + 1))
  have hg' : ((2 * j : ℕ) : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast Nat.le_succ (2 * j)) hg
  obtain ⟨r⟩ : Nonempty (Fin m) := by
    by_contra c
    have : G.IsAcyclic := fun v => (c ⟨v⟩).elim
    rw [← egirth_eq_top] at this
    rw [this] at hgirth
    exact ENat.top_ne_natCast _ (by rw [hgirth])
  have nb (x : Fin m) : ∃ y, G.Adj x y := by
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #(G.neighborFinset x) by
      rw [card_neighborFinset_eq_degree, hreg.degree_eq]; omega)
    exact ⟨y, (G.mem_neighborFinset _ _).mp hy⟩
  have tree {u v : Fin m} (uv : G.Adj u v) := card_tree (by omega) hreg uv j hg
  have hM : mooreE d (j + 1) ≤ m := by
    obtain ⟨y, hy⟩ := nb r
    rw [← tree hy]
    exact (card_le_univ _).trans_eq (Fintype.card_fin m)
  have hm2 : m < 2 * mooreE d (j + 1) := by nlinarith
  -- the sets near two edges meet
  have meet {u v u' v' : Fin m} (h1 : G.Adj u v) (h2 : G.Adj u' v') :
      ∃ z, z ∈ ends G u j ∪ ends G v j ∧ z ∈ ends G u' j ∪ ends G v' j := by
    by_contra hcon
    push Not at hcon
    have := card_le_univ ((ends G u j ∪ ends G v j) ∪ (ends G u' j ∪ ends G v' j))
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr hcon), tree h1, tree h2,
      Fintype.card_fin] at this
    omega
  have hc : G.Connected := by
    have : Nonempty (Fin m) := ⟨r⟩
    have reach {u v z : Fin m} (uv : G.Adj u v) (hz : z ∈ ends G u j ∪ ends G v j) :
        G.Reachable u z := by
      rcases mem_union.mp hz with hz | hz
      · exact (reachable_of_mem_ends hg' hz).symm
      · exact uv.reachable.trans (reachable_of_mem_ends hg' hz).symm
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', hx⟩ := nb x
    obtain ⟨y', hy⟩ := nb y
    obtain ⟨z, h1, h2⟩ := meet hx hy
    exact (reach hx h1).trans (reach hy h2).symm
  -- no edge has both ends at the same distance from `r`
  have key {u v : Fin m} (uv : G.Adj u v) : G.dist r u ≠ G.dist r v := by
    intro he
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist r u
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist v r
    rw [dist_comm] at hq
    have hl : (p.append (.cons uv q)).length = 2 * G.dist r u + 1 := by
      rw [Walk.length_append, Walk.length_cons]; omega
    have hle := card_le_of_odd hc (by omega) hreg hg (p.append (.cons uv q))
      (by rw [hl]; exact odd_two_mul_add_one _)
    rw [hl, Fintype.card_fin] at hle
    have hr : G.dist r u ≤ 2 * j + 1 := by
      obtain ⟨r', hr⟩ := nb r
      obtain ⟨z, h1, h2⟩ := meet hr uv
      simp only [mem_union, mem_ends_iff hc] at h1 h2
      have t1 := hc.dist_triangle (u := r) (v := z) (w := u)
      have t2 := hc.dist_triangle (u := r) (v := z) (w := v)
      have t3 := hc.dist_triangle (u := r) (v := r') (w := z)
      have t4 := dist_eq_one_iff_adj.mpr hr
      rw [dist_comm (u := z)] at t1 t2
      omega
    have h1 : (2 * G.dist r u + 1) * (m - mooreE d (j + 1)) ≤ (4 * (j + 1)) * (E + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  -- so the parity of the distance from `r` is a proper colouring
  have h1 (x : Fin m) : (-1 : ℤ) ^ G.dist r x = 1 ∨ (-1 : ℤ) ^ G.dist r x = -1 :=
    neg_one_pow_eq_or ℤ _
  have h2 (x y : Fin m) (hxy : G.Adj x y) : (-1 : ℤ) ^ G.dist r x = -(-1) ^ G.dist r y := by
    have := hxy.diff_dist_adj (u := r)
    have := key hxy
    obtain e | e : G.dist r y = G.dist r x + 1 ∨ G.dist r x = G.dist r y + 1 := by omega
    all_goals rw [e, pow_succ]; ring
  have ev := even_card (by omega) hreg h1 h2
  rw [Fintype.card_fin] at ev
  obtain ⟨a, ha⟩ := ev
  obtain ⟨b, hb⟩ := hE
  have hM2 : mooreE d (j + 1) = 2 * ∑ i ∈ range (j + 1), (d - 1) ^ i := rfl
  exact h (a - ∑ i ∈ range (j + 1), (d - 1) ^ i) (by omega) m G _
    ⟨hc, hreg, by rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega],
      by rw [Fintype.card_fin]; omega, h1, h2⟩

end LeapsInBounds.Proofs.CageEven
