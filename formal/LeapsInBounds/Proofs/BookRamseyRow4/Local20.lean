module

public import LeapsInBounds.Proofs.BookRamseyRow4.Tables
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Cost
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Tight
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4CycleEq

@[expose] public section

/-!
# The local graph at a root of degree 17, cell `(4, 20)@47`

Let `u` have maximum red degree 17 in a colouring of `K_47` with no red `B_4` and no blue `B_20`. This file proves the
local rules at `u` that the word search uses (`Bridge20`): the budget, no local triangle, 4-cycle or 5-cycle, the
local 6-cycles are good, the two-page bound, the walk rule, the triangle identity and the handshake.

-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

/-! ## The local graph at a maximum-degree root

`H` is the red neighbourhood of `u`, `q_x = common A u x` the local degree and `loss x = deg A u - deg A x` the loss.
A local vertex is *good* if it is cubic in `H` and has the maximum degree. At `(4, 20)@47` with `k = 17`: `b = 26`,
`s = 29`, and the rooted row with `t = 7` gives the costs `(3 - q)(7 - q)` (21, 12, 5, 0 for
`q = 0..3`), the slopes `2(9 - q)` per unit of loss, and the budget 77. -/

/-- A local vertex is good: cubic in `H` and of the maximum degree. -/
def Good {N : ℕ} (A : Fin N → Fin N → ℤ) (u x : Fin N) : Prop :=
  A u x = 1 ∧ common A u x = 3 ∧ deg A x = deg A u

/-- The cost of a local vertex of local degree `q` and loss `a` at `t = 7` (cell `(4, 20)@47`). -/
def cost7 (q a : ℤ) : ℤ := (3 - q) * (7 - q) + 2 * (9 - q) * a

/-- `C` is a set of good local vertices, closed under local adjacency. -/
def GoodComp {N : ℕ} (A : Fin N → Fin N → ℤ) (u : Fin N) (C : Finset (Fin N)) : Prop :=
  (∀ x ∈ C, Good A u x) ∧ ∀ x ∈ C, ∀ y, A u y = 1 → A x y = 1 → y ∈ C

/-- `C` is closed at its good vertices, every vertex but `v0` is good, and `v0` is a local vertex with two
neighbours in `C` and of degree below the maximum (the words IFL and FBL: `v0` is the vertex `L`). -/
def Comp15 {N : ℕ} (A : Fin N → Fin N → ℤ) (u : Fin N) (C : Finset (Fin N)) (v0 : Fin N) : Prop :=
  v0 ∈ C ∧ A u v0 = 1 ∧ (∀ x ∈ C, x ≠ v0 → Good A u x) ∧
    (∀ x ∈ C, x ≠ v0 → ∀ y, A u y = 1 → A x y = 1 → y ∈ C) ∧ ∑ y ∈ C, A v0 y = 2 ∧ deg A v0 < deg A u

/-- A walk `L, x, v` in `H` that does not return to `L` (the walk rule). -/
def w2t {N : ℕ} (A : Fin N → Fin N → ℤ) (u L v x : Fin N) : ℤ :=
  A u x * A L x * A x v * A u v * (if v = L then 0 else 1)

/-- A non-backtracking walk `L, x, y, v` in `H` (`y ≠ L`, `v ≠ x`) (the walk rule). -/
def w3t {N : ℕ} (A : Fin N → Fin N → ℤ) (u L v x y : Fin N) : ℤ :=
  A u x * A L x * A u y * A x y * (if y = L then 0 else 1) * A y v * A u v * (if v = x then 0 else 1)

/-- A finite sum of values in `{0, 1}` with at most one value 1 is at most 1. -/
theorem sum_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℤ) (h01 : ∀ i, f i = 0 ∨ f i = 1)
    (hu : ∀ i j, f i = 1 → f j = 1 → i = j) : ∑ i, f i ≤ 1 := by
  by_cases hex : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · omega
    · intro j _ hji
      rcases h01 j with e | e
      · exact e
      · exact absurd (hu j i e hi) hji
    · simp
  · push Not at hex
    have : ∀ i ∈ (Finset.univ : Finset ι), f i = 0 := fun i _ => (h01 i).resolve_right (hex i)
    rw [Finset.sum_eq_zero this]; norm_num

/-- The double-sum form of `sum_le_one`. -/
theorem sum2_le_one {M : ℕ} (f : Fin M → Fin M → ℤ) (h01 : ∀ x y, f x y = 0 ∨ f x y = 1)
    (hu : ∀ p q : Fin M × Fin M, f p.1 p.2 = 1 → f q.1 q.2 = 1 → p = q) : ∑ x, ∑ y, f x y ≤ 1 := by
  rw [← Fintype.sum_prod_type']
  exact sum_le_one (fun p : Fin M × Fin M => f p.1 p.2) (fun p => h01 p.1 p.2) hu

section K17

variable {A : Fin 47 → Fin 47 → ℤ} (h : Avoiding 3 (20 - 1) A) (u : Fin 47)
  (hmax : ∀ v, deg A v ≤ deg A u) (hk : deg A u = 17)
include h hmax hk

omit hmax in
/-- **The budget** (the rooted row at `t = 7`): the local costs sum to at most 77. -/
theorem cost_budget : ∑ x, A u x * cost7 (common A u x) (deg A u - deg A x) ≤ 77 := by
  have hc := cost_row 20 h u 7 (by rw [hk]; norm_num)
  have hW : W 20 ((47 : ℕ) : ℤ) (deg A u) 7 3 (deg A u) = 77 := by rw [hk]; unfold W; norm_num
  have he : ∀ q a, costC 20 ((47 : ℕ) : ℤ) (deg A u) 7 q a = cost7 q a := by
    intro q a; rw [hk]; unfold costC cost7; push_cast; ring
  simp only [he, hW] at hc
  exact hc

/-- The total loss on `H` is at most 6 (every slope is at least 12). -/
theorem loss_sum_le : ∑ x, A u x * (deg A u - deg A x) ≤ 6 := by
  have hb := cost_budget h u hk
  have pt : ∀ x, 12 * (A u x * (deg A u - deg A x)) ≤ A u x * cost7 (common A u x) (deg A u - deg A x) := by
    intro x
    rcases h.binary u x with e | e
    · simp [e]
    · have hq := h.red_cap u x e
      have ha := hmax x
      rw [e]; unfold cost7; nlinarith
  have hs : 12 * ∑ x, A u x * (deg A u - deg A x) ≤ 77 := by
    rw [Finset.mul_sum]; exact le_trans (Finset.sum_le_sum (fun x _ => pt x)) hb
  omega

/-- **No local triangle** (a local triangle needs total loss at least `4·17 - 61 = 7`). -/
theorem no_local_triangle (x y z : Fin 47) : trg A u x y z = 0 := by
  rcases trg01 h u x y z with e | e
  · exact e
  exfalso
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := trg_one h u e
  have k4 := k4_sum h hx hy hz hxy hxz hyz
  have nxy : x ≠ y := red_ne h hxy
  have nxz : x ≠ z := red_ne h hxz
  have nyz : y ≠ z := red_ne h hyz
  have hl := loss_sum_le h u hmax hk
  have hnn : ∀ v, 0 ≤ A u v * (deg A u - deg A v) := by
    intro v; rcases h.binary u v with e | e <;> rw [e] <;> linarith [hmax v]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {x, y, z})
    (fun v _ _ => hnn v)
  rw [Finset.sum_insert (by simp [nxy, nxz]), Finset.sum_insert (by simp [nyz]),
    Finset.sum_singleton] at hsub
  rw [hx, hy, hz] at hsub
  push_cast at k4
  linarith

/-- A local path `x, y, z` has no chord `xz`: it would close a local triangle. -/
theorem chord_zero {x y z : Fin 47} (hx : A u x = 1) (hy : A u y = 1) (hz : A u z = 1) (hxy : A x y = 1)
    (hyz : A y z = 1) : A x z = 0 := by
  rcases h.binary x z with e | e
  · exact e
  · exfalso
    have ht := no_local_triangle h u hmax hk x y z
    unfold trg at ht
    rw [hx, hy, hz, hxy, e, hyz] at ht
    norm_num at ht

/-- **No local 4-cycle** (the cycle row: `B_4 = -10`). -/
theorem no_local_c4 (x y z w : Fin 47) (hx : A u x = 1) (hy : A u y = 1) (hz : A u z = 1) (hw : A u w = 1)
    (hxy : A x y = 1) (hyz : A y z = 1) (hzw : A z w = 1) (hwx : A w x = 1) (hxz : x ≠ z) (hyw : y ≠ w) :
    False := by
  have n02 := chord_zero h u hmax hk hx hy hz hxy hyz
  have n13 := chord_zero h u hmax hk hy hz hw hyz hzw
  have hB := cycle4_row (t := 1) h hx hy hz hw hxy hyz hzw hwx n02 n13 hxz hyw (by norm_num)
  rw [hk] at hB
  unfold cycB at hB
  push_cast at hB
  linarith

/-- **No local 5-cycle** (the cycle row: `B_5 = -6`). -/
theorem no_local_c5 (x y z w v : Fin 47) (hx : A u x = 1) (hy : A u y = 1) (hz : A u z = 1) (hw : A u w = 1)
    (hv : A u v = 1) (hxy : A x y = 1) (hyz : A y z = 1) (hzw : A z w = 1) (hwv : A w v = 1) (hvx : A v x = 1)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyw : y ≠ w) (hyv : y ≠ v) (hzv : z ≠ v) : False := by
  have hxv : A x v = 1 := by rw [h.symm]; exact hvx
  have hvw : A v w = 1 := by rw [h.symm]; exact hwv
  have hyx : A y x = 1 := by rw [h.symm]; exact hxy
  have n02 := chord_zero h u hmax hk hx hy hz hxy hyz
  have n03 := chord_zero h u hmax hk hx hv hw hxv hvw
  have n13 := chord_zero h u hmax hk hy hz hw hyz hzw
  have n14 := chord_zero h u hmax hk hy hx hv hyx hxv
  have n24 := chord_zero h u hmax hk hz hw hv hzw hwv
  have hB := cycle5_row (t := 2) h hx hy hz hw hv hxy hyz hzw hwv hvx n02 n03 n13 n14 n24 hxz hxw hyw hyv hzv
    (by norm_num)
  rw [hk] at hB
  unfold cycB at hB
  push_cast at hB
  linarith

/-- A chord across three steps of a local cycle closes a local 4-cycle. -/
theorem chord3_zero {p0 p1 p2 p3 : Fin 47} (h0 : A u p0 = 1) (h1 : A u p1 = 1) (h2 : A u p2 = 1) (h3 : A u p3 = 1)
    (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1) (e23 : A p2 p3 = 1) (d02 : p0 ≠ p2) (d13 : p1 ≠ p3) : A p0 p3 = 0 := by
  rcases h.binary p0 p3 with e | e
  · exact e
  · exfalso
    have e30 : A p3 p0 = 1 := by rw [h.symm]; exact e
    exact no_local_c4 h u hmax hk p0 p1 p2 p3 h0 h1 h2 h3 e01 e12 e23 e30 d02 d13

/-- **Every local 6-cycle consists of good vertices** (the cycle row at `t = 2`: `B_6 = 2D - 204`, so the degree sum on
the cycle is `6 · 17`, and the equality case makes every vertex cubic). -/
theorem c6_good {p0 p1 p2 p3 p4 p5 : Fin 47} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1)
    (hu3 : A u p3 = 1) (hu4 : A u p4 = 1) (hu5 : A u p5 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1)
    (e23 : A p2 p3 = 1) (e34 : A p3 p4 = 1) (e45 : A p4 p5 = 1) (e50 : A p5 p0 = 1) (d02 : p0 ≠ p2) (d03 : p0 ≠ p3)
    (d04 : p0 ≠ p4) (d13 : p1 ≠ p3) (d14 : p1 ≠ p4) (d15 : p1 ≠ p5) (d24 : p2 ≠ p4) (d25 : p2 ≠ p5)
    (d35 : p3 ≠ p5) :
    Good A u p0 ∧ Good A u p1 ∧ Good A u p2 ∧ Good A u p3 ∧ Good A u p4 ∧ Good A u p5 := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have n02 := chord_zero h u hmax hk hu0 hu1 hu2 e01 e12
  have n13 := chord_zero h u hmax hk hu1 hu2 hu3 e12 e23
  have n24 := chord_zero h u hmax hk hu2 hu3 hu4 e23 e34
  have n35 := chord_zero h u hmax hk hu3 hu4 hu5 e34 e45
  have n04 : A p0 p4 = 0 := by
    have := chord_zero h u hmax hk hu4 hu5 hu0 e45 e50; rw [h.symm]; exact this
  have n15 : A p1 p5 = 0 := by
    have := chord_zero h u hmax hk hu5 hu0 hu1 e50 e01; rw [h.symm]; exact this
  have n03 := chord3_zero h u hmax hk hu0 hu1 hu2 hu3 e01 e12 e23 d02 d13
  have n14 := chord3_zero h u hmax hk hu1 hu2 hu3 hu4 e12 e23 e34 d13 d24
  have n25 := chord3_zero h u hmax hk hu2 hu3 hu4 hu5 e23 e34 e45 d24 d35
  have hB := cycle6_row (t := 2) h hu0 hu1 hu2 hu3 hu4 hu5 e01 e12 e23 e34 e45 e50 n02 n03 n04 n13 n14 n15 n24 n25
    n35 d02 d03 d04 d13 d14 d15 d24 d25 d35 (by norm_num)
  have m0 := hmax p0; have m1 := hmax p1; have m2 := hmax p2
  have m3 := hmax p3; have m4 := hmax p4; have m5 := hmax p5
  rw [hk] at hB m0 m1 m2 m3 m4 m5
  unfold cycB at hB
  push_cast at hB
  have hB0 : cycB 20 ((47 : ℕ) : ℤ) (deg A u) 6
      (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4 + deg A p5) 2 = 0 := by
    rw [hk]; unfold cycB; push_cast; linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hq, -⟩ :=
    cycle6_eq (t := 2) h hu0 hu1 hu2 hu3 hu4 hu5 e01 e12 e23 e34 e45 e50 n02 n03 n04 n13 n14 n15 n24 n25 n35 d02
      d03 d04 d13 d14 d15 d24 d25 d35 (by norm_num) hB0
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hq (by norm_num)
  simp only [Good, common_eq_cX h, hk]
  refine ⟨⟨hu0, q0, by linarith⟩, ⟨hu1, q1, by linarith⟩, ⟨hu2, q2, by linarith⟩, ⟨hu3, q3, by linarith⟩,
    ⟨hu4, q4, by linarith⟩, ⟨hu5, q5, by linarith⟩⟩

/-- **A mask meets a local 6-cycle in at most three vertices** (the cycle row at `t = 2`). -/
theorem c6_mask {p0 p1 p2 p3 p4 p5 : Fin 47} (hu0 : A u p0 = 1) (hu1 : A u p1 = 1) (hu2 : A u p2 = 1)
    (hu3 : A u p3 = 1) (hu4 : A u p4 = 1) (hu5 : A u p5 = 1) (e01 : A p0 p1 = 1) (e12 : A p1 p2 = 1)
    (e23 : A p2 p3 = 1) (e34 : A p3 p4 = 1) (e45 : A p4 p5 = 1) (e50 : A p5 p0 = 1) (d02 : p0 ≠ p2) (d03 : p0 ≠ p3)
    (d04 : p0 ≠ p4) (d13 : p1 ≠ p3) (d14 : p1 ≠ p4) (d15 : p1 ≠ p5) (d24 : p2 ≠ p4) (d25 : p2 ≠ p5)
    (d35 : p3 ≠ p5) {w : Fin 47} (hwu : w ≠ u) (huw : A u w = 0) :
    A p0 w + A p1 w + A p2 w + A p3 w + A p4 w + A p5 w ≤ 3 := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have n02 := chord_zero h u hmax hk hu0 hu1 hu2 e01 e12
  have n13 := chord_zero h u hmax hk hu1 hu2 hu3 e12 e23
  have n24 := chord_zero h u hmax hk hu2 hu3 hu4 e23 e34
  have n35 := chord_zero h u hmax hk hu3 hu4 hu5 e34 e45
  have n04 : A p0 p4 = 0 := by
    have := chord_zero h u hmax hk hu4 hu5 hu0 e45 e50; rw [h.symm]; exact this
  have n15 : A p1 p5 = 0 := by
    have := chord_zero h u hmax hk hu5 hu0 hu1 e50 e01; rw [h.symm]; exact this
  have n03 := chord3_zero h u hmax hk hu0 hu1 hu2 hu3 e01 e12 e23 d02 d13
  have n14 := chord3_zero h u hmax hk hu1 hu2 hu3 hu4 e12 e23 e34 d13 d24
  have n25 := chord3_zero h u hmax hk hu2 hu3 hu4 hu5 e23 e34 e45 d24 d35
  have hB := cycle6_row (t := 2) h hu0 hu1 hu2 hu3 hu4 hu5 e01 e12 e23 e34 e45 e50 n02 n03 n04 n13 n14 n15 n24 n25
    n35 d02 d03 d04 d13 d14 d15 d24 d25 d35 (by norm_num)
  have m0 := hmax p0; have m1 := hmax p1; have m2 := hmax p2
  have m3 := hmax p3; have m4 := hmax p4; have m5 := hmax p5
  rw [hk] at hB m0 m1 m2 m3 m4 m5
  unfold cycB at hB
  push_cast at hB
  have hB0 : cycB 20 ((47 : ℕ) : ℤ) (deg A u) 6
      (deg A p0 + deg A p1 + deg A p2 + deg A p3 + deg A p4 + deg A p5) 2 = 0 := by
    rw [hk]; unfold cycB; push_cast; linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ :=
    cycle6_eq (t := 2) h hu0 hu1 hu2 hu3 hu4 hu5 e01 e12 e23 e34 e45 e50 n02 n03 n04 n13 n14 n15 n24 n25 n35 d02
      d03 d04 d13 d14 d15 d24 d25 d35 (by norm_num) hB0
  rcases hm w hwu huw with e | e <;> omega


/-! ### The depth-three tree at a low cubic vertex `L` (the walk rule) -/

omit hmax hk in
theorem w2t_cases (L v x : Fin 47) : w2t A u L v x = 0 ∨
    (w2t A u L v x = 1 ∧ A u x = 1 ∧ A L x = 1 ∧ A x v = 1 ∧ A u v = 1 ∧ v ≠ L) := by
  unfold w2t
  rcases h.binary u x with e1 | e1; · left; simp [e1]
  rcases h.binary L x with e2 | e2; · left; simp [e2]
  rcases h.binary x v with e3 | e3; · left; simp [e3]
  rcases h.binary u v with e4 | e4; · left; simp [e4]
  by_cases hv : v = L; · left; simp [hv]
  right; simp [e1, e2, e3, e4, hv]

omit hmax hk in
theorem w3t_cases (L v x y : Fin 47) : w3t A u L v x y = 0 ∨
    (w3t A u L v x y = 1 ∧ A u x = 1 ∧ A L x = 1 ∧ A u y = 1 ∧ A x y = 1 ∧ y ≠ L ∧ A y v = 1 ∧ A u v = 1 ∧
      v ≠ x) := by
  unfold w3t
  rcases h.binary u x with e1 | e1; · left; simp [e1]
  rcases h.binary L x with e2 | e2; · left; simp [e2]
  rcases h.binary u y with e3 | e3; · left; simp [e3]
  rcases h.binary x y with e4 | e4; · left; simp [e4]
  by_cases hy : y = L; · left; simp [hy]
  rcases h.binary y v with e5 | e5; · left; simp [e5]
  rcases h.binary u v with e6 | e6; · left; simp [e6]
  by_cases hv : v = x; · left; simp [hv]
  right; simp [e1, e2, e3, e4, e5, e6, hy, hv]

/-- A local triangle is impossible. -/
theorem tri_false {a b c : Fin 47} (ha : A u a = 1) (hb : A u b = 1) (hc : A u c = 1) (hab : A a b = 1)
    (hbc : A b c = 1) (hac : A a c = 1) : False := by
  have ht := no_local_triangle h u hmax hk a b c
  unfold trg at ht
  rw [ha, hb, hc, hab, hac, hbc] at ht
  norm_num at ht

/-- **The walks of length at most 3 from a low vertex `L` reach each vertex at most once** (no local cycle of length
3, 4 or 5, and no local 6-cycle through `L`, since its vertices would be good). -/
theorem walk_le_one {L : Fin 47} (hL : A u L = 1) (hdL : deg A L < 17) (v : Fin 47) :
    (if v = L then 1 else 0) + A u v * A L v + (∑ x, w2t A u L v x) + ∑ x, ∑ y, w3t A u L v x y ≤ 1 := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have notgood : ¬ Good A u L := fun hg => by have := hg.2.2; omega
  have h2 : ∀ x, w2t A u L v x = 0 ∨ w2t A u L v x = 1 := fun x =>
    (w2t_cases h u L v x).imp id (fun e => e.1)
  have h3 : ∀ x y, w3t A u L v x y = 0 ∨ w3t A u L v x y = 1 := fun x y =>
    (w3t_cases h u L v x y).imp id (fun e => e.1)
  -- U3: two walks `L x v`, `L x' v` close a 4-cycle
  have u3 : ∀ x x', w2t A u L v x = 1 → w2t A u L v x' = 1 → x = x' := by
    intro x x' h1 h1'
    rcases w2t_cases h u L v x with e | ⟨-, a1, a2, a3, a4, a5⟩; · omega
    rcases w2t_cases h u L v x' with e | ⟨-, b1, b2, b3, -, -⟩; · omega
    by_contra hne
    exact no_local_c4 h u hmax hk L x v x' hL a1 a4 b1 a2 a3 (s b3) (s b2) (Ne.symm a5) hne
  -- U5: two walks `L x y v`, `L x' y' v` close a 4-cycle or a 6-cycle through `L`
  have u5 : ∀ p p' : Fin 47 × Fin 47, w3t A u L v p.1 p.2 = 1 → w3t A u L v p'.1 p'.2 = 1 → p = p' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h1 h1'
    dsimp only at h1 h1'
    rcases w3t_cases h u L v x y with e | ⟨-, a1, a2, a3, a4, a5, a6, a7, a8⟩; · omega
    rcases w3t_cases h u L v x' y' with e | ⟨-, b1, b2, b3, b4, b5, b6, -, b8⟩; · omega
    by_cases hxx : x = x'
    · subst hxx
      by_cases hyy : y = y'
      · subst hyy; rfl
      · exact (no_local_c4 h u hmax hk x y v y' a1 a3 a7 b3 a4 a6 (s b6) (s b4) (Ne.symm a8) hyy).elim
    · by_cases hyy : y = y'
      · subst hyy
        exact (no_local_c4 h u hmax hk L x y x' hL a1 a3 b1 a2 a4 (s b4) (s b2) (Ne.symm a5) hxx).elim
      · exfalso
        have d03 : L ≠ v := by
          intro e; subst e; exact tri_false h u hmax hk hL a1 a3 a2 a4 (s a6)
        have d14 : x ≠ y' := by
          intro e; subst e; exact tri_false h u hmax hk hL a1 b1 a2 (s b4) b2
        have d25 : y ≠ x' := by
          intro e; subst e; exact tri_false h u hmax hk hL a1 a3 a2 a4 b2
        exact notgood (c6_good h u hmax hk hL a1 a3 a7 b3 b1 a2 a4 a6 (s b6) (s b4) (s b2) (Ne.symm a5) d03
          (Ne.symm b5) (Ne.symm a8) d14 hxx hyy d25 b8).1
  -- U4: a walk `L x v` and a walk `L x' y v` close a triangle or a 5-cycle
  have u4 : ∀ x x' y, w2t A u L v x = 1 → w3t A u L v x' y = 1 → False := by
    intro x x' y h1 h1'
    rcases w2t_cases h u L v x with e | ⟨-, a1, a2, a3, a4, a5⟩; · omega
    rcases w3t_cases h u L v x' y with e | ⟨-, b1, b2, b3, b4, b5, b6, -, b8⟩; · omega
    by_cases hxx : x = x'
    · subst hxx; exact tri_false h u hmax hk a1 b3 a4 b4 b6 a3
    · by_cases hxy : x = y
      · subst hxy; exact tri_false h u hmax hk hL a1 b1 a2 (s b4) b2
      · exact no_local_c5 h u hmax hk L x v y x' hL a1 a4 b3 b1 a2 a3 (s b6) (s b4) (s b2) (Ne.symm a5)
          (Ne.symm b5) hxy hxx b8
  have hW2 : ∑ x, w2t A u L v x ≤ 1 := sum_le_one (fun x => w2t A u L v x) h2 u3
  have hW3 : ∑ x, ∑ y, w3t A u L v x y ≤ 1 := sum2_le_one (fun x y => w3t A u L v x y) h3 u5
  have n2 : 0 ≤ ∑ x, w2t A u L v x := Finset.sum_nonneg (fun x _ => by rcases h2 x with e | e <;> omega)
  have n3 : 0 ≤ ∑ x, ∑ y, w3t A u L v x y :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => by rcases h3 x y with e | e <;> omega))
  by_cases hvL : v = L
  · subst hvL
    have z1 : A u v * A v v = 0 := by rw [h.loopless]; ring
    have z2 : ∑ x, w2t A u v v x = 0 := Finset.sum_eq_zero (fun x _ => by unfold w2t; simp)
    have z3 : ∑ x, ∑ y, w3t A u v v x y = 0 := by
      refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
      rcases w3t_cases h u v v x y with e | ⟨-, a1, a2, a3, a4, -, a6, -, -⟩
      · exact e
      · exact (tri_false h u hmax hk hL a1 a3 a2 a4 (s a6)).elim
    rw [z1, z2, z3]; simp
  · simp only [hvL, ite_false, zero_add]
    rcases h.binary u v with ev | ev
    · rw [ev, zero_mul, zero_add]
      by_cases hz2 : ∑ x, w2t A u L v x = 0
      · rw [hz2]; linarith
      · obtain ⟨x, hx1⟩ : ∃ x, w2t A u L v x = 1 := by
          by_contra hno
          simp only [not_exists] at hno
          exact hz2 (Finset.sum_eq_zero (fun x _ => (h2 x).resolve_right (hno x)))
        have z3 : ∑ x', ∑ y, w3t A u L v x' y = 0 :=
          Finset.sum_eq_zero (fun x' _ => Finset.sum_eq_zero (fun y _ =>
            (h3 x' y).resolve_right (fun h31 => u4 x x' y hx1 h31)))
        rw [z3]; linarith
    · rw [ev, one_mul]
      rcases h.binary L v with eL | eL
      · rw [eL, zero_add]
        by_cases hz2 : ∑ x, w2t A u L v x = 0
        · rw [hz2]; linarith
        · obtain ⟨x, hx1⟩ : ∃ x, w2t A u L v x = 1 := by
            by_contra hno
            simp only [not_exists] at hno
            exact hz2 (Finset.sum_eq_zero (fun x _ => (h2 x).resolve_right (hno x)))
          have z3 : ∑ x', ∑ y, w3t A u L v x' y = 0 :=
            Finset.sum_eq_zero (fun x' _ => Finset.sum_eq_zero (fun y _ =>
              (h3 x' y).resolve_right (fun h31 => u4 x x' y hx1 h31)))
          rw [z3]; linarith
      · -- `v ∼ L`: no other walk reaches `v`
        have z2 : ∑ x, w2t A u L v x = 0 := by
          refine Finset.sum_eq_zero (fun x _ => ?_)
          rcases w2t_cases h u L v x with e | ⟨-, a1, a2, a3, -, -⟩
          · exact e
          · exact (tri_false h u hmax hk hL a1 ev a2 a3 eL).elim
        have z3 : ∑ x, ∑ y, w3t A u L v x y = 0 := by
          refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
          rcases w3t_cases h u L v x y with e | ⟨-, a1, a2, a3, a4, a5, a6, a7, a8⟩
          · exact e
          · exact (no_local_c4 h u hmax hk L x y v hL a1 a3 a7 a2 a4 a6 (s eL) (Ne.symm a5)
              (Ne.symm a8)).elim
        rw [eL, z2, z3]; norm_num

omit hmax hk in
/-- A local vertex with a local neighbour has local degree at least 1. -/
theorem common_pos {v x : Fin 47} (hx : A u x = 1) (hxv : A x v = 1) : 1 ≤ common A u v := by
  unfold common
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin 47)), k ∉ ({x} : Finset (Fin 47)) → 0 ≤ A u k * A k v := by
    intro k _ _; rcases h.binary u k with e | e <;> rcases h.binary k v with f | f <;> rw [e, f] <;> norm_num
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {x}) hnn
  rw [Finset.sum_singleton, hx, hxv] at this
  linarith

omit hmax hk in
/-- `Σ_v A x v A u v [v ≠ L] = c_ux - A u L A L x`. -/
theorem inner_sum (L x : Fin 47) :
    ∑ v, A x v * A u v * (if v = L then 0 else 1) = common A u x - A u L * A L x := by
  have pt : ∀ v, A x v * A u v * (if v = L then (0 : ℤ) else 1) =
      A u v * A v x - (if v = L then A u v * A v x else 0) := by
    intro v; by_cases hv : v = L
    · simp [hv]
    · simp [hv, h.symm x v]; ring
  rw [Finset.sum_congr rfl (fun v _ => pt v), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rfl

/-- **The walk rule at a low cubic local vertex `L`**: `2 Σ_{x ∼ L} r_x + 2 #F + #B ≥ 5 + #I`. The walks of
length at most 3 from `L` (`walk_le_one`) number `22 - 3 R_1 - R_2` and reach at most the `17 - #I` local vertices
of positive local degree; and `R_1 + R_2 ≤ 2 #F + #B`. -/
theorem rule10 {L : Fin 47} (hL : A u L = 1) (hq : common A u L = 3) (hdL : deg A L < 17) :
    5 + ∑ v, A u v * (if common A u v = 0 then 1 else 0) ≤
      2 * ∑ x, A u x * A L x * (3 - common A u x) + 2 * ∑ v, A u v * (if common A u v = 1 then 1 else 0) +
        ∑ v, A u v * (if common A u v = 2 then 1 else 0) := by
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have qle : ∀ v, A u v = 1 → common A u v ≤ 3 := fun v e => h.red_cap u v e
  have qnn : ∀ v, 0 ≤ common A u v := fun v => q_nonneg h u v
  -- the walk terms vanish off `H` and at isolates
  have w2z : ∀ v x, (A u v = 0 ∨ common A u v = 0) → w2t A u L v x = 0 := by
    intro v x hv
    rcases w2t_cases h u L v x with e | ⟨-, a1, -, a3, a4, -⟩
    · exact e
    · rcases hv with hv | hv
      · rw [a4] at hv; norm_num at hv
      · have := common_pos h u a1 a3; omega
  have w3z : ∀ v x y, (A u v = 0 ∨ common A u v = 0) → w3t A u L v x y = 0 := by
    intro v x y hv
    rcases w3t_cases h u L v x y with e | ⟨-, -, -, a3, -, -, a6, a7, -⟩
    · exact e
    · rcases hv with hv | hv
      · rw [a7] at hv; norm_num at hv
      · have := common_pos h u a3 a6; omega
  have w1z : ∀ v, (A u v = 0 ∨ common A u v = 0) → A u v * A L v = 0 := by
    intro v hv
    rcases hv with hv | hv
    · rw [hv]; ring
    · rcases h.binary L v with e | e
      · rw [e]; ring
      · have := common_pos h u hL e; omega
  have hLq : ∀ v, (A u v = 0 ∨ common A u v = 0) → v ≠ L := by
    intro v hv e; subst e; rcases hv with hv | hv <;> omega
  -- (a) the walks reach at most the local vertices of positive degree
  have za : ∀ v, (if v = L then 1 else 0) + A u v * A L v + (∑ x, w2t A u L v x) + ∑ x, ∑ y, w3t A u L v x y ≤
      A u v - A u v * (if common A u v = 0 then 1 else 0) := by
    intro v
    by_cases hz : A u v = 0 ∨ common A u v = 0
    · rw [ite_eq_right (hLq v hz), w1z v hz, Finset.sum_eq_zero (fun x _ => w2z v x hz),
        Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => w3z v x y hz))]
      rcases hz with hz | hz
      · rw [hz]; norm_num
      · rcases h.binary u v with e | e <;> simp [e, hz]
    · push Not at hz
      obtain ⟨h1, h2⟩ := hz
      have e : A u v = 1 := (h.binary u v).resolve_left h1
      have hw := walk_le_one h u hmax hk hL hdL v
      rw [e] at hw ⊢
      rw [ite_eq_right h2]
      linarith
  -- (c) the weighted first two layers are at most `2 #F + #B`
  have zc : ∀ v, (A u v * A L v + ∑ x, w2t A u L v x) * (3 - common A u v) ≤
      A u v * (2 * (if common A u v = 1 then 1 else 0) + (if common A u v = 2 then 1 else 0)) := by
    intro v
    by_cases hz : A u v = 0 ∨ common A u v = 0
    · rw [w1z v hz, Finset.sum_eq_zero (fun x _ => w2z v x hz)]
      rcases hz with hz | hz
      · rw [hz]; norm_num
      · rcases h.binary u v with e | e <;> simp [e, hz]
    · push Not at hz
      obtain ⟨h1, h2⟩ := hz
      have e : A u v = 1 := (h.binary u v).resolve_left h1
      have hw := walk_le_one h u hmax hk hL hdL v
      have n3 : 0 ≤ ∑ x, ∑ y, w3t A u L v x y := Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => by
        rcases w3t_cases h u L v x y with e | e <;> omega))
      have n2 : 0 ≤ ∑ x, w2t A u L v x := Finset.sum_nonneg (fun x _ => by
        rcases w2t_cases h u L v x with e | e <;> omega)
      have hv0 : 0 ≤ (if v = L then (1 : ℤ) else 0) := by split_ifs <;> norm_num
      have hq3 := qle v e
      have hq1 : 1 ≤ common A u v := by have := qnn v; omega
      have hL01 := h.binary L v
      rw [e] at hw ⊢
      have hle : 1 * A L v + ∑ x, w2t A u L v x ≤ 1 := by linarith
      have hge : 0 ≤ 1 * A L v + ∑ x, w2t A u L v x := by rcases hL01 with f | f <;> rw [f] <;> linarith
      by_cases c1 : common A u v = 1
      · rw [ite_eq_left c1, ite_eq_right (by omega), c1]; linarith
      · by_cases c2 : common A u v = 2
        · rw [ite_eq_right c1, ite_eq_left c2, c2]; linarith
        · rw [ite_eq_right c1, ite_eq_right c2]
          have : common A u v = 3 := by omega
          rw [this]; norm_num
  -- the layer sums
  have I1 : ∑ v, A u v * A L v = 3 := by
    rw [← hq]; unfold common; exact Finset.sum_congr rfl (fun k _ => by rw [h.symm L k])
  have I1' : ∑ x, A u x * A L x * (common A u x - 1) = 6 - ∑ x, A u x * A L x * (3 - common A u x) := by
    have : ∀ x, A u x * A L x * (common A u x - 1) = 2 * (A u x * A L x) - A u x * A L x * (3 - common A u x) :=
      fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_sub_distrib, ← Finset.mul_sum, I1]; ring
  have I2 : ∑ v, ∑ x, w2t A u L v x = ∑ x, A u x * A L x * (common A u x - 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : ∀ v, w2t A u L v x = A u x * A L x * (A x v * A u v * (if v = L then 0 else 1)) := fun v => by
      unfold w2t; ring
    rw [Finset.sum_congr rfl (fun v _ => this v), ← Finset.mul_sum, inner_sum h u L x]
    rcases h.binary L x with e | e
    · rw [e]; ring
    · rw [e, hL]; ring
  have I2' : ∀ x, A u x * A L x * (∑ y, A x y * A u y * (if y = L then 0 else 1)) =
      A u x * A L x * (common A u x - 1) := by
    intro x; rw [inner_sum h u L x]; rcases h.binary L x with e | e
    · rw [e]; ring
    · rw [e, hL]; ring
  have I3 : ∑ v, ∑ x, ∑ y, w3t A u L v x y =
      ∑ x, A u x * A L x * ∑ y, A x y * A u y * (if y = L then 0 else 1) * (common A u y - 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have : ∀ v, w3t A u L v x y = (A u x * A L x * (A x y * A u y * (if y = L then 0 else 1))) *
        (A y v * A u v * (if v = x then 0 else 1)) := fun v => by unfold w3t; ring
    rw [Finset.sum_congr rfl (fun v _ => this v), ← Finset.mul_sum, inner_sum h u x y]
    rcases h.binary u x with e1 | e1
    · rw [e1]; ring
    · rcases h.binary x y with e2 | e2
      · rw [e2]; ring
      · rw [e1, e2]; ring
  set R1 := ∑ x, A u x * A L x * (3 - common A u x) with hR1
  set R2 := ∑ x, A u x * A L x * ∑ y, A x y * A u y * (if y = L then 0 else 1) * (3 - common A u y) with hR2
  have I3' : ∑ v, ∑ x, ∑ y, w3t A u L v x y = 2 * (6 - R1) - R2 := by
    rw [I3, ← I1', Finset.mul_sum, hR2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : ∀ y, A x y * A u y * (if y = L then (0 : ℤ) else 1) * (common A u y - 1) =
        2 * (A x y * A u y * (if y = L then 0 else 1)) -
          A x y * A u y * (if y = L then 0 else 1) * (3 - common A u y) := fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub,
      ← I2' x]
    ring
  have I2r : ∑ v, (∑ x, w2t A u L v x) * (3 - common A u v) = R2 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, hR2]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    unfold w2t; ring
  -- sum (a) and (c)
  have Sa := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => za v)
  have Sc := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => zc v)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    I1, I2, I3', I1'] at Sa
  have hdu : ∑ v, A u v = 17 := hk
  rw [hdu] at Sa
  simp only [add_mul, Finset.sum_add_distrib, I2r] at Sc
  have hR1' : ∑ v, A u v * A L v * (3 - common A u v) = R1 := rfl
  rw [hR1'] at Sc
  have hF : ∑ v, A u v * (2 * (if common A u v = 1 then (1 : ℤ) else 0) + (if common A u v = 2 then 1 else 0)) =
      2 * ∑ v, A u v * (if common A u v = 1 then 1 else 0) + ∑ v, A u v * (if common A u v = 2 then 1 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  linarith

/-! ### The rules of the word search on the colouring -/

omit h hmax hk in
/-- A symmetric double sum with zero diagonal is even. -/
theorem even_sym_sum {M : ℕ} (f : Fin M → Fin M → ℤ) (hs : ∀ x w, f x w = f w x) (h0 : ∀ x, f x x = 0) :
    Even (∑ x, ∑ w, f x w) := by
  have key : ∀ x w, f x w = (if x < w then f x w else 0) + (if w < x then f x w else 0) := by
    intro x w
    rcases lt_trichotomy x w with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · subst heq; simp [h0]
    · simp [hgt, not_lt.mpr hgt.le]
  have e2 : (∑ x, ∑ w, if w < x then f x w else 0) = ∑ x, ∑ w, if x < w then f x w else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => by rw [hs]))
  have : (∑ x, ∑ w, f x w) = (∑ x, ∑ w, if x < w then f x w else 0) + ∑ x, ∑ w, if w < x then f x w else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => key x w)
  rw [this, e2]
  exact ⟨_, rfl⟩

omit hmax in
/-- **The handshake in `H`**: `Σ_{x ∈ H} (3 - q_x)` is odd (`H` has 17 vertices). -/
theorem r_sum_odd : Odd (∑ x, A u x * (3 - common A u x)) := by
  have hev : Even (∑ x, ∑ w, A u x * A u w * A w x) := by
    apply even_sym_sum
    · intro x w; rw [h.symm w x]; ring
    · intro x; rw [h.loopless]; ring
  have he : (∑ x, A u x * (3 - common A u x)) = 3 * deg A u - ∑ x, ∑ w, A u x * A u w * A w x := by
    unfold deg common
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]; ring)
  rw [he, hk]
  obtain ⟨m, hm⟩ := hev
  rw [hm]
  exact ⟨25 - m, by ring⟩

omit hmax hk in
/-- Two distinct common red neighbours `y, w` of `o` and `x` give `c_ox ≥ 2`. -/
theorem common_ge_two {o x y w : Fin 47} (hoy : A o y = 1) (hyx : A y x = 1) (how : A o w = 1) (hwx : A w x = 1)
    (hne : y ≠ w) : 2 ≤ common A o x := by
  unfold common
  have hnn : ∀ v ∈ (Finset.univ : Finset (Fin 47)), v ∉ ({y, w} : Finset (Fin 47)) → 0 ≤ A o v * A v x := by
    intro v _ _; rcases h.binary o v with e | e <;> rcases h.binary v x with f | f <;> rw [e, f] <;> norm_num
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {y, w}) hnn
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hoy, hyx, how, hwx] at this
  linarith

omit hmax hk in
/-- A red edge `ox` with `c_ox ≥ 2` has a page other than a given page `y`. -/
theorem other_page {o x y : Fin 47} (hoy : A o y = 1) (hyx : A y x = 1) (hc : 2 ≤ common A o x) :
    ∃ z, z ≠ y ∧ A o z = 1 ∧ A z x = 1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hz : ∀ z ∈ Finset.univ.erase y, A o z * A z x = 0 := by
    intro z hz
    have hzy := Finset.ne_of_mem_erase hz
    rcases h.binary o z with e | e
    · rw [e]; ring
    · rcases h.binary z x with f | f
      · rw [f]; ring
      · exact absurd f (hno z hzy e)
  have hs := Finset.sum_erase_add (s := Finset.univ) (f := fun z => A o z * A z x) (Finset.mem_univ y)
  rw [Finset.sum_eq_zero hz, hoy, hyx] at hs
  unfold common at hc
  linarith

omit hmax hk in
/-- Two distinct local neighbours of a local vertex are not adjacent (no local triangle). -/
theorem pages_blue {x y z : Fin 47} (htri : ∀ a b c : Fin 47, trg A u a b c = 0) (hx : A u x = 1)
    (hy : A u y = 1) (hz : A u z = 1) (hxy : A x y = 1) (hxz : A x z = 1) : A y z = 0 := by
  rcases h.binary y z with e | e
  · exact e
  · exfalso
    have ht := htri x y z
    unfold trg at ht
    rw [hx, hy, hz, hxy, hxz, e] at ht
    norm_num at ht

/-- **The two-page bound at `u`**: a local vertex `x` with two distinct local neighbours `y, z` has loss at least
`r_x + r_y + r_z`. -/
theorem loss_ge {x y z : Fin 47} (hx : A u x = 1) (hy : A u y = 1) (hz : A u z = 1) (hxy : A x y = 1)
    (hxz : A x z = 1) (hne : y ≠ z) :
    (3 - common A u x) + (3 - common A u y) + (3 - common A u z) ≤ deg A u - deg A x := by
  have hyz := pages_blue h u (no_local_triangle h u hmax hk) hx hy hz hxy hxz
  obtain ⟨-, -, -, -, -, -, -, -, -, s⟩ := two_page_slack h hx hy hz hxy hxz hyz hne
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := two_page_slack h hx hy hz hxy hxz hyz hne
  rw [common_eq_cX h, common_eq_cX h, common_eq_cX h]
  push_cast at s a5
  linarith

/-- **A good vertex has only cubic local neighbours** (its edge to `u` is tight, so all spokes are). -/
theorem good_nbr {x y : Fin 47} (hg : Good A u x) (hy : A u y = 1) (hxy : A x y = 1) : common A u y = 3 := by
  obtain ⟨hx, hq, hd⟩ := hg
  have hyx : A y x = 1 := by rw [h.symm]; exact hxy
  obtain ⟨z, hzy, hz, hzx⟩ := other_page h hy hyx (by omega)
  have hxz : A x z = 1 := by rw [h.symm]; exact hzx
  have hyz := pages_blue h u (no_local_triangle h u hmax hk) hx hy hz hxy hxz
  have hcx : cX A u x = 3 := by rw [← common_eq_cX h]; exact hq
  obtain ⟨c1, -⟩ := tight_pair h hx hy hz hxy hxz hyz (Ne.symm hzy) hcx (by rw [hd, hk]; norm_num)
  rw [common_eq_cX h]; exact c1

omit hmax in
/-- **Two `F` of degree 17 are not adjacent** (the triangle identity on the triangle `u x y`, then the two-page bound at the maximum root
`x`). -/
theorem ff_rule {x y : Fin 47} (hx : A u x = 1) (hy : A u y = 1) (hqx : common A u x = 1)
    (hqy : common A u y = 1) (hxy : A x y = 1) (hdx : deg A x = 17) (hdy : deg A y = 17) : False := by
  have hc := tri_sum h u x y
  have hsym : ∀ a b : Fin 47, common A a b = common A b a := by
    intro a b; unfold common; exact Finset.sum_congr rfl (fun w _ => by rw [h.symm a w, h.symm w b]; ring)
  have hcxy : 2 ≤ common A x y := by
    push_cast at hc; linarith
  have hxu : A x u = 1 := by rw [h.symm]; exact hx
  obtain ⟨w, hwu, hxw, hwy⟩ := other_page h hxu hy hcxy
  have hyu : A y u = 1 := by rw [h.symm]; exact hy
  have hyw : A y w = 1 := by rw [h.symm]; exact hwy
  have huw : A u w = 0 := by
    rcases h.binary u w with e | e
    · exact e
    · exfalso
      have hwx : A w x = 1 := by rw [h.symm]; exact hxw
      have hyx : A y x = 1 := by rw [h.symm]; exact hxy
      have := common_ge_two h hy hyx e hwx (fun e' => by rw [e'] at hyw; rw [h.loopless] at hyw; norm_num at hyw)
      omega
  obtain ⟨-, -, -, -, -, -, -, -, -, s⟩ := two_page_slack h hxy hxu hxw hyu hyw huw (Ne.symm hwu)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := two_page_slack h hxy hxu hxw hyu hyw huw (Ne.symm hwu)
  have hcap := h.red_cap x y hxy
  rw [common_eq_cX h] at hcap
  have hq1 : cX A x u = 1 := by rw [← common_eq_cX h, hsym]; exact hqx
  push_cast at s a5
  linarith

/-- **The same-membership rule, inside**: a good vertex in a mask has at most one local neighbour in it. -/
theorem same_in {x y z w : Fin 47} (hg : Good A u x) (hy : A u y = 1) (hz : A u z = 1) (hxy : A x y = 1)
    (hxz : A x z = 1) (hne : y ≠ z) (hwu : w ≠ u) (huw : A u w = 0) (hxw : A x w = 1) : A y w = 0 ∨ A z w = 0 :=
  tight_same_in h hg.1 hy hz hxy hxz (pages_blue h u (no_local_triangle h u hmax hk) hg.1 hy hz hxy hxz) hne
    (by rw [← common_eq_cX h]; exact hg.2.1) (by rw [hg.2.2, hk]; norm_num) hwu huw hxw

/-- **The same-membership rule, outside**: a good vertex outside a mask has at most one local
neighbour outside it. -/
theorem same_out {x y z w : Fin 47} (hg : Good A u x) (hy : A u y = 1) (hz : A u z = 1) (hxy : A x y = 1)
    (hxz : A x z = 1) (hne : y ≠ z) (huw : A u w = 0) (hxw : A x w = 0) : A y w = 1 ∨ A z w = 1 :=
  tight_same_out h hg.1 hy hz hxy hxz (pages_blue h u (no_local_triangle h u hmax hk) hg.1 hy hz hxy hxz) hne
    (by rw [← common_eq_cX h]; exact hg.2.1) (by rw [hg.2.2, hk]; norm_num) huw hxw

end K17

end LeapsInBounds.Proofs.BookRamseyRow4
