module

public import LeapsInBounds.Proofs.BookRamseyRow4.Tables
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Cost
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4K5
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Tree

@[expose] public section

/-!
# `R(B_4, B_12) ≤ 32`

In a colouring of `K_32` with no red `B_4` and no blue `B_12`, the Goodman budget and the maximum-degree screen leave
a vertex `u` of maximum red degree `13` (`retained12`). That degree is excluded by the local lemmas at `u` (`no_k13_12`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

/-! ### The classes of vertices of `H` at `(4, 12)@32`, `k = 13` -/

/-- Good: cubic in `H` and of degree `13`. -/
def gd12 (A : Fin 32 → Fin 32 → ℤ) (u v : Fin 32) : ℤ := if cX A u v = 3 ∧ deg A v = 13 then 1 else 0
/-- Low cubic: cubic in `H` and of degree below `13`. -/
def lc12 (A : Fin 32 → Fin 32 → ℤ) (u v : Fin 32) : ℤ := if cX A u v = 3 ∧ deg A v < 13 then 1 else 0
/-- Local degree `j`. -/
def iq12 (A : Fin 32 → Fin 32 → ℤ) (u : Fin 32) (j : ℤ) (v : Fin 32) : ℤ := if cX A u v = j then 1 else 0

/-- The retained degree `k = 13` is impossible. -/
theorem no_k13_12 {A : Fin 32 → Fin 32 → ℤ} (h : Avoiding 3 (12 - 1) A) (u : Fin 32) (hmax : ∀ v, deg A v ≤ deg A u)
    (hk : deg A u = 13) : False := by
  classical
  have hq3 : ∀ x, A u x = 1 → cX A u x ≤ 3 := fun x hx => by
    have := h.red_cap u x hx; rwa [common_eq_cX h] at this
  have hq0 : ∀ x, 0 ≤ cX A u x := fun x => sum_nonneg (fun w _ => mul_nonneg (A_nonneg h u w) (A_nonneg h x w))
  have hd : ∀ x, deg A x ≤ 13 := fun x => hk ▸ hmax x
  have hu01 : ∀ x, A u x = 0 ∨ A u x = 1 := h.binary u
  have hdu : ∑ x, A u x = 13 := hk
  -- the cost row at `t = 6`: cost `(3 - q)(6 - q) + 2(6 - q)a`, budget `54`
  have cr : ∑ x, A u x * ((3 - cX A u x) * (6 - cX A u x) + 2 * (6 - cX A u x) * (13 - deg A x)) ≤ 54 := by
    have c0 := cost_row 12 h u 6 (by omega)
    rw [hk] at c0
    have e : ∀ x, A u x * costC 12 ((32 : ℕ) : ℤ) 13 6 (common A u x) (13 - deg A x) =
        A u x * ((3 - cX A u x) * (6 - cX A u x) + 2 * (6 - cX A u x) * (13 - deg A x)) := by
      intro x; rw [common_eq_cX h]; unfold costC; push_cast; ring
    have w : W 12 ((32 : ℕ) : ℤ) 13 6 3 13 = 54 := by unfold W; norm_num
    rw [sum_congr rfl (fun x _ => e x), w] at c0
    exact c0
  -- the total loss `X ≤ 9`
  have hX : 6 * ∑ x, A u x * (13 - deg A x) ≤ 54 := by
    have pt : ∀ x, 6 * (A u x * (13 - deg A x)) ≤
        A u x * ((3 - cX A u x) * (6 - cX A u x) + 2 * (6 - cX A u x) * (13 - deg A x)) := by
      intro x
      rcases hu01 x with e | e
      · rw [e]; simp
      · rw [e]
        have q3 := hq3 x e; have q0 := hq0 x; have d := hd x
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 3 - cX A u x) (by linarith : (0 : ℤ) ≤ 6 - cX A u x),
          mul_nonneg (by linarith : (0 : ℤ) ≤ 3 - cX A u x) (by linarith : (0 : ℤ) ≤ 13 - deg A x)]
    have := sum_le_sum (fun x (_ : x ∈ univ) => pt x)
    rw [← mul_sum] at this
    linarith
  have aN : ∀ v, 0 ≤ A u v * (13 - deg A v) := fun v => mul_nonneg (A_nonneg h u v) (by linarith [hd v])
  -- step 1: no `K_4` in `H` (a red `K_5` with `u`)
  have noK4 : ∀ w1 w2 w3 w4, A u w1 = 1 → A u w2 = 1 → A u w3 = 1 → A u w4 = 1 → A w1 w2 = 1 → A w1 w3 = 1 →
      A w1 w4 = 1 → A w2 w3 = 1 → A w2 w4 = 1 → A w3 w4 = 1 → False := by
    intro w1 w2 w3 w4 h1 h2 h3 h4 e12 e13 e14 e23 e24 e34
    have k5 := k5_sum h h1 h2 h3 h4 e12 e13 e14 e23 e24 e34
    rw [hk] at k5; push_cast at k5
    have sub : ({w1, w2, w3, w4} : Finset (Fin 32)) ⊆ univ := subset_univ _
    have s := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => aN v)
    rw [sum_insert (by simp [red_ne h e12, red_ne h e13, red_ne h e14]),
      sum_insert (by simp [red_ne h e23, red_ne h e24]), sum_insert (by simp [red_ne h e34]), sum_singleton,
      h1, h2, h3, h4] at s
    linarith
  -- step 2: a good vertex has independent pages, all cubic
  have tight : ∀ x, deg A x = 13 → deg A u + deg A x = 12 + 14 := fun x hx => by rw [hk, hx]; norm_num
  have goodInd : ∀ x, A u x = 1 → cX A u x = 3 → deg A x = 13 →
      ∀ p q, A u p = 1 → A u q = 1 → A x p = 1 → A x q = 1 → A p q = 0 := by
    intro x hux hq hdx
    obtain ⟨p1, p2, p3, u1, x1, u2, x2, u3, x3, n12, n13, n23, hall⟩ := pages3 h hq
    have ht := tight x hdx
    have key : ∀ {a c d : Fin 32}, A u a = 1 → A x a = 1 → A u c = 1 → A x c = 1 → A u d = 1 → A x d = 1 →
        d ≠ a → d ≠ c → A a c = 1 → False := by
      intro a c d ua xa uc xc ud xd da dc ac
      have da1 := tight_pages_closed h hux ua uc ud xa xc xd ac da hq ht
      have ca : A c a = 1 := by rw [h.symm]; exact ac
      have dc1 := tight_pages_closed h hux uc ua ud xc xa xd ca dc hq ht
      exact noK4 x a c d hux ua uc ud xa xc xd ac (by rw [h.symm]; exact da1) (by rw [h.symm]; exact dc1)
    intro p q up uq xp xq
    rcases h.binary p q with e | e
    · exact e
    · exfalso
      rcases hall p up xp with hp | hp | hp <;> rcases hall q uq xq with hq' | hq' | hq' <;>
        rw [hp, hq'] at e <;>
        first
        | (rw [h.loopless] at e; norm_num at e)
        | exact key u1 x1 u2 x2 u3 x3 (Ne.symm n13) (Ne.symm n23) e
        | exact key u2 x2 u1 x1 u3 x3 (Ne.symm n23) (Ne.symm n13) e
        | exact key u1 x1 u3 x3 u2 x2 (Ne.symm n12) n23 e
        | exact key u3 x3 u1 x1 u2 x2 n23 (Ne.symm n12) e
        | exact key u2 x2 u3 x3 u1 x1 n12 n13 e
        | exact key u3 x3 u2 x2 u1 x1 n13 n12 e
  have goodCub : ∀ x, A u x = 1 → cX A u x = 3 → deg A x = 13 → ∀ v, A u v = 1 → A x v = 1 → cX A u v = 3 := by
    intro x hux hq hdx v uv xv
    obtain ⟨p1, p2, p3, u1, x1, u2, x2, u3, x3, n12, n13, n23, hall⟩ := pages3 h hq
    have ind := goodInd x hux hq hdx
    have ht := tight x hdx
    obtain ⟨c1, c2, -⟩ := tight_pair h hux u1 u2 x1 x2 (ind p1 p2 u1 u2 x1 x2) n12 hq ht
    obtain ⟨-, c3, -⟩ := tight_pair h hux u1 u3 x1 x3 (ind p1 p3 u1 u3 x1 x3) n13 hq ht
    rcases hall v uv xv with hv | hv | hv <;> rw [hv] <;> assumption
  -- step 3: good vertices are pairwise nonadjacent (`B_4 = -4`, `B_5 = -2`)
  have hn4 : ∀ D, cycB 12 ((32 : ℕ) : ℤ) (deg A u) 4 D 1 < 0 := by
    intro D; rw [hk]; unfold cycB; push_cast; linarith
  have hn5 : ∀ D, cycB 12 ((32 : ℕ) : ℤ) (deg A u) 5 D 2 < 0 := by
    intro D; rw [hk]; unfold cycB; push_cast; linarith
  have goodNA : ∀ x y, A u x = 1 → cX A u x = 3 → deg A x = 13 → A u y = 1 → cX A u y = 3 → deg A y = 13 →
      A x y = 0 := by
    intro x y ux qx dx uy qy dy
    rcases h.binary x y with e | e
    · exact e
    · have := double_tree_card h ux uy e qx qy (goodCub x ux qx dx) (goodCub y uy qy dy) (goodInd x ux qx dx)
        (goodInd y uy qy dy) hn4 hn5
      omega
  have nbrLc : ∀ v w, A u v = 1 → cX A u v = 3 → deg A v = 13 → A u w = 1 → A v w = 1 → lc12 A u w = 1 := by
    intro v w uv qv dv uw vw
    have qw := goodCub v uv qv dv w uw vw
    have dw : deg A w < 13 := by
      rcases lt_or_eq_of_le (hd w) with l | l
      · exact l
      · exfalso; have := goodNA v w uv qv dv uw qw l; rw [this] at vw; norm_num at vw
    simp [lc12, qw, dw]
  -- the double count: at most as many good vertices as low cubic ones
  have g01 : ∀ v, 0 ≤ gd12 A u v ∧ gd12 A u v ≤ 1 := fun v => by unfold gd12; split_ifs <;> norm_num
  have hgl : ∑ v, A u v * gd12 A u v ≤ ∑ v, A u v * lc12 A u v := by
    have S1 : ∀ v, A u v * gd12 A u v * (∑ w, A u w * A v w * lc12 A u w) = 3 * (A u v * gd12 A u v) := by
      intro v
      rcases hu01 v with e | e
      · rw [e]; ring
      by_cases g : cX A u v = 3 ∧ deg A v = 13
      · have g1 : gd12 A u v = 1 := by simp [gd12, g]
        have : ∑ w, A u w * A v w * lc12 A u w = ∑ w, A u w * A v w := sum_congr rfl (fun w _ => by
          rcases hu01 w with a | a
          · rw [a]; ring
          rcases h.binary v w with c | c
          · rw [c]; ring
          rw [a, c, nbrLc v w e g.1 g.2 a c]; ring)
        rw [this, g1, e]
        have : ∑ w, A u w * A v w = 3 := g.1
        rw [this]; ring
      · have g0 : gd12 A u v = 0 := by simp [gd12, g]
        rw [g0]; ring
    have S2 : ∀ w, A u w * lc12 A u w * (∑ v, A u v * gd12 A u v * A v w) ≤ 3 * (A u w * lc12 A u w) := by
      intro w
      rcases hu01 w with e | e
      · rw [e]; simp
      by_cases l : cX A u w = 3 ∧ deg A w < 13
      · have l1 : lc12 A u w = 1 := by simp [lc12, l]
        rw [e, l1]
        have b1 : ∑ v, A u v * gd12 A u v * A v w ≤ ∑ v, A u v * A w v := sum_le_sum (fun v _ => by
          rw [h.symm v w]
          have := g01 v
          rcases hu01 v with a | a <;> rcases h.binary w v with c | c <;> rw [a, c] <;> nlinarith)
        have : ∑ v, A u v * A w v = 3 := l.1
        linarith
      · have l0 : lc12 A u w = 0 := by simp [lc12, l]
        rw [l0]; simp
    have tot : ∑ v, ∑ w, A u v * gd12 A u v * (A u w * A v w * lc12 A u w) =
        ∑ w, ∑ v, A u w * lc12 A u w * (A u v * gd12 A u v * A v w) := by
      rw [sum_comm]; apply sum_congr rfl; intro w _; apply sum_congr rfl; intro v _; ring
    simp only [← mul_sum] at tot
    rw [sum_congr rfl (fun v _ => S1 v)] at tot
    have := sum_le_sum (fun w (_ : w ∈ univ) => S2 w)
    rw [← tot, ← mul_sum, ← mul_sum] at this
    linarith
  -- the partition of `H` into classes
  have part : ∀ v, A u v * (gd12 A u v + lc12 A u v + iq12 A u 2 v + iq12 A u 1 v + iq12 A u 0 v) = A u v := by
    intro v
    rcases hu01 v with e | e
    · rw [e]; ring
    rw [e]
    have q3 := hq3 v e; have q0 := hq0 v; have d := hd v
    have : cX A u v = 0 ∨ cX A u v = 1 ∨ cX A u v = 2 ∨ cX A u v = 3 := by omega
    rcases this with c | c | c | c
    · simp only [gd12, lc12, iq12, c]; norm_num
    · simp only [gd12, lc12, iq12, c]; norm_num
    · simp only [gd12, lc12, iq12, c]; norm_num
    · simp only [gd12, lc12, iq12, c]; norm_num; split_ifs <;> omega
  -- step 4: no triangle in `H`
  have noTri : ∀ x y z, A u x = 1 → A u y = 1 → A u z = 1 → A x y = 1 → A x z = 1 → A y z = 1 → False := by
    intro x y z ux uy uz exy exz eyz
    have k4 := k4_sum h ux uy uz exy exz eyz
    rw [hk] at k4; push_cast at k4
    -- costs: at least `6a`, and `4` more off the cubic vertices
    have cpt : ∀ v, 6 * (A u v * (13 - deg A v)) + 4 * (A u v * iq12 A u 2 v) + 4 * (A u v * iq12 A u 1 v) +
        4 * (A u v * iq12 A u 0 v) ≤
        A u v * ((3 - cX A u v) * (6 - cX A u v) + 2 * (6 - cX A u v) * (13 - deg A v)) := by
      intro v
      rcases hu01 v with e | e
      · rw [e]; simp
      rw [e]
      have q3 := hq3 v e; have q0 := hq0 v; have d := hd v
      have : cX A u v = 0 ∨ cX A u v = 1 ∨ cX A u v = 2 ∨ cX A u v = 3 := by omega
      rcases this with c | c | c | c <;> simp only [iq12, c] <;> norm_num <;> nlinarith
    -- the low cubic vertices: `lc ≤ a`, and the triangle carries loss `≥ 6`
    have lpt : ∀ v, 0 ≤ A u v * (13 - deg A v) - A u v * lc12 A u v := by
      intro v
      rcases hu01 v with e | e
      · rw [e]; simp
      rw [e]; unfold lc12; split_ifs with c
      · linarith [c.2]
      · linarith [hd v]
    have lc1 : ∀ v, lc12 A u v ≤ 1 := fun v => by unfold lc12; split_ifs <;> norm_num
    have sub : ({x, y, z} : Finset (Fin 32)) ⊆ univ := subset_univ _
    have s := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => lpt v)
    rw [sum_insert (by simp [red_ne h exy, red_ne h exz]), sum_insert (by simp [red_ne h eyz]), sum_singleton,
      ux, uy, uz] at s
    have c1 := sum_le_sum (fun v (_ : v ∈ univ) => cpt v)
    have p1 := sum_congr rfl (fun v (_ : v ∈ univ) => part v)
    simp only [sum_add_distrib, ← mul_sum] at c1
    simp only [sum_sub_distrib] at s
    simp only [mul_add, sum_add_distrib] at p1
    rw [hdu] at p1
    linarith [lc1 x, lc1 y, lc1 z]
  -- step 5: a vertex of local degree 2 has loss `≥ 1` (the two-page bound); the costs leave one exceptional vertex
  have deg2low : ∀ x, A u x = 1 → cX A u x = 2 → deg A x ≤ 12 := by
    intro x ux qx
    obtain ⟨y, z, uy, xy, uz, xz, yz⟩ := pages2 h qx
    have hyz : A y z = 0 := by
      rcases h.binary y z with e | e
      · exact e
      · exact (noTri x y z ux uy uz xy xz e).elim
    have tb := two_page_bound 12 h ux uy uz xy xz hyz yz
    rw [common_eq_cX h, common_eq_cX h, common_eq_cX h, qx, hk] at tb
    linarith [hq3 y uy, hq3 z uz]
  have cpt5 : ∀ v, 6 * (A u v * lc12 A u v) + 12 * (A u v * iq12 A u 2 v) + 10 * (A u v * iq12 A u 1 v) +
      18 * (A u v * iq12 A u 0 v) ≤
      A u v * ((3 - cX A u v) * (6 - cX A u v) + 2 * (6 - cX A u v) * (13 - deg A v)) := by
    intro v
    rcases hu01 v with e | e
    · rw [e]; simp
    rw [e]
    have q3 := hq3 v e; have q0 := hq0 v; have d := hd v
    have : cX A u v = 0 ∨ cX A u v = 1 ∨ cX A u v = 2 ∨ cX A u v = 3 := by omega
    rcases this with c | c | c | c
    · simp only [lc12, iq12, c]; norm_num; linarith
    · simp only [lc12, iq12, c]; norm_num; linarith
    · have := deg2low v e c; simp only [lc12, iq12, c]; norm_num; linarith
    · simp only [lc12, iq12, c]; norm_num; split_ifs <;> linarith
  have hsh : ∀ v, A u v * cX A u v = 3 * (A u v * gd12 A u v) + 3 * (A u v * lc12 A u v) +
      2 * (A u v * iq12 A u 2 v) + A u v * iq12 A u 1 v := by
    intro v
    rcases hu01 v with e | e
    · rw [e]; ring
    rw [e]
    have q3 := hq3 v e; have q0 := hq0 v; have d := hd v
    have : cX A u v = 0 ∨ cX A u v = 1 ∨ cX A u v = 2 ∨ cX A u v = 3 := by omega
    rcases this with c | c | c | c
    · simp only [gd12, lc12, iq12, c]; norm_num
    · simp only [gd12, lc12, iq12, c]; norm_num
    · simp only [gd12, lc12, iq12, c]; norm_num
    · simp only [gd12, lc12, iq12, c]; norm_num; split_ifs <;> omega
  have iqn : ∀ j v, 0 ≤ A u v * iq12 A u j v := fun j v =>
    mul_nonneg (A_nonneg h u v) (by unfold iq12; split_ifs <;> norm_num)
  have T := sum_congr rfl (fun v (_ : v ∈ univ) => part v)
  simp only [mul_add, sum_add_distrib] at T
  rw [hdu] at T
  have C := sum_le_sum (fun v (_ : v ∈ univ) => cpt5 v)
  simp only [sum_add_distrib, ← mul_sum] at C
  have Hs := sum_congr rfl (fun v (_ : v ∈ univ) => hsh v)
  simp only [sum_add_distrib, ← mul_sum] at Hs
  obtain ⟨r, hr⟩ := local_even h u
  have n2 : 0 ≤ ∑ v, A u v * iq12 A u 2 v := sum_nonneg (fun v _ => iqn 2 v)
  have n1 : 0 ≤ ∑ v, A u v * iq12 A u 1 v := sum_nonneg (fun v _ => iqn 1 v)
  have n0 : 0 ≤ ∑ v, A u v * iq12 A u 0 v := sum_nonneg (fun v _ => iqn 0 v)
  have ng : 0 ≤ ∑ v, A u v * gd12 A u v := sum_nonneg (fun v _ => mul_nonneg (A_nonneg h u v) (g01 v).1)
  have key : ∑ v, A u v * iq12 A u 2 v + ∑ v, A u v * iq12 A u 1 v + ∑ v, A u v * iq12 A u 0 v = 1 ∧
      5 ≤ ∑ v, A u v * gd12 A u v := by
    have C' := le_trans C cr
    clear * - T C' Hs hr hgl n2 n1 n0 ng
    generalize ∑ v, A u v * gd12 A u v = G at *
    generalize ∑ v, A u v * lc12 A u v = L at *
    generalize ∑ v, A u v * iq12 A u 2 v = S2 at *
    generalize ∑ v, A u v * iq12 A u 1 v = S1 at *
    generalize ∑ v, A u v * iq12 A u 0 v = S0 at *
    generalize ∑ v, A u v * cX A u v = Q at *
    have b : 9 * S2 + 7 * S1 + 15 * S0 ≤ 15 := by linarith
    have b0 : S0 ≤ 1 := by linarith
    have b2 : S2 ≤ 1 := by linarith
    have b1 : S1 ≤ 2 := by linarith
    interval_cases S0 <;> interval_cases S2 <;> interval_cases S1 <;> omega
  have so : ∑ v, A u v * (iq12 A u 2 v + iq12 A u 1 v + iq12 A u 0 v) = 1 := by
    simp only [mul_add, sum_add_distrib]; exact key.1
  have hg5 := key.2
  -- step 6: a good vertex `g`, and the exceptional vertex `e0`
  obtain ⟨gv, -, hgv⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ v, A u v * gd12 A u v ≠ 0 by omega)
  have ug : A u gv = 1 := by
    rcases hu01 gv with e | e
    · rw [e] at hgv; simp at hgv
    · exact e
  have gg : cX A u gv = 3 ∧ deg A gv = 13 := by
    by_contra c
    have : gd12 A u gv = 0 := by simp [gd12, c]
    rw [this] at hgv; simp at hgv
  obtain ⟨e0, -, he0⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ v, A u v * (iq12 A u 2 v + iq12 A u 1 v + iq12 A u 0 v) ≠ 0 by omega)
  have ue : A u e0 = 1 := by
    rcases hu01 e0 with e | e
    · rw [e] at he0; simp at he0
    · exact e
  have qe : cX A u e0 < 3 := by
    by_contra c
    have : cX A u e0 = 3 := le_antisymm (hq3 e0 ue) (not_lt.mp c)
    simp [iq12, this] at he0
  have uniq : ∀ v, v ≠ e0 → A u v = 1 → cX A u v < 3 → False := by
    intro v ve uv qv
    have pt1 : ∀ w, 0 ≤ A u w * (iq12 A u 2 w + iq12 A u 1 w + iq12 A u 0 w) := fun w =>
      mul_nonneg (A_nonneg h u w) (by unfold iq12; split_ifs <;> norm_num)
    have one : ∀ w, A u w = 1 → cX A u w < 3 → A u w * (iq12 A u 2 w + iq12 A u 1 w + iq12 A u 0 w) = 1 := by
      intro w uw qw
      rw [uw]
      have := hq0 w
      have : cX A u w = 0 ∨ cX A u w = 1 ∨ cX A u w = 2 := by omega
      rcases this with c | c | c <;> simp [iq12, c]
    have sub : ({v, e0} : Finset (Fin 32)) ⊆ univ := subset_univ _
    have s := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => pt1 w)
    rw [sum_insert (by simp [ve]), sum_singleton, one v uv qv, one e0 ue qe] at s
    omega
  -- the final tree at a page of `g` that is not adjacent to `e0` (girth `≥ 6`)
  have triF : ∀ x, A u x = 1 → ∀ p q, A u p = 1 → A u q = 1 → A x p = 1 → A x q = 1 → A p q = 0 := by
    intro x ux p q up uq xp xq
    rcases h.binary p q with e | e
    · exact e
    · exact (noTri x p q ux up uq xp xq e).elim
  have fin : ∀ y, A u y = 1 → A gv y = 1 → A y e0 = 0 → False := by
    intro y uy gy ye
    have qy := goodCub gv ug gg.1 gg.2 y uy gy
    have cuby : ∀ v, A u v = 1 → A y v = 1 → cX A u v = 3 := by
      intro v uv yv
      by_contra hne
      have hlt : cX A u v < 3 := lt_of_le_of_ne (hq3 v uv) hne
      by_cases ve : v = e0
      · rw [ve, ye] at yv; norm_num at yv
      · exact uniq v ve uv hlt
    have := double_tree_card h ug uy gy gg.1 qy (goodCub gv ug gg.1 gg.2) cuby (triF gv ug) (triF y uy) hn4 hn5
    omega
  obtain ⟨y1, y2, y3, u1, x1, u2, x2, u3, x3, n12, n13, n23, -⟩ := pages3 h gg.1
  rcases h.binary y1 e0 with a1 | a1
  · exact fin y1 u1 x1 a1
  rcases h.binary y2 e0 with a2 | a2
  · exact fin y2 u2 x2 a2
  rcases h.binary y3 e0 with a3 | a3
  · exact fin y3 u3 x3 a3
  -- otherwise `e0` has the three `H`-neighbours `y1, y2, y3`
  have sub : ({y1, y2, y3} : Finset (Fin 32)) ⊆ univ := subset_univ _
  have s := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => mul_nonneg (A_nonneg h u w) (A_nonneg h e0 w))
  rw [sum_insert (by simp [n12, n13]), sum_insert (by simp [n23]), sum_singleton, u1, u2, u3, h.symm e0 y1, a1,
    h.symm e0 y2, a2, h.symm e0 y3, a3] at s
  have : cX A u e0 = ∑ w, A u w * A e0 w := rfl
  linarith

theorem book_ramsey_4_12_upper : LeapsInBounds.BookRamsey.UpperBound 4 12 32 := by
  refine upperBound_of_no_avoiding (r := 3) (b := 11) (by norm_num) (by norm_num) ?_
  intro A h
  have h' : Avoiding 3 (12 - 1) A := by simpa using h
  obtain ⟨u, hmax, hk⟩ := retained12 h'
  exact no_k13_12 h' u hmax hk

end LeapsInBounds.Proofs.BookRamseyRow4
