module

public import LeapsInBounds.Proofs.CubicGirth
public import LeapsInBounds.Proofs.CubicJorgensen
import Mathlib.Tactic

/-!
# Cubic graphs of defect 4: the setting

`Def4 G D`: `G` is connected and cubic, every two vertices are within distance `D ≥ 5`, and `G` has
`M(3, D) - 4 = 3 · 2^D - 6` vertices (Miller and Pineda-Villavicencio 2009 show there is none).
Each vertex has `4` repeats (`budget_eq`); the layers give uniqueness of walks up to `D - 2`, and the
loss at layer `D - 2` is `F (D - 1) ∈ {0, 1}`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cubic graph of diameter at most `D ≥ 5` with `M(3, D) - 4` vertices. -/
structure Def4 (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Prop where
  conn : G.Connected
  cubic : IsCubic G
  diam : ∀ x w, G.dist x w ≤ D
  card : (Fintype.card V : ℤ) = 3 * 2 ^ D - 6
  five_le : 5 ≤ D

/-! ### Generic tools -/

/-- A cubic vertex has a third neighbour besides two given ones. -/
theorem third_nb (hcub : IsCubic G) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ w, G.Adj v w ∧ w ≠ a ∧ w ≠ b := by
  have hcard : #((G.neighborFinset v).erase a |>.erase b) = 1 := by
    rw [card_erase_of_mem (by simp [hb, Ne.symm hab]), card_erase_of_mem (by simpa using ha),
      card_neighborFinset_eq_degree, hcub v]
  obtain ⟨w, hw⟩ := card_eq_one.mp hcard
  have : w ∈ ((G.neighborFinset v).erase a).erase b := by rw [hw]; exact mem_singleton_self w
  simp only [mem_erase, mem_neighborFinset] at this
  exact ⟨w, this.2.2, this.2.1, this.1⟩

/-- **Route.** Let `u ~ x` and `d(x, v) = D`, and suppose no walk of length `≤ D` from `x` to `v`
starts with `u`. Since `d(u, v) ≤ D`, `v` has a neighbour `z` reached from `x` by a walk of length `D`
starting with `u`. -/
theorem route (hc : G.Connected) {x u v : V} (hxu : G.Adj x u) {D : ℕ} (hD : 1 ≤ D)
    (hdv : G.dist x v = D) (hdiam : G.dist u v ≤ D)
    (hno : ∀ j W, W ∈ nbw G x j → j ≤ D → W.headD x = v → firstStep W ≠ some u) :
    ∃ z Z, G.Adj v z ∧ Z ∈ nbw G x D ∧ Z.headD x = z ∧ firstStep Z = some u := by
  obtain ⟨P, hP, hPe, -⟩ := exists_nbw_of_dist hc u (G.dist u v) v rfl
  set ℓ := G.dist u v
  have hℓ1 : 1 ≤ ℓ := by
    by_contra h0
    have h0' : ℓ = 0 := by omega
    rw [h0', mem_nbw_zero] at hP
    rw [hP] at hPe
    simp only [List.headD_cons] at hPe
    have hst : [u, x] ∈ nbw G x 1 :=
      mem_nbw_succ.mpr ⟨u, [x], rfl, mem_nbw_zero.mpr rfl, by simpa using hxu, by simp⟩
    exact hno 1 [u, x] hst hD (by simpa using hPe) (by simp [firstStep])
  have hPf : firstStep P ≠ some x := by
    intro hfx
    obtain ⟨s, hs, hPd, hPde⟩ := dropLast_mem_nbw (show P ∈ nbw G u (ℓ - 1 + 1) by
      rwa [show ℓ - 1 + 1 = ℓ by omega])
    rw [hfx, Option.some.injEq] at hs
    subst hs
    have := dist_head_le hc hPd
    rw [hPde, hPe] at this
    omega
  obtain ⟨hQ, hQe, hQf, -⟩ := prepend_step hxu hP (fun _ => hPf)
  have hℓD : ℓ = D := by
    by_contra hne
    exact hno (ℓ + 1) _ hQ (by omega) (by rw [hQe, hPe]) hQf
  rw [hℓD] at hQ
  obtain ⟨hZ, hZe⟩ := prefix_mem_nbw hQ (show D ≤ D + 1 by omega)
  refine ⟨pos x (P.dropLast ++ [u, x]) D, _, ?_, hZ, hZe, ?_⟩
  · have := adj_pos hQ (show D < D + 1 by omega)
    rw [pos_length hQ, hQe, hPe] at this
    exact this.symm
  · rw [firstStep_prefix hQ (by omega) (by omega), hQf]

/-- Arcs from `C a` in both directions. -/
theorem arcs_at {n : ℕ} (hn : 3 ≤ n) {C : ZMod n → V} (hC : IsCycleMap G n C) (a : ZMod n) (k : ℕ) :
    arc (fun j => C (a + j)) 0 k ∈ nbw G (C a) k ∧ arc (fun j => C (a + -j)) 0 k ∈ nbw G (C a) k ∧
    (arc (fun j => C (a + j)) 0 k).headD (C a) = C (a + k) ∧
    (arc (fun j => C (a + -j)) 0 k).headD (C a) = C (a - k) ∧
    (1 ≤ k → firstStep (arc (fun j => C (a + j)) 0 k) = some (C (a + 1))) ∧
    (1 ≤ k → firstStep (arc (fun j => C (a + -j)) 0 k) = some (C (a - 1))) := by
  have hf := hC.shift a
  have hb := hf.reflect
  have hA := arc_mem_nbw hn hf 0 k
  have hB := arc_mem_nbw hn hb 0 k
  simp only [neg_zero, add_zero] at hA hB
  refine ⟨hA, hB, ?_, ?_, fun hk => ?_, fun hk => ?_⟩
  · rw [headD_arc, zero_add]
  · rw [headD_arc, zero_add, sub_eq_add_neg]
  · rw [firstStep_arc hn hf 0 hk, zero_add]
  · rw [firstStep_arc hn hb 0 hk, zero_add, sub_eq_add_neg]

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

theorem budget (x : V) (W : Finset V) : ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) ≤ 4 := by
  have := sum_mult_sub_one_le h.conn h.cubic x D (h.diam x) W
  rw [h.card] at this
  linarith

theorem budget_eq (x : V) : ∑ w, ((mult (G := G) x D w : ℤ) - 1) = 4 := by
  have hT : (#(nbwLE G x D) : ℤ) = 3 * 2 ^ D - 2 := by
    rw [card_nbwLE h.cubic]
    have : 2 ≤ 3 * 2 ^ D := by have := Nat.one_le_two_pow (n := D); omega
    push_cast [this]; ring
  have hfib : (#(nbwLE G x D) : ℤ) = ∑ w : V, (mult (G := G) x D w : ℤ) := by
    rw [card_eq_sum_card_fiberwise (f := fun l => l.headD x) (t := univ) (fun _ _ => mem_univ _)]
    push_cast; rfl
  rw [sum_sub_distrib, ← hfib, hT, sum_const, card_univ, nsmul_eq_mul, mul_one, h.card]
  ring

/-- The layer facts at `x` (`D = m + 3`). -/
theorem layers (x : V) (m : ℕ) (hm : D = m + 3) :
    S (G := G) x (m + 1) = 0 ∧ (∀ j, 1 ≤ j → j ≤ m + 1 → F (G := G) x j = 0) ∧
      (∀ w, G.dist x w + 3 ≤ D → side G x w = 0) ∧
      ((F (G := G) x (m + 2) = 0 ∧ S (G := G) x (m + 2) + F (G := G) x (m + 3) = 4) ∨
       (F (G := G) x (m + 2) = 1 ∧ S (G := G) x (m + 2) = 0 ∧ F (G := G) x (m + 3) = 0)) := by
  subst hm
  have hdiam := h.diam x
  obtain ⟨hS, hcases⟩ := defect_four_cases h.conn h.cubic x m hdiam (by rw [h.card])
  obtain ⟨-, hF⟩ := top_identity h.conn h.cubic x m hdiam (by rw [h.card])
  obtain ⟨-, hside⟩ := tree_of_defect_le_four h.conn h.cubic x (m + 3) hdiam (by rw [h.card])
  exact ⟨hS, hF, hside, hcases⟩

/-- The losses `g j` vanish for `1 ≤ j ≤ D - 3`. -/
theorem g_eq_zero (x : V) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 3 ≤ D) : g (G := G) x j = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, D = m + 3 := ⟨D - 3, by have := h.five_le; omega⟩
  obtain ⟨-, hF, hside, -⟩ := h.layers x m hm
  have hSj : S (G := G) x j = 0 := by
    unfold S
    refine sum_eq_zero fun w hw => ?_
    rw [mem_layer] at hw
    rw [hside w (by omega)]; rfl
  unfold g
  rw [hF j hj1 (by omega), hSj, hF (j + 1) (by omega) (by omega)]
  ring

/-- Walks of length at most `D - 2` with the same end are equal. -/
theorem unique2 (x : V) {l₁ l₂ : List V} (h₁ : l₁ ∈ nbwLE G x (D - 2)) (h₂ : l₂ ∈ nbwLE G x (D - 2))
    (he : l₁.headD x = l₂.headD x) : l₁ = l₂ :=
  eq_of_headD_eq h.conn h.cubic x (D - 2) (fun j hj1 hj => h.g_eq_zero x hj1 (by omega)) h₁ h₂ he

/-- Before Prop 2.1: girth at least `2D - 3`, i.e. `Gir G (D - 1)`. -/
theorem toGir₂ : Gir G (D - 1) :=
  ⟨h.conn, h.cubic, by have := h.five_le; omega,
    fun x l₁ l₂ h₁ h₂ he => h.unique2 x (by rwa [show D - 1 - 1 = D - 2 by omega] at h₁)
      (by rwa [show D - 1 - 1 = D - 2 by omega] at h₂) he⟩

/-- If `F (D - 1)` vanishes everywhere (girth at least `2D - 1`), the graph is in `Gir`. -/
theorem toGir (hF : ∀ x, F (G := G) x (D - 1) = 0) : Gir G D := by
  refine ⟨h.conn, h.cubic, by have := h.five_le; omega, fun x l₁ l₂ h₁ h₂ he => ?_⟩
  refine eq_of_headD_eq h.conn h.cubic x (D - 1) (fun j hj1 hj => ?_) h₁ h₂ he
  rcases Nat.lt_or_ge (j + 3) (D + 1) with hlt | hge
  · exact h.g_eq_zero x hj1 (by omega)
  · -- `j = D - 2`: `g = F (D - 2) + S (D - 2) + F (D - 1)`
    obtain ⟨m, hm⟩ : ∃ m, D = m + 3 := ⟨D - 3, by have := h.five_le; omega⟩
    obtain ⟨hS, hFj, -, -⟩ := h.layers x m hm
    have hj' : j = m + 1 := by omega
    subst hj'
    unfold g
    rw [hFj (m + 1) (by omega) le_rfl, hS, show m + 1 + 1 = D - 1 by omega, hF x]
    ring

/-- On a `(2D-2)`-cycle, a neighbour of `C b` other than `C (b ± 1)` is off the cycle. -/
theorem off_cycle_nb {C : ZMod (2 * D - 2) → V} (hC : IsCycleMap G (2 * D - 2) C)
    (b : ZMod (2 * D - 2)) {v : V} (hv : G.Adj (C b) v) (h1 : v ≠ C (b + 1)) (h2 : v ≠ C (b - 1)) :
    v ∉ Set.range C := by
  have hD := h.five_le
  have hn : 3 ≤ 2 * D - 2 := by omega
  have : NeZero (2 * D - 2) := ⟨by omega⟩
  have hg := h.toGir₂
  rintro ⟨m, rfl⟩
  have hmb : m ≠ b := fun e => hv.ne (by rw [e])
  set v' := (m - b).val with hv'
  have hvlt : v' < 2 * D - 2 := ZMod.val_lt _
  have hmv : m = b + (v' : ℕ) := by rw [hv', ZMod.natCast_zmod_val]; ring
  have hv0 : v' ≠ 0 := by intro e; rw [e, Nat.cast_zero, add_zero] at hmv; exact hmb hmv
  have hv1 : v' ≠ 1 := by intro e; rw [e, Nat.cast_one] at hmv; exact h1 (by rw [hmv])
  have hv2 : v' ≠ 2 * D - 3 := by
    intro e; apply h2; rw [hmv, e]
    have : ((2 * D - 3 : ℕ) : ZMod (2 * D - 2)) + 1 = 0 := by
      have e' : ((2 * D - 3 : ℕ) : ZMod (2 * D - 2)) + 1 = ((2 * D - 3 + 1 : ℕ) : ZMod (2 * D - 2)) := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [e', show 2 * D - 3 + 1 = 2 * D - 2 by omega, ZMod.natCast_self]
    congr 1; linear_combination this
  have hstep : [C m, C b] ∈ nbw G (C b) 1 :=
    mem_nbw_succ.mpr ⟨C m, [C b], rfl, mem_nbw_zero.mpr rfl, by simpa using hv, by simp⟩
  -- the shorter arc from `C b` to `C m` has length `k ∈ [2, D - 1]`
  obtain ⟨k, Z, hZ, hZe, hk2, hkD⟩ : ∃ k Z, Z ∈ nbw G (C b) k ∧ Z.headD (C b) = C m ∧ 2 ≤ k ∧ k ≤ D - 1 := by
    rcases Nat.lt_or_ge v' D with hlt | hge
    · obtain ⟨hA, -, hAe, -⟩ := arcs_at hn hC b v'
      exact ⟨v', _, hA, by rw [hAe, ← hmv], by omega, by omega⟩
    · obtain ⟨-, hB, -, hBe, -⟩ := arcs_at hn hC b (2 * D - 2 - v')
      refine ⟨2 * D - 2 - v', _, hB, ?_, by omega, by omega⟩
      rw [hBe, hmv]; congr 1
      have : ((v' : ℕ) : ZMod (2 * D - 2)) + ((2 * D - 2 - v' : ℕ) : ZMod (2 * D - 2)) = 0 := by
        rw [← Nat.cast_add, show v' + (2 * D - 2 - v') = 2 * D - 2 by omega, ZMod.natCast_self]
      linear_combination -this
  have hne : [C m, C b] ≠ Z := by
    intro e; have := congrArg List.length e
    rw [length_of_mem_nbw hZ] at this; simp at this; omega
  obtain ⟨-, -, hsum⟩ := hg.repeat_lengths (C b) hstep hZ (by omega) (by omega) (by rw [hZe]; rfl) hne
  omega

/-- **Saturation of a vertex of a `(2D-2)`-cycle.** `C a` has exactly the four repeats
`C (a + D - 2)`, `C (a + D - 1)`, `C (a + D)` and `t` (the neighbour of `C (a + D - 1)` off the cycle),
each reached by the two obvious walks. -/
theorem sat4 {C : ZMod (2 * D - 2) → V} (hC : IsCycleMap G (2 * D - 2) C) (a : ZMod (2 * D - 2))
    {t : V} (ht : G.Adj (C (a + ((D - 1 : ℕ) : ZMod (2 * D - 2)))) t) (htC : t ∉ Set.range C) :
    (∀ U₁ U₂, U₁ ∈ nbwLE G (C a) D → U₂ ∈ nbwLE G (C a) D → U₁.headD (C a) = U₂.headD (C a) →
      U₁ ≠ U₂ → firstStep U₁ = some (C (a + 1)) ∨ firstStep U₁ = some (C (a - 1))) ∧
    (∀ j U, U ∈ nbw G (C a) j → j ≤ D → U.headD (C a) = t →
      j = D ∧ (firstStep U = some (C (a + 1)) ∨ firstStep U = some (C (a - 1)))) ∧
    (∃ A B, A ∈ nbw G (C a) D ∧ B ∈ nbw G (C a) D ∧ A.headD (C a) = t ∧ B.headD (C a) = t ∧
      firstStep A = some (C (a + 1)) ∧ firstStep B = some (C (a - 1))) ∧
    (∀ r R₁ R₂, R₁ ∈ nbw G (C a) D → R₂ ∈ nbw G (C a) D → R₁.headD (C a) = r →
      R₂.headD (C a) = r → firstStep R₁ ≠ firstStep R₂ → r = t) ∧
    (∀ U₁ U₂, U₁ ∈ nbwLE G (C a) D → U₂ ∈ nbwLE G (C a) D → U₁.headD (C a) = U₂.headD (C a) →
      U₁ ≠ U₂ → U₁.headD (C a) = C (a + ((D - 2 : ℕ) : ZMod (2 * D - 2))) ∨
        U₁.headD (C a) = C (a + ((D - 1 : ℕ) : ZMod (2 * D - 2))) ∨
        U₁.headD (C a) = C (a + ((D : ℕ) : ZMod (2 * D - 2))) ∨ U₁.headD (C a) = t) := by
  classical
  have hD := h.five_le
  have hn : 3 ≤ 2 * D - 2 := by omega
  have hcast : ∀ i j : ℕ, i + j = 2 * D - 2 → a + (i : ZMod (2 * D - 2)) = a - (j : ZMod (2 * D - 2)) := by
    intro i j hij
    have : (i : ZMod (2 * D - 2)) + (j : ℕ) = 0 := by rw [← Nat.cast_add, hij, ZMod.natCast_self]
    linear_combination this
  obtain ⟨hA1, -, eA1, -, fA1, -⟩ := arcs_at hn hC a (D - 2)
  obtain ⟨-, hB1, -, eB1, -, fB1⟩ := arcs_at hn hC a D
  obtain ⟨hA2, hB2, eA2, eB2, fA2, fB2⟩ := arcs_at hn hC a (D - 1)
  obtain ⟨hA3, -, eA3, -, fA3, -⟩ := arcs_at hn hC a D
  obtain ⟨-, hB3, -, eB3, -, fB3⟩ := arcs_at hn hC a (D - 2)
  set A1 := arc (fun j => C (a + j)) 0 (D - 2)
  set B1 := arc (fun j => C (a + -j)) 0 D
  set A2 := arc (fun j => C (a + j)) 0 (D - 1)
  set B2 := arc (fun j => C (a + -j)) 0 (D - 1)
  set A3 := arc (fun j => C (a + j)) 0 D
  set B3 := arc (fun j => C (a + -j)) 0 (D - 2)
  set r1 := C (a + ((D - 2 : ℕ) : ZMod (2 * D - 2)))
  set r2 := C (a + ((D - 1 : ℕ) : ZMod (2 * D - 2)))
  set r3 := C (a + ((D : ℕ) : ZMod (2 * D - 2)))
  rw [← hcast (D - 2) D (by omega)] at eB1
  rw [← hcast (D - 1) (D - 1) (by omega)] at eB2
  rw [← hcast D (D - 2) (by omega)] at eB3
  -- the walks to `t`
  have tail2 : ∀ (f : ZMod (2 * D - 2) → V), (arc f 0 (D - 1)).tail.head? = some (f ((D - 2 : ℕ))) := by
    intro f
    obtain ⟨k, hk⟩ : ∃ k, D - 1 = k + 1 := ⟨D - 2, by omega⟩
    rw [hk, arc, List.tail_cons, head?_arc, zero_add, show k = D - 2 by omega]
  have hA4 : t :: A2 ∈ nbw G (C a) (D - 1 + 1) := by
    refine mem_nbw_succ.mpr ⟨t, A2, rfl, hA2, by rw [eA2]; exact ht, ?_⟩
    rw [tail2]; intro e; exact htC ⟨_, (Option.some.inj e).symm⟩
  have hB4 : t :: B2 ∈ nbw G (C a) (D - 1 + 1) := by
    refine mem_nbw_succ.mpr ⟨t, B2, rfl, hB2, by rw [eB2]; exact ht, ?_⟩
    rw [tail2]; intro e; exact htC ⟨_, (Option.some.inj e).symm⟩
  rw [show D - 1 + 1 = D by omega] at hA4 hB4
  have fA4 : firstStep (t :: A2) = some (C (a + 1)) := by
    rw [show t :: A2 = [t] ++ A2 from rfl, firstStep_append (by rw [length_of_mem_nbw hA2]; omega)]
    exact fA2 (by omega)
  have fB4 : firstStep (t :: B2) = some (C (a - 1)) := by
    rw [show t :: B2 = [t] ++ B2 from rfl, firstStep_append (by rw [length_of_mem_nbw hB2]; omega)]
    exact fB2 (by omega)
  have h11 : C (a + 1) ≠ C (a - 1) := by
    intro e; have := hC.inj e; exact two_ne_zero_zmod hn (by linear_combination this)
  -- the four repeats and their multiplicities
  have lA1 := length_of_mem_nbw hA1
  have lB1 := length_of_mem_nbw hB1
  have lA3 := length_of_mem_nbw hA3
  have lB3 := length_of_mem_nbw hB3
  have n1 : A1 ≠ B1 := by intro e; rw [e] at lA1; omega
  have n2 : A2 ≠ B2 := by
    intro e; have := fA2 (by omega); rw [e, fB2 (by omega)] at this; exact h11 (Option.some.inj this).symm
  have n3 : A3 ≠ B3 := by intro e; rw [e] at lA3; omega
  have n4 : t :: A2 ≠ t :: B2 := by intro e; exact n2 (List.cons.inj e).2
  have m1 := two_le_mult (mem_nbwLE hA1 (show D - 2 ≤ D by omega)) (mem_nbwLE hB1 le_rfl) n1 eA1 eB1
  have m2 := two_le_mult (mem_nbwLE hA2 (show D - 1 ≤ D by omega)) (mem_nbwLE hB2 (show D - 1 ≤ D by omega)) n2 eA2 eB2
  have m3 := two_le_mult (mem_nbwLE hA3 le_rfl) (mem_nbwLE hB3 (show D - 2 ≤ D by omega)) n3 eA3 eB3
  have m4 : 2 ≤ mult (G := G) (C a) D t := two_le_mult (mem_nbwLE hA4 le_rfl) (mem_nbwLE hB4 le_rfl) n4 rfl rfl
  have hidx : ∀ i j : ℕ, i < 2 * D - 2 → j < 2 * D - 2 → i ≠ j →
      C (a + (i : ZMod (2 * D - 2))) ≠ C (a + (j : ZMod (2 * D - 2))) := by
    intro i j hi hj hij e
    have := hC.inj e
    have : ((i : ℕ) : ZMod (2 * D - 2)) = (j : ℕ) := by linear_combination this
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    exact hij this
  have d12 : r1 ≠ r2 := hidx _ _ (by omega) (by omega) (by omega)
  have d13 : r1 ≠ r3 := hidx _ _ (by omega) (by omega) (by omega)
  have d23 : r2 ≠ r3 := hidx _ _ (by omega) (by omega) (by omega)
  have dt : ∀ i, C i ≠ t := fun i e => htC ⟨i, e⟩
  have hb := h.budget (C a) {r1, r2, r3, t}
  rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d12, d13, dt _⟩),
    sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d23, dt _⟩),
    sum_insert (by simp only [mem_singleton]; exact dt _), sum_singleton] at hb
  have M1 : mult (G := G) (C a) D r1 ≤ 2 := by omega
  have M2 : mult (G := G) (C a) D r2 ≤ 2 := by omega
  have M3 : mult (G := G) (C a) D r3 ≤ 2 := by omega
  have M4 : mult (G := G) (C a) D t ≤ 2 := by omega
  have M0 : ∀ v, v ≠ r1 → v ≠ r2 → v ≠ r3 → v ≠ t → mult (G := G) (C a) D v ≤ 1 := by
    intro v e1 e2 e3 e4
    have hb5 := h.budget (C a) {r1, r2, r3, t, v}
    rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d12, d13, dt _, Ne.symm e1⟩),
      sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d23, dt _, Ne.symm e2⟩),
      sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨dt _, Ne.symm e3⟩),
      sum_pair (Ne.symm e4)] at hb5
    omega
  -- membership of a walk in a known fibre
  have fib : ∀ U, U ∈ nbwLE G (C a) D → ∀ U₂, U₂ ∈ nbwLE G (C a) D → U.headD (C a) = U₂.headD (C a) →
      U ≠ U₂ → (U = A1 ∨ U = B1) ∨ (U = A2 ∨ U = B2) ∨ (U = A3 ∨ U = B3) ∨
        (U = t :: A2 ∨ U = t :: B2) := by
    intro U hU U₂ hU₂ he hne
    have mw := two_le_mult hU hU₂ hne rfl he.symm
    by_cases e1 : U.headD (C a) = r1
    · left; exact eq_or_eq_of_mult_le_two (e1 ▸ M1) (mem_nbwLE hA1 (by omega))
        (mem_nbwLE hB1 le_rfl) hU (by rw [eA1, e1]) (by rw [eB1, e1]) rfl n1
    by_cases e2 : U.headD (C a) = r2
    · right; left; exact eq_or_eq_of_mult_le_two (e2 ▸ M2) (mem_nbwLE hA2 (by omega))
        (mem_nbwLE hB2 (by omega)) hU (by rw [eA2, e2]) (by rw [eB2, e2]) rfl n2
    by_cases e3 : U.headD (C a) = r3
    · right; right; left; exact eq_or_eq_of_mult_le_two (e3 ▸ M3) (mem_nbwLE hA3 le_rfl)
        (mem_nbwLE hB3 (by omega)) hU (by rw [eA3, e3]) (by rw [eB3, e3]) rfl n3
    by_cases e4 : U.headD (C a) = t
    · right; right; right; exact eq_or_eq_of_mult_le_two (e4 ▸ M4) (mem_nbwLE hA4 le_rfl)
        (mem_nbwLE hB4 le_rfl) hU (by rw [e4]; rfl) (by rw [e4]; rfl) rfl n4
    have := M0 _ e1 e2 e3 e4
    omega
  have fsA : ∀ U, ((U = A1 ∨ U = B1) ∨ (U = A2 ∨ U = B2) ∨ (U = A3 ∨ U = B3) ∨
      (U = t :: A2 ∨ U = t :: B2)) → firstStep U = some (C (a + 1)) ∨ firstStep U = some (C (a - 1)) := by
    rintro U ((h1 | h1) | (h1 | h1) | (h1 | h1) | (h1 | h1)) <;> rw [h1]
    · left; exact fA1 (by omega)
    · right; exact fB1 (by omega)
    · left; exact fA2 (by omega)
    · right; exact fB2 (by omega)
    · left; exact fA3 (by omega)
    · right; exact fB3 (by omega)
    · left; exact fA4
    · right; exact fB4
  refine ⟨fun U₁ U₂ hU₁ hU₂ he hne => fsA U₁ (fib U₁ hU₁ U₂ hU₂ he hne), ?_,
    ⟨_, _, hA4, hB4, rfl, rfl, fA4, fB4⟩, ?_, ?_⟩
  · intro j U hU hj he
    by_cases eA : U = t :: A2
    · subst eA; exact ⟨by have := length_of_mem_nbw hU; simp at this; have := length_of_mem_nbw hA2; omega, Or.inl fA4⟩
    · have hf := fib U (mem_nbwLE hU hj) _ (mem_nbwLE hA4 le_rfl) (by rw [he]; rfl) eA
      have lU := length_of_mem_nbw hU
      rcases hf with (h1 | h1) | (h1 | h1) | (h1 | h1) | (h1 | h1)
      · rw [h1, eA1] at he; exact absurd he (dt _)
      · rw [h1, eB1] at he; exact absurd he (dt _)
      · rw [h1, eA2] at he; exact absurd he (dt _)
      · rw [h1, eB2] at he; exact absurd he (dt _)
      · rw [h1, eA3] at he; exact absurd he (dt _)
      · rw [h1, eB3] at he; exact absurd he (dt _)
      · exact absurd h1 eA
      · rw [h1] at lU ⊢; have := length_of_mem_nbw hB4; exact ⟨by omega, Or.inr fB4⟩
  · intro r R₁ R₂ hR₁ hR₂ e₁ e₂ hfs
    have hne : R₁ ≠ R₂ := by intro e; rw [e] at hfs; exact hfs rfl
    have l₁ := length_of_mem_nbw hR₁
    have l₂ := length_of_mem_nbw hR₂
    have lA2 := length_of_mem_nbw hA2
    have lB2 := length_of_mem_nbw hB2
    have f₁ := fib R₁ (mem_nbwLE hR₁ le_rfl) R₂ (mem_nbwLE hR₂ le_rfl) (by rw [e₁, e₂]) hne
    have f₂ := fib R₂ (mem_nbwLE hR₂ le_rfl) R₁ (mem_nbwLE hR₁ le_rfl) (by rw [e₁, e₂]) (Ne.symm hne)
    -- by length, each is `B1`, `A3` or a walk to `t`
    have key : ∀ R, R.length = D + 1 → ((R = A1 ∨ R = B1) ∨ (R = A2 ∨ R = B2) ∨ (R = A3 ∨ R = B3) ∨
        (R = t :: A2 ∨ R = t :: B2)) → R = B1 ∨ R = A3 ∨ R.headD (C a) = t := by
      intro R lR hR
      rcases hR with (e | e) | (e | e) | (e | e) | (e | e) <;> rw [e] at lR ⊢
      · omega
      · left; rfl
      · omega
      · omega
      · right; left; rfl
      · omega
      · right; right; rfl
      · right; right; rfl
    rcases key R₁ l₁ f₁ with k₁ | k₁ | k₁ <;> rcases key R₂ l₂ f₂ with k₂ | k₂ | k₂
    · exact absurd (k₁.trans k₂.symm) hne
    · rw [k₁, eB1] at e₁; rw [k₂, eA3] at e₂; exact absurd (e₁.trans e₂.symm) d13
    · rw [← e₂, k₂]
    · rw [k₁, eA3] at e₁; rw [k₂, eB1] at e₂; exact absurd (e₂.trans e₁.symm) d13
    · exact absurd (k₁.trans k₂.symm) hne
    · rw [← e₂, k₂]
    all_goals rw [← e₁, k₁]

  · intro U₁ U₂ hU₁ hU₂ he hne
    have mw := two_le_mult hU₁ hU₂ hne rfl he.symm
    by_contra hc
    push Not at hc
    have := M0 _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    omega

/-- A vertex of a `(2D-2)`-cycle has a neighbour off the cycle. -/
theorem off_nb {C : ZMod (2 * D - 2) → V} (hC : IsCycleMap G (2 * D - 2) C) (b : ZMod (2 * D - 2)) :
    ∃ v, G.Adj (C b) v ∧ v ∉ Set.range C ∧ v ≠ C (b + 1) ∧ v ≠ C (b - 1) := by
  have hD := h.five_le
  have hn : 3 ≤ 2 * D - 2 := by omega
  have h1 := hC.adj b
  have h2 := (hC.adj (b - 1)).symm
  rw [sub_add_cancel] at h2
  have h12 : C (b + 1) ≠ C (b - 1) := by
    intro e; have := hC.inj e; exact two_ne_zero_zmod hn (by linear_combination this)
  obtain ⟨v, hv, hv1, hv2⟩ := third_nb h.cubic h1 h2 h12
  exact ⟨v, hv, h.off_cycle_nb hC b hv hv1 hv2, hv1, hv2⟩

/-- **Prop 2.1 of [MPV]** (girth at least `2D - 1`): `F (D - 1) = 0` at every vertex. -/
theorem prop21 (x : V) : F (G := G) x (D - 1) = 0 := by
  classical
  have hD := h.five_le
  have hn : 3 ≤ 2 * D - 2 := by omega
  have hg := h.toGir₂
  obtain ⟨m, hm⟩ : ∃ m, D = m + 3 := ⟨D - 3, by omega⟩
  obtain ⟨-, -, -, hcase⟩ := h.layers x m hm
  rw [show D - 1 = m + 2 by omega]
  rcases hcase with ⟨h0, -⟩ | ⟨h1, -, -⟩
  · exact h0
  exfalso
  -- a vertex `w` at distance `D - 1` with two neighbours at distance `D - 2`
  obtain ⟨w, hw, hwup⟩ : ∃ w ∈ layer G x (m + 2), 2 ≤ up G x w := by
    by_contra hc
    push Not at hc
    have : F (G := G) x (m + 2) ≤ 0 := sum_nonpos fun w hw => by have := hc w hw; omega
    omega
  rw [mem_layer] at hw
  obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := one_lt_card.mp (show 1 < up G x w by omega)
  rw [mem_filter, mem_neighborFinset, hw] at hp₁ hp₂
  obtain ⟨P₁, hP₁, hP₁e, hP₁s⟩ := exists_nbw_of_dist h.conn x (m + 1) p₁ (by omega)
  obtain ⟨P₂, hP₂, hP₂e, hP₂s⟩ := exists_nbw_of_dist h.conn x (m + 1) p₂ (by omega)
  have mk : ∀ (P : List V) (p : V), P ∈ nbw G x (m + 1) → P.headD x = p → G.Adj w p →
      (∀ s ∈ P.tail.head?, G.dist x s + 1 = m + 1) → w :: P ∈ nbw G x (m + 2) := by
    intro P p hP hPe hwp hs
    refine mem_nbw_succ.mpr ⟨w, P, rfl, hP, by rw [hPe]; exact hwp.symm, ?_⟩
    intro e
    have := hs w (by rw [← e]; rfl)
    omega
  have hW₁ := mk P₁ p₁ hP₁ hP₁e hp₁.1 hP₁s
  have hW₂ := mk P₂ p₂ hP₂ hP₂e hp₂.1 hP₂s
  have hne : w :: P₁ ≠ w :: P₂ := by
    intro e; apply hp12; rw [← hP₁e, ← hP₂e, (List.cons.inj e).2]
  obtain ⟨C, hC, hCa, -⟩ := hg.cycle_of_repeat x hW₁ hW₂ (by omega) (by omega) rfl hne (2 * D - 2)
    (by omega)
  have C0 : C 0 = x := by have := hCa 0 (by omega); rwa [Nat.cast_zero, pos_zero hW₁] at this
  have Cw : C ((D - 1 : ℕ) : ZMod (2 * D - 2)) = w := by
    have := hCa (m + 2) le_rfl
    rw [pos_length hW₁, show m + 2 = D - 1 by omega] at this
    exact this
  -- the neighbours off the cycle and the saturation of `C 0`, `C 1`, `C (-1)`
  obtain ⟨y, hy, hyC, -, -⟩ := h.off_nb hC 0
  obtain ⟨t, ht, htC, -, -⟩ := h.off_nb hC (0 + ((D - 1 : ℕ) : ZMod (2 * D - 2)))
  obtain ⟨t₁, ht₁, ht₁C, -, -⟩ := h.off_nb hC (1 + ((D - 1 : ℕ) : ZMod (2 * D - 2)))
  obtain ⟨t₂, ht₂, ht₂C, -, -⟩ := h.off_nb hC (-1 + ((D - 1 : ℕ) : ZMod (2 * D - 2)))
  obtain ⟨S0a, S0b, S0c, S0d, S0e⟩ := h.sat4 hC 0 ht htC
  obtain ⟨S1a, S1b, S1c, S1d, S1e⟩ := h.sat4 hC 1 ht₁ ht₁C
  obtain ⟨S2a, S2b, S2c, S2d, S2e⟩ := h.sat4 hC (-1) ht₂ ht₂C
  set X := C 0 with hX
  have hD1 : 1 ≤ D := by omega
  have hy0 : y ≠ C (0 + 1) := fun e => hyC ⟨_, e.symm⟩
  have hy1 : y ≠ C (0 - 1) := fun e => hyC ⟨_, e.symm⟩
  -- a walk from `X` starting with `y` is the only walk to its end
  have uniqY : ∀ j V j' U, V ∈ nbw G X j → j ≤ D → firstStep V = some y → U ∈ nbw G X j' → j' ≤ D →
      U.headD X = V.headD X → U = V := by
    intro j V j' U hV hj hVf hU hj' he
    by_contra hne
    rcases S0a V U (mem_nbwLE hV hj) (mem_nbwLE hU hj') he.symm (Ne.symm hne) with e | e <;>
      rw [hVf, Option.some.injEq] at e
    · exact hy0 e
    · exact hy1 e
  -- shortest arcs from `X`
  have arc_short : ∀ k : ZMod (2 * D - 2), ∃ j, j + 1 ≤ D ∧ ∃ A, A ∈ nbw G X j ∧ A.headD X = C k := by
    intro k
    have : NeZero (2 * D - 2) := ⟨by omega⟩
    set v := k.val
    have hvlt : v < 2 * D - 2 := ZMod.val_lt _
    have hkv : k = 0 + (v : ℕ) := by rw [zero_add, ZMod.natCast_zmod_val]
    rcases Nat.lt_or_ge v D with hlt | hge
    · obtain ⟨hA, -, hAe, -⟩ := arcs_at hn hC 0 v
      exact ⟨v, by omega, _, hA, by rw [hAe, ← hkv]⟩
    · obtain ⟨-, hB, -, hBe, -⟩ := arcs_at hn hC 0 (2 * D - 2 - v)
      refine ⟨2 * D - 2 - v, by omega, _, hB, ?_⟩
      rw [hBe, hkv]; congr 1
      have : ((v : ℕ) : ZMod (2 * D - 2)) + ((2 * D - 2 - v : ℕ) : ZMod (2 * D - 2)) = 0 := by
        rw [← Nat.cast_add, show v + (2 * D - 2 - v) = 2 * D - 2 by omega, ZMod.natCast_self]
      linear_combination -this
  -- (5) `ℓ`: a neighbour of `t` reached from `X` through `y`
  have hdXt : G.dist X t = D := by
    obtain ⟨S, hS, hSe, -⟩ := exists_nbw_of_dist h.conn X (G.dist X t) t rfl
    exact (S0b _ S hS (h.diam X t) hSe).1
  obtain ⟨ℓ, L, hℓt, hL, hLe, hLf⟩ := route h.conn hy hD1 hdXt (h.diam y t) (by
    intro j W hW hj hWe e
    rcases (S0b j W hW hj hWe).2 with e' | e' <;> rw [e, Option.some.injEq] at e'
    · exact hy0 e'
    · exact hy1 e')
  have uniqL : ∀ j U, U ∈ nbw G X j → j ≤ D → U.headD X = ℓ → U = L :=
    fun j U hU hj he => uniqY D L j U hL le_rfl hLf hU hj (by rw [he, hLe])
  have lL := length_of_mem_nbw hL
  have notShort : ∀ j U, U ∈ nbw G X j → j + 1 ≤ D → U.headD X = ℓ → False := by
    intro j U hU hj he
    have := uniqL j U hU (by omega) he
    rw [this] at hU
    have := length_of_mem_nbw hU
    omega
  have ℓnC : ℓ ∉ Set.range C := by
    rintro ⟨k, hk⟩
    obtain ⟨j, hj, A, hA, hAe⟩ := arc_short k
    exact notShort j A hA hj (by rw [hAe, hk])
  -- an off-cycle neighbour of the end of an arc of length `≤ D - 2` is reached in `≤ D - 1` steps
  have offExt : ∀ (f : ZMod (2 * D - 2) → V) (k : ℕ) (v : V), arc f 0 k ∈ nbw G X k → 1 ≤ k →
      (∀ i, f i ∈ Set.range C) → G.Adj ((arc f 0 k).headD X) v → v ∉ Set.range C →
      v :: arc f 0 k ∈ nbw G X (k + 1) := by
    intro f k v hA hk hf hv hvC
    refine mem_nbw_succ.mpr ⟨v, _, rfl, hA, hv, ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [arc, List.tail_cons, head?_arc]
    intro e; exact hvC (Option.some.inj e ▸ hf _)
  have hcast1 : (0 : ZMod (2 * D - 2)) - ((D - 2 : ℕ) : ZMod (2 * D - 2)) =
      1 + ((D - 1 : ℕ) : ZMod (2 * D - 2)) := by
    have : ((D - 2 : ℕ) : ZMod (2 * D - 2)) + 1 + ((D - 1 : ℕ) : ZMod (2 * D - 2)) = 0 := by
      have e : ((D - 2 : ℕ) : ZMod (2 * D - 2)) + 1 + ((D - 1 : ℕ) : ZMod (2 * D - 2)) =
          ((D - 2 + 1 + (D - 1) : ℕ) : ZMod (2 * D - 2)) := by rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [e, show D - 2 + 1 + (D - 1) = 2 * D - 2 by omega, ZMod.natCast_self]
    linear_combination -this
  have hcast2 : (0 : ZMod (2 * D - 2)) + ((D - 2 : ℕ) : ZMod (2 * D - 2)) =
      -1 + ((D - 1 : ℕ) : ZMod (2 * D - 2)) := by
    push_cast [Nat.cast_sub (show 2 ≤ D by omega), Nat.cast_sub (show 1 ≤ D by omega)]; ring
  have ℓnt₁ : ℓ ≠ t₁ := by
    intro e
    obtain ⟨-, hB, -, hBe, -, -⟩ := arcs_at hn hC 0 (D - 2)
    have hw := offExt _ (D - 2) t₁ hB (by omega) (fun i => ⟨_, rfl⟩)
      (by rw [hBe, hcast1]; exact ht₁) ht₁C
    exact notShort _ _ hw (by omega) (by rw [e]; rfl)
  have ℓnt₂ : ℓ ≠ t₂ := by
    intro e
    obtain ⟨hA, -, hAe, -, -, -⟩ := arcs_at hn hC 0 (D - 2)
    have hw := offExt _ (D - 2) t₂ hA (by omega) (fun i => ⟨_, rfl⟩)
      (by rw [hAe, hcast2]; exact ht₂) ht₂C
    exact notShort _ _ hw (by omega) (by rw [e]; rfl)
  -- (7) `m`, the third neighbour of `ℓ`
  have hL' : L ∈ nbw G X (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  obtain ⟨pℓ, hpℓ, hℓpℓ⟩ := adj_second_of_mem_nbw hL'
  rw [hLe] at hℓpℓ
  have hL1 := drop_mem_nbw hL (show 1 ≤ D by omega)
  have hL1e : (L.drop 1).headD X = pℓ := by rw [List.drop_one, List.headD_eq_head?_getD, hpℓ]; rfl
  have htpℓ : t ≠ pℓ := by
    intro e
    have := (S0b _ _ hL1 (by omega) (by rw [hL1e, e])).1
    omega
  obtain ⟨m', hℓm, hmt, hmpℓ⟩ := third_nb h.cubic hℓt.symm hℓpℓ htpℓ
  -- `m'` is at distance `D` from `X`
  have hdXm : G.dist X m' = D := by
    by_contra hne
    obtain ⟨Ms, hMs, hMse, -⟩ := exists_nbw_of_dist h.conn X (G.dist X m') m' rfl
    have hlt : G.dist X m' + 1 ≤ D := by have := h.diam X m'; omega
    have hext : ℓ :: Ms ∈ nbw G X (G.dist X m' + 1) := by
      refine mem_nbw_succ.mpr ⟨ℓ, Ms, rfl, hMs, by rw [hMse]; exact hℓm.symm, ?_⟩
      intro e
      rcases hd : G.dist X m' with _ | d
      · rw [hd, mem_nbw_zero] at hMs; rw [hMs] at e; simp at e
      · rw [hd] at hMs
        have hMs1 := drop_mem_nbw hMs (show 1 ≤ d + 1 by omega)
        exact notShort _ _ hMs1 (by omega) (by rw [List.drop_one, List.headD_eq_head?_getD, ← e]; rfl)
    have := uniqL _ _ hext (by omega) rfl
    rw [← this] at hpℓ
    simp only [List.tail_cons] at hpℓ
    have hne' := ne_nil_of_mem_nbw hMs
    rcases hMs0 : Ms with _ | ⟨a, r⟩
    · exact absurd hMs0 hne'
    · rw [hMs0] at hpℓ hMse
      simp only [List.head?_cons, Option.some.injEq, List.headD_cons] at hpℓ hMse
      exact hmpℓ (hMse.symm.trans hpℓ)
  obtain ⟨Mw, hMw, hMwe, -⟩ := exists_nbw_of_dist h.conn X (G.dist X m') m' rfl
  rw [hdXm] at hMw
  have hMw' : Mw ∈ nbw G X (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  -- (7) `Mw` starts with `y`: starting along the cycle would give `C (±1)` an unknown repeat at `ℓ`
  obtain ⟨A, B, hA, hB, hAe, hBe, hAf, hBf⟩ := S0c
  have hXn1 : G.Adj X (C (0 + 1)) := hC.adj 0
  have hXn2 : G.Adj X (C (0 - 1)) := by have := (hC.adj (0 - 1)).symm; rwa [sub_add_cancel] at this
  have h12 : C (0 + 1) ≠ C (0 - 1) := by
    intro e; have := hC.inj e; exact two_ne_zero_zmod hn (by linear_combination this)
  -- the two walks from a cycle neighbour `c` of `X` to `ℓ`, via `t` and via `m'`
  have bad : ∀ (c : V) (T : List V), T ∈ nbw G X D → T.headD X = t → firstStep T = some c →
      firstStep Mw = some c →
      ∃ V₁ V₂, V₁ ∈ nbw G c D ∧ V₂ ∈ nbw G c D ∧ V₁.headD c = ℓ ∧ V₂.headD c = ℓ ∧ V₁ ≠ V₂ := by
    intro c T hT hTe hTf hMf
    obtain ⟨s₁, hs₁, hTd, hTde⟩ := dropLast_mem_nbw (show T ∈ nbw G X (D - 1 + 1) by
      rwa [show D - 1 + 1 = D by omega])
    obtain ⟨s₂, hs₂, hMd, hMde⟩ := dropLast_mem_nbw hMw'
    rw [hTf, Option.some.injEq] at hs₁
    rw [hMf, Option.some.injEq] at hs₂
    subst hs₁; subst hs₂
    have hT' : T ∈ nbw G X (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
    have pT : ∀ q ∈ T.tail.head?, q ≠ ℓ := by
      intro q hq e
      have hT1 := drop_mem_nbw hT (show 1 ≤ D by omega)
      apply notShort _ _ hT1 (by omega)
      rw [List.drop_one, List.headD_eq_head?_getD, Option.mem_def.mp hq, e]; rfl
    have pM : ∀ q ∈ Mw.tail.head?, q ≠ ℓ := by
      intro q hq e
      have hM1 := drop_mem_nbw hMw (show 1 ≤ D by omega)
      apply notShort _ _ hM1 (by omega)
      rw [List.drop_one, List.headD_eq_head?_getD, Option.mem_def.mp hq, e]; rfl
    have hV₁ : ℓ :: T.dropLast ∈ nbw G c (D - 1 + 1) := by
      refine mem_nbw_succ.mpr ⟨ℓ, _, rfl, hTd, by rw [hTde, hTe]; exact hℓt, ?_⟩
      rw [tail_head?_dropLast (by rw [length_of_mem_nbw hT]; omega)]
      intro e; exact pT ℓ (by rw [← e]; rfl) rfl
    have hV₂ : ℓ :: Mw.dropLast ∈ nbw G c (D - 1 + 1) := by
      refine mem_nbw_succ.mpr ⟨ℓ, _, rfl, hMd, by rw [hMde, hMwe]; exact hℓm.symm, ?_⟩
      rw [tail_head?_dropLast (by rw [length_of_mem_nbw hMw]; omega)]
      intro e; exact pM ℓ (by rw [← e]; rfl) rfl
    rw [show D - 1 + 1 = D by omega] at hV₁ hV₂
    refine ⟨_, _, hV₁, hV₂, rfl, rfl, ?_⟩
    intro e
    have : T.dropLast.headD c = Mw.dropLast.headD c := by rw [(List.cons.inj e).2]
    rw [hTde, hMde, hTe, hMwe] at this
    exact hmt this.symm
  obtain ⟨s, hs, hXs⟩ := firstStep_adj hMw'
  have hMwf : firstStep Mw = some y := by
    rcases hg.eq_of_adj_of_three hXn1 hXn2 hy h12 (Ne.symm hy0) (Ne.symm hy1) hXs with e | e | e
    · exfalso
      rw [e] at hs
      obtain ⟨V₁, V₂, hV₁, hV₂, e₁, e₂, hne⟩ := bad _ A hA hAe hAf hs
      rw [show (0 : ZMod (2 * D - 2)) + 1 = 1 by ring] at hV₁ hV₂ e₁ e₂
      rcases S1e V₁ V₂ (mem_nbwLE hV₁ le_rfl) (mem_nbwLE hV₂ le_rfl) (by rw [e₁, e₂]) hne with
        e' | e' | e' | e' <;> rw [e₁] at e'
      · exact ℓnC ⟨_, e'.symm⟩
      · exact ℓnC ⟨_, e'.symm⟩
      · exact ℓnC ⟨_, e'.symm⟩
      · exact ℓnt₁ e'
    · exfalso
      rw [e] at hs
      obtain ⟨V₁, V₂, hV₁, hV₂, e₁, e₂, hne⟩ := bad _ B hB hBe hBf hs
      rw [show (0 : ZMod (2 * D - 2)) - 1 = -1 by ring] at hV₁ hV₂ e₁ e₂
      rcases S2e V₁ V₂ (mem_nbwLE hV₁ le_rfl) (mem_nbwLE hV₂ le_rfl) (by rw [e₁, e₂]) hne with
        e' | e' | e' | e' <;> rw [e₁] at e'
      · exact ℓnC ⟨_, e'.symm⟩
      · exact ℓnC ⟨_, e'.symm⟩
      · exact ℓnC ⟨_, e'.symm⟩
      · exact ℓnt₂ e'
    · rw [hs, e]
  -- (8) neighbours of `m'` reached from `X` along the cycle, both ways
  have hnoM : ∀ c, c ≠ y → ∀ j W, W ∈ nbw G X j → j ≤ D → W.headD X = m' → firstStep W ≠ some c := by
    intro c hc j W hW hj hWe e
    have := uniqY D Mw j W hMw le_rfl hMwf hW hj (by rw [hWe, hMwe])
    rw [this, hMwf, Option.some.injEq] at e
    exact hc e.symm
  obtain ⟨r, R₁, hmr, hR₁, hR₁e, hR₁f⟩ := route h.conn hXn1 hD1 hdXm (h.diam _ m')
    (hnoM _ hy0.symm)
  obtain ⟨r', R₂, hmr', hR₂, hR₂e, hR₂f⟩ := route h.conn hXn2 hD1 hdXm (h.diam _ m')
    (hnoM _ hy1.symm)
  -- (9) both are the third neighbour of `m'`
  obtain ⟨pm, hpm, hmpm⟩ := adj_second_of_mem_nbw hMw'
  rw [hMwe] at hmpm
  have hM1 := drop_mem_nbw hMw (show 1 ≤ D by omega)
  have hM1e : (Mw.drop 1).headD X = pm := by rw [List.drop_one, List.headD_eq_head?_getD, hpm]; rfl
  have hM1f : firstStep (Mw.drop 1) = some y := by
    rw [firstStep_drop (by rw [length_of_mem_nbw hMw]; omega), hMwf]
  have hℓpm : ℓ ≠ pm := by intro e; exact notShort _ _ hM1 (by omega) (by rw [hM1e, e])
  obtain ⟨r₃, hmr₃, hr₃ℓ, hr₃pm⟩ := third_nb h.cubic hℓm.symm hmpm hℓpm
  have third : ∀ (z : V) (Z : List V) (c : V), G.Adj m' z → Z ∈ nbw G X D → Z.headD X = z →
      firstStep Z = some c → c ≠ y → z = r₃ := by
    intro z Z c hz hZ hZe hZf hcy
    rcases hg.eq_of_adj_of_three hℓm.symm hmpm hmr₃ hℓpm (Ne.symm hr₃ℓ) (Ne.symm hr₃pm) hz with
      e | e | e
    · exfalso
      have := uniqL D Z hZ le_rfl (by rw [hZe, e])
      rw [this, hLf, Option.some.injEq] at hZf
      exact hcy hZf.symm
    · exfalso
      have := uniqY _ _ D Z hM1 (by omega) hM1f hZ le_rfl (by rw [hZe, hM1e, e])
      rw [this] at hZ
      have := length_of_mem_nbw hZ
      have := length_of_mem_nbw hM1
      omega
    · exact e
  have hr := third r R₁ _ hmr hR₁ hR₁e hR₁f hy0.symm
  have hr' := third r' R₂ _ hmr' hR₂ hR₂e hR₂f hy1.symm
  -- (10) `r₃` has two walks of length `D` from `X`, through `C 1` and `C (-1)`: it is `t`
  have hr₃t := S0d r₃ R₁ R₂ hR₁ hR₂ (by rw [hR₁e, hr]) (by rw [hR₂e, hr'])
    (by rw [hR₁f, hR₂f]; intro e; exact h12 (Option.some.inj e))
  -- (11) the triangle `ℓ, m', t`
  have hmt' : G.Adj m' t := hr₃t ▸ hmr₃
  have w1 : [t, ℓ] ∈ nbw G ℓ 1 :=
    mem_nbw_succ.mpr ⟨t, [ℓ], rfl, mem_nbw_zero.mpr rfl, by simpa using hℓt.symm, by simp⟩
  have w2a : [m', ℓ] ∈ nbw G ℓ 1 :=
    mem_nbw_succ.mpr ⟨m', [ℓ], rfl, mem_nbw_zero.mpr rfl, by simpa using hℓm, by simp⟩
  have w2 : [t, m', ℓ] ∈ nbw G ℓ 2 :=
    mem_nbw_succ.mpr ⟨t, [m', ℓ], rfl, w2a, by simpa using hmt', by simpa using hℓt.ne⟩
  have := h.unique2 ℓ (mem_nbwLE w1 (by omega)) (mem_nbwLE w2 (by omega)) rfl
  simp at this

/-- **Girth at least `2D - 1`** for defect 4: walks of length `≤ D - 1` are unique. -/
theorem gir : Gir G D := h.toGir fun x => h.prop21 x

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
