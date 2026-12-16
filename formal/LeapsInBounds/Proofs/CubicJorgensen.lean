module

public import LeapsInBounds.Proofs.CubicDefectTwo
import Mathlib.Tactic

/-!
# Jørgensen (1992): no cubic graph of diameter `D ≥ 4` has `M(3, D) - 2` vertices

L. K. Jørgensen, Diameters of cubic graphs, Discrete Appl. Math. 37/38 (1992) 347–351.
This file works in the setting `Def2 G D` and builds the contradiction from cycles of length
`2D - 1` and `2D`, following the paper's Lemmas 3 and 4 and its main argument.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicJorgensen

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicDefectTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma getLast?_dropLast_eq_firstStep {l : List V} (hl : 2 ≤ l.length) :
    l.dropLast.getLast? = firstStep l := by
  unfold firstStep
  rw [List.getLast?_eq_getElem?, List.length_dropLast, List.getElem?_dropLast]
  rw [if_pos (by omega)]
  congr 1

/-- Prepend one step `x → u` to a walk from `u`. -/
lemma prepend_step {x u : V} (hxu : G.Adj x u) {k : ℕ} {l : List V} (hl : l ∈ nbw G u k)
    (hf : 1 ≤ k → firstStep l ≠ some x) :
    l.dropLast ++ [u, x] ∈ nbw G x (k + 1) ∧ (l.dropLast ++ [u, x]).headD x = l.headD u ∧
      firstStep (l.dropLast ++ [u, x]) = some u ∧
      ∀ i, i ≤ k → pos x (l.dropLast ++ [u, x]) (i + 1) = pos u l i := by
  have hB : [u, x] ∈ nbw G x 1 :=
    mem_nbw_succ.mpr ⟨u, [x], rfl, mem_nbw_zero.mpr rfl, by simpa using hxu, by simp⟩
  have hjoin : ∀ t ∈ l.dropLast.getLast?, some t ≠ ([u, x] : List V).tail.head? := by
    intro t ht
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mem_nbw_zero.mp hl] at ht; simp at ht
    · rw [getLast?_dropLast_eq_firstStep (by rw [length_of_mem_nbw hl]; omega)] at ht
      intro heq
      simp only [List.tail_cons, List.head?_cons] at heq
      exact hf hk (by rw [ht, heq])
  have hl' : l ∈ nbw G (([u, x] : List V).headD x) k := by simpa using hl
  obtain ⟨hW, hWhead, -⟩ := append_mem_nbw hB hl' hjoin
  refine ⟨by rwa [add_comm] at hW, by rw [hWhead]; rfl, ?_, ?_⟩
  · rw [firstStep_append (by simp)]; simp [firstStep]
  · intro i hi
    rw [pos_append_right hB hl' (by omega) (by omega)]
    simp

lemma firstStep_eq_reverse (l : List V) (hl : 2 ≤ l.length) : firstStep l = l.reverse[1]? := by
  unfold firstStep
  rw [List.getElem?_reverse (by omega)]
  congr 1

lemma firstStep_arc {n : ℕ} (hn : 3 ≤ n) {c : ZMod n → V} (hc : IsCycleMap G n c) (i : ZMod n)
    {k : ℕ} (hk : 1 ≤ k) : firstStep (arc c i k) = some (c (i + 1)) := by
  rw [firstStep_eq_reverse _ (by rw [length_of_mem_nbw (arc_mem_nbw hn hc i k)]; omega)]
  exact reverse_arc_getElem? c i k hk

/-- If `mult w ≤ 2` and two different walks `A₁, A₂` end at `w`, every walk ending at `w` is one
of them. -/
lemma eq_or_eq_of_mult_le_two {x : V} {D : ℕ} {w : V} {A₁ A₂ U : List V}
    (hm : mult (G := G) x D w ≤ 2) (hA₁ : A₁ ∈ nbwLE G x D) (hA₂ : A₂ ∈ nbwLE G x D)
    (hU : U ∈ nbwLE G x D) (h₁ : A₁.headD x = w) (h₂ : A₂.headD x = w) (hUw : U.headD x = w)
    (hne : A₁ ≠ A₂) : U = A₁ ∨ U = A₂ := by
  by_contra hc
  push Not at hc
  have hsub : ({U, A₁, A₂} : Finset (List V)) ⊆ (nbwLE G x D).filter fun l => l.headD x = w := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hU, hUw⟩
    · exact mem_filter.mpr ⟨hA₁, h₁⟩
    · exact mem_filter.mpr ⟨hA₂, h₂⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hc.1, hc.2]), card_pair hne] at hcard
  unfold mult at hm
  omega

/-- The two arcs from `E b` to its antipode on a `2D`-cycle. -/
lemma even_arcs {D : ℕ} (hD : 2 ≤ D) {E : ZMod (2 * D) → V} (hE : IsCycleMap G (2 * D) E)
    (b : ZMod (2 * D)) :
    arc (fun j => E (b + j)) 0 D ∈ nbw G (E b) D ∧ arc (fun j => E (b + -j)) 0 D ∈ nbw G (E b) D ∧
    (arc (fun j => E (b + j)) 0 D).headD (E b) = E (b + D) ∧
    (arc (fun j => E (b + -j)) 0 D).headD (E b) = E (b + D) ∧
    arc (fun j => E (b + j)) 0 D ≠ arc (fun j => E (b + -j)) 0 D ∧
    firstStep (arc (fun j => E (b + j)) 0 D) = some (E (b + 1)) ∧
    firstStep (arc (fun j => E (b + -j)) 0 D) = some (E (b - 1)) ∧
    (∀ m, m ≤ D → pos (E b) (arc (fun j => E (b + j)) 0 D) m = E (b + m)) ∧
    (∀ m, m ≤ D → pos (E b) (arc (fun j => E (b + -j)) 0 D) m = E (b - m)) := by
  have hn : 3 ≤ 2 * D := by omega
  have hE' := hE.shift b
  have hr := hE'.reflect
  have hA := arc_mem_nbw hn hE' 0 D
  have hB := arc_mem_nbw hn hr 0 D
  simp only [neg_zero, add_zero] at hA hB
  have hfA := firstStep_arc hn hE' 0 (k := D) (by omega)
  have hfB := firstStep_arc hn hr 0 (k := D) (by omega)
  simp only [zero_add] at hfA hfB
  have hDD : ((D : ℕ) : ZMod (2 * D)) = -((D : ℕ) : ZMod (2 * D)) := by
    have : ((D : ℕ) : ZMod (2 * D)) + (D : ℕ) = 0 := by
      rw [← Nat.cast_add, show D + D = 2 * D by ring, ZMod.natCast_self]
    linear_combination this
  refine ⟨hA, hB, ?_, ?_, ?_, hfA, by rw [hfB, sub_eq_add_neg], ?_, ?_⟩
  · rw [headD_arc, zero_add]
  · rw [headD_arc, zero_add, ← hDD]
  · intro heq
    rw [heq, hfB, Option.some.injEq] at hfA
    have := hE'.inj hfA
    exact two_ne_zero_zmod hn (by linear_combination -this)
  · intro m hm
    have := pos_arc hn hE' 0 hm
    simp only [add_zero, zero_add] at this
    exact this
  · intro m hm
    have := pos_arc hn hr 0 hm
    simp only [neg_zero, add_zero, zero_add] at this
    rw [this, sub_eq_add_neg]

namespace Def2

variable {D : ℕ} (h : Def2 G D)
include h

/-- **Saturation by a `(2D-1)`-cycle.** Two different walks of length at most `D` from a vertex
of a `(2D-1)`-cycle with a common end are the two arcs of the cycle, so each leaves along the
cycle. -/
theorem sat_odd {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c) (a : ZMod (2 * D - 1))
    {U₁ U₂ : List V} (hU₁ : U₁ ∈ nbwLE G (c a) D) (hU₂ : U₂ ∈ nbwLE G (c a) D)
    (he : U₁.headD (c a) = U₂.headD (c a)) (hne : U₁ ≠ U₂) :
    firstStep U₁ = some (c (a + 1)) ∨ firstStep U₁ = some (c (a - 1)) := by
  have hD := h.four_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  set c' := fun j => c (a + j) with hc'
  have hC' := hC.shift a
  have hc'0 : c' 0 = c a := by simp [c']
  have hr := hC'.reflect
  -- the two repeats of `c a`
  have hm₁ : 2 ≤ mult (G := G) (c a) D (c' (D - 1 : ℕ)) := by
    have := two_le_mult_of_cycle hn hC' (D := D) (k₁ := D - 1) (k₂ := D) (by omega) (by omega)
      (by omega) (by omega) le_rfl
    rw [add_zero] at this; exact this
  have hm₂ : 2 ≤ mult (G := G) (c a) D (c' D) := by
    have := two_le_mult_of_cycle hn hC' (D := D) (k₁ := D) (k₂ := D - 1) (by omega) (by omega)
      (by omega) le_rfl (by omega)
    rw [add_zero] at this; exact this
  have hr12 : c' (D - 1 : ℕ) ≠ c' D := by
    intro heq
    have := hC'.inj heq
    have h1 : ((D - 1 : ℕ) : ZMod (2 * D - 1)) + 1 = (D : ℕ) := by
      push_cast [Nat.cast_sub (show 1 ≤ D by omega)]; ring
    rw [this] at h1
    have : (1 : ZMod (2 * D - 1)) = 0 := by linear_combination h1
    have h1' : ((1 : ℕ) : ZMod (2 * D - 1)) = 0 := by exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h1'
    have := Nat.le_of_dvd (by norm_num) h1'
    omega
  -- the end of `U₁` is a repeat, so it is one of the two
  have hw := two_le_mult hU₁ hU₂ hne rfl he.symm
  set w := U₁.headD (c a)
  -- arcs ending at a repeat, and their first steps
  have arcs : ∀ k₁ k₂ : ℕ, k₁ + k₂ = 2 * D - 1 → 1 ≤ k₁ → 1 ≤ k₂ → k₁ ≤ D → k₂ ≤ D →
      w = c' k₁ → mult (G := G) (c a) D w ≤ 2 →
      firstStep U₁ = some (c (a + 1)) ∨ firstStep U₁ = some (c (a - 1)) := by
    intro k₁ k₂ hk hk1 hk2 hkD1 hkD2 hwk hm
    have hA₁ := arc_mem_nbw hn hC' 0 k₁
    have hA₂ := arc_mem_nbw hn hr 0 k₂
    simp only [neg_zero, add_zero] at hA₁ hA₂
    have hend₂ : (arc (fun j => c' (-j)) 0 k₂).headD (c a) = c' k₁ := by
      rw [headD_arc]
      have : ((k₁ : ℕ) : ZMod (2 * D - 1)) + (k₂ : ℕ) = 0 := by
        rw [← Nat.cast_add, hk, ZMod.natCast_self]
      exact congrArg c' (by linear_combination -this)
    have hfs₁ := firstStep_arc hn hC' 0 hk1
    have hfs₂ := firstStep_arc hn hr 0 hk2
    have hneA : arc c' 0 k₁ ≠ arc (fun j => c' (-j)) 0 k₂ := by
      intro heq
      rw [heq, hfs₂, Option.some.injEq] at hfs₁
      have := hC'.inj hfs₁
      exact two_ne_zero_zmod hn (by linear_combination -this)
    rcases eq_or_eq_of_mult_le_two hm (mem_nbwLE hA₁ hkD1) (mem_nbwLE hA₂ hkD2) hU₁
      (by rw [headD_arc, zero_add]; exact hwk.symm) (by rw [hend₂]; exact hwk.symm) rfl hneA
      with hU | hU
    · left; rw [hU, hfs₁]; simp [c']
    · right; rw [hU, hfs₂]; simp [c', sub_eq_add_neg]
  by_cases hw1 : w = c' (D - 1 : ℕ)
  · exact arcs (D - 1) D (by omega) (by omega) (by omega) (by omega) le_rfl hw1
      (hw1 ▸ h.mult_le_two_of_two_repeats (c a) hm₁ hm₂ hr12)
  · by_cases hw2 : w = c' D
    · exact arcs D (D - 1) (by omega) (by omega) (by omega) le_rfl (by omega) hw2
        (hw2 ▸ h.mult_le_two_of_two_repeats (c a) hm₂ hm₁ (Ne.symm hr12))
    · have := h.mult_le_one_of_two_repeats (c a) hm₁ hm₂ hr12 hw1 hw2
      omega

/-- **Ears of a `(2D-1)`-cycle are long.** A walk `W` from `c a` that leaves the cycle (its first
step is not `c (a ± 1)`) and reaches `c (a + k)`, `k ≥ 1`, arriving from a vertex other than
`c (a + k - 1)`, has `|W| + k > 2D`. -/
theorem ear_odd {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c) (a : ZMod (2 * D - 1))
    {ℓ k : ℕ} {W : List V} (hW : W ∈ nbw G (c a) ℓ)
    (hf₁ : firstStep W ≠ some (c (a + 1))) (hf₂ : firstStep W ≠ some (c (a - 1)))
    (hk1 : 1 ≤ k) (hℓ1 : 1 ≤ ℓ) (hlen : ℓ + k ≤ 2 * D)
    (hend : W.headD (c a) = c (a + k)) (hpred : W.tail.head? ≠ some (c (a + (k - 1 : ℕ)))) :
    False := by
  have hD := h.four_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  have hA := arc_mem_nbw hn hC a k
  have hAend : (arc c a k).headD (c a) = c (a + k) := headD_arc c a _ k
  have hApred : (arc c a k).tail.head? = some (c (a + (k - 1 : ℕ))) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [arc, List.tail_cons, head?_arc, Nat.add_sub_cancel]
  have hAfs := firstStep_arc hn hC a hk1
  have hjunc : W.tail.head? ≠ (arc c a k).tail.head? := by rw [hApred]; exact hpred
  have hfirst : firstStep W ≠ firstStep (arc c a k) := by rw [hAfs]; exact hf₁
  have heads : W.headD (c a) = (arc c a k).headD (c a) := by rw [hend, hAend]
  rcases le_total k ℓ with hle | hle
  · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, hfs₁, -, hUne⟩ :=
      rebalance (R := D) hW hA heads hjunc hfirst hlen hle hk1
    rcases sat_odd h hC a hU₁ hU₂ hUe hUne with h' | h'
    · exact hf₁ (hfs₁ ▸ h')
    · exact hf₂ (hfs₁ ▸ h')
  · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, -, hfs₂, hUne⟩ :=
      rebalance (R := D) hA hW heads.symm (Ne.symm hjunc) (Ne.symm hfirst) (by omega) hle hℓ1
    rcases sat_odd h hC a hU₂ hU₁ hUe.symm (Ne.symm hUne) with h' | h'
    · exact hf₁ (hfs₂ ▸ h')
    · exact hf₂ (hfs₂ ▸ h')

/-- Ears in either direction: a walk from `c a` leaving the cycle and arriving at another cycle
vertex from off the cycle has length at least `D + 2`. -/
theorem ear_odd' {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c) (a : ZMod (2 * D - 1))
    {ℓ : ℕ} {W : List V} (hW : W ∈ nbw G (c a) ℓ)
    (hf₁ : firstStep W ≠ some (c (a + 1))) (hf₂ : firstStep W ≠ some (c (a - 1)))
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ D + 1) {m : ZMod (2 * D - 1)} (hend : W.headD (c a) = c m)
    (hma : m ≠ a) (hpred : ∀ p ∈ W.tail.head?, p ∉ Set.range c) : False := by
  have hD := h.four_le
  have : NeZero (2 * D - 1) := ⟨by omega⟩
  set v := (m - a).val with hv
  have hvlt : v < 2 * D - 1 := ZMod.val_lt _
  have hv0 : v ≠ 0 := by
    intro h0
    rw [hv, ZMod.val_eq_zero, sub_eq_zero] at h0
    exact hma h0
  have hmv : m = a + (v : ℕ) := by rw [hv, ZMod.natCast_zmod_val]; ring
  rcases Nat.lt_or_ge v D with hvD | hvD
  · refine ear_odd h hC a hW hf₁ hf₂ (k := v) (by omega) hℓ1 (by omega) (by rw [hend, hmv]) ?_
    intro hp
    exact hpred _ (by rw [hp]; rfl) ⟨_, rfl⟩
  · -- go the other way round
    have hC' : IsCycleMap G (2 * D - 1) fun j => c (a + -j) := (hC.shift a).reflect
    have h0 : (fun j => c (a + -j)) 0 = c a := by simp
    set k := 2 * D - 1 - v with hk
    refine ear_odd h hC' 0 (W := W) (ℓ := ℓ) (k := k) (by simpa using hW) ?_ ?_ (by omega) hℓ1
      (by omega) ?_ ?_
    · simpa [sub_eq_add_neg] using hf₂
    · simpa using hf₁
    · simp only [neg_zero, add_zero, zero_add]
      rw [hend, hmv]
      congr 1
      have : ((v : ℕ) : ZMod (2 * D - 1)) + (k : ℕ) = 0 := by
        rw [← Nat.cast_add, show v + k = 2 * D - 1 by omega, ZMod.natCast_self]
      linear_combination this
    · intro hp
      exact hpred _ (by rw [hp]; rfl) ⟨_, rfl⟩

/-- **Main step, part 1** ([J92], proof of Theorem 1). Let `C` be a `(2D-1)`-cycle, `y' ∉ C` a
neighbour of `y = c 0`, and `u ≠ y` a neighbour of `y'`. A walk `P` of length at most `D` from `u`
to `z₁ = c (D - 1)` has length exactly `D`, does not start with `y'`, and reaches `z₁` from off the
cycle. -/
theorem main_part1 {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c) {y' u : V}
    (hy' : G.Adj (c 0) y') (hy'C : y' ∉ Set.range c) (hu : G.Adj y' u) (hu0 : u ≠ c 0)
    {ℓ : ℕ} {P : List V} (hP : P ∈ nbw G u ℓ) (hℓ : ℓ ≤ D)
    (hPend : P.headD u = c ((D - 1 : ℕ) : ZMod (2 * D - 1))) :
    ℓ = D ∧ firstStep P ≠ some y' ∧ ∀ s ∈ P.tail.head?, s ∉ Set.range c := by
  classical
  have hD := h.four_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  have hA := arc_mem_nbw hn hC 0 (D - 1)
  have hAend : (arc c 0 (D - 1)).headD (c 0) = c ((D - 1 : ℕ) : ZMod (2 * D - 1)) := by
    rw [headD_arc, zero_add]
  have hAfs := firstStep_arc hn hC 0 (show 1 ≤ D - 1 by omega)
  have hnotC : ∀ m, y' ≠ c m := fun m he => hy'C ⟨m, he.symm⟩
  -- `P` does not start with `y'`
  have hfs : firstStep P ≠ some y' := by
    intro hfs
    rcases ℓ with _ | ℓ₀
    · rw [mem_nbw_zero.mp hP] at hfs
      simp [firstStep] at hfs
      exact hu.ne hfs.symm
    obtain ⟨s, hs, hP1, hP1head⟩ := dropLast_mem_nbw hP
    rw [hfs, Option.some.injEq] at hs
    subst hs
    by_cases hfs1 : firstStep P.dropLast = some (c 0)
    · rcases ℓ₀ with _ | ℓ₁
      · rw [mem_nbw_zero.mp hP1] at hfs1
        simp [firstStep] at hfs1
        exact hnotC 0 hfs1
      obtain ⟨t, ht, hP2, hP2head⟩ := dropLast_mem_nbw hP1
      rw [hfs1, Option.some.injEq] at ht
      subst ht
      have := h.unique (c 0) (mem_nbwLE hP2 (by omega)) (mem_nbwLE hA le_rfl)
        (by rw [hP2head, hP1head, hPend, hAend])
      have e1 := length_of_mem_nbw hP2
      have e2 := length_of_mem_nbw hA
      rw [this] at e1
      omega
    · have hB1 : [y', c 0] ∈ nbw G (c 0) 1 :=
        mem_nbw_succ.mpr ⟨y', [c 0], rfl, mem_nbw_zero.mpr rfl, hy', by simp⟩
      have hjoin : ∀ t ∈ P.dropLast.dropLast.getLast?, some t ≠ ([y', c 0] : List V).tail.head? := by
        intro t ht
        rcases ℓ₀ with _ | ℓ₁
        · rw [mem_nbw_zero.mp hP1] at ht; simp at ht
        · rw [getLast?_dropLast_eq_firstStep (by rw [length_of_mem_nbw hP1]; omega)] at ht
          intro heq
          simp only [List.tail_cons, List.head?_cons] at heq
          exact hfs1 (by rw [ht, heq])
      obtain ⟨hW, hWhead, -⟩ := append_mem_nbw hB1 (k := ℓ₀) (p := P.dropLast) (by simpa using hP1) hjoin
      have hWfs : firstStep (P.dropLast.dropLast ++ [y', c 0]) = some y' :=
        by rw [firstStep_append (by simp)]; simp [firstStep]
      have hWend : (P.dropLast.dropLast ++ [y', c 0]).headD (c 0) = c ((D - 1 : ℕ) : ZMod (2 * D - 1)) := by
        rw [hWhead]; simp only [List.headD_cons]; rw [hP1head, hPend]
      have hne : P.dropLast.dropLast ++ [y', c 0] ≠ arc c 0 (D - 1) := by
        intro heq
        rw [heq, hAfs, Option.some.injEq] at hWfs
        exact hnotC _ hWfs.symm
      rcases sat_odd h hC 0 (mem_nbwLE hW (by omega)) (mem_nbwLE hA (by omega))
        (by rw [hWend, hAend]) hne with h' | h' <;>
      · rw [hWfs, Option.some.injEq] at h'
        exact hnotC _ h'
  -- the walk `y, y', u, P`
  have hB1 : [y', c 0] ∈ nbw G (c 0) 1 :=
    mem_nbw_succ.mpr ⟨y', [c 0], rfl, mem_nbw_zero.mpr rfl, hy', by simp⟩
  have hB : [u, y', c 0] ∈ nbw G (c 0) 2 :=
    mem_nbw_succ.mpr ⟨u, [y', c 0], rfl, hB1, by simpa using hu, by simpa using hu0⟩
  have hjoin : ∀ t ∈ P.dropLast.getLast?, some t ≠ ([u, y', c 0] : List V).tail.head? := by
    intro t ht
    rcases ℓ with _ | ℓ₀
    · rw [mem_nbw_zero.mp hP] at ht; simp at ht
    · rw [getLast?_dropLast_eq_firstStep (by rw [length_of_mem_nbw hP]; omega)] at ht
      intro heq
      simp only [List.tail_cons, List.head?_cons] at heq
      exact hfs (by rw [ht, heq])
  obtain ⟨hW, hWhead, hWtail⟩ := append_mem_nbw hB (k := ℓ) (p := P) (by simpa using hP) hjoin
  set W := P.dropLast ++ [u, y', c 0] with hWdef
  have hWend : W.headD (c 0) = c ((D - 1 : ℕ) : ZMod (2 * D - 1)) := by
    rw [hWhead]; simpa using hPend
  have hWfs : firstStep W = some y' := by
    rw [hWdef, firstStep_append (by simp)]; simp [firstStep]
  obtain ⟨k, hk1, hk, hkC, hbefore⟩ := first_hit_after hW (by omega)
    (fun v => v ∈ Set.range c) (by rw [hWend]; exact ⟨_, rfl⟩)
  obtain ⟨m, hm⟩ := hkC
  have hpos1 : pos (c 0) W 1 = y' := by
    have := firstStep_pos_one hW (by omega)
    rw [hWfs, Option.some.injEq] at this
    exact this.symm
  have hk2 : 2 ≤ k := by
    by_contra h1
    have : k = 1 := by omega
    rw [this, hpos1] at hm
    exact hnotC m hm.symm
  -- the first return to the cycle is not before position `D + 2`
  have hkD : D + 2 ≤ k := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hW', hW'end⟩ := prefix_mem_nbw hW hk
    have hW'fs : firstStep (W.drop (2 + ℓ - k)) = some y' := by
      rw [firstStep_prefix hW hk1 hk, hWfs]
    have hW'pred := pred_prefix hW hk1 hk
    have hpredoff : pos (c 0) W (k - 1) ∉ Set.range c := hbefore (k - 1) (by omega) (by omega)
    by_cases hm0 : m = 0
    · subst hm0
      rcases Nat.lt_or_ge k (D + 1) with hkD' | hkD'
      · exact h.no_closed (c 0) hW' (by omega) (by omega) (by rw [hW'end, ← hm])
      · -- `k = D + 1`: the walk returns to `y` through `y'`
        have hkeq : k = D + 1 := by omega
        have hadj := adj_pos hW (show D < 2 + ℓ by omega)
        rw [show D + 1 = k by omega, ← hm] at hadj
        have hc10 : c 1 ≠ c (-1) := by
          intro heq
          have := hC.inj heq
          exact two_ne_zero_zmod hn (by linear_combination this)
        have hneib : ∀ t, G.Adj (c 0) t → t ∉ Set.range c → t = y' := by
          intro t ht htC
          have h1 := hC.adj 0
          have h2 := (hC.adj (-1)).symm
          simp only [zero_add, neg_add_cancel] at h1 h2
          rcases h.eq_of_adj_of_three h1 h2 hy' hc10 (fun e => hnotC 1 e.symm)
            (fun e => hnotC (-1) e.symm) ht with e | e | e
          · exact absurd ⟨1, e.symm⟩ htC
          · exact absurd ⟨-1, e.symm⟩ htC
          · exact e
        have hD' : pos (c 0) W D = y' :=
          hneib _ hadj.symm (hbefore D (by omega) (by omega))
        obtain ⟨hWD, -⟩ := prefix_mem_nbw hW (show D ≤ 2 + ℓ by omega)
        have := h.pos_inj (c 0) hWD le_rfl (a := 1) (b := D) (by omega) le_rfl
          (by rw [pos_prefix hW (by omega) (by omega), pos_prefix hW (by omega) le_rfl, hpos1, hD'])
        omega
    · refine ear_odd' h hC 0 hW' ?_ ?_ (by omega) (by omega) (m := m) (by rw [hW'end, hm]) hm0 ?_
      · rw [hW'fs]; intro e; exact hnotC _ (Option.some.inj e)
      · rw [hW'fs]; intro e; exact hnotC _ (Option.some.inj e)
      · intro p hp
        rw [hW'pred, Option.mem_def, Option.some.injEq] at hp
        rw [← hp]; exact hpredoff
  have hℓD : ℓ = D := by omega
  refine ⟨hℓD, hfs, ?_⟩
  intro s hs
  have hWt := hWtail (by omega)
  have hpW := pred_prefix hW (show 1 ≤ 2 + ℓ by omega) le_rfl
  rw [Nat.sub_self, List.drop_zero, hWt, hs] at hpW
  rw [Option.some.injEq] at hpW
  rw [hpW]
  exact hbefore _ (by omega) (by omega)

/-- **Main step, part 2.** With `y', u` as in `main_part1` and `z'` the neighbour of
`z₁ = c (D - 1)` off the cycle, there is a walk of length `D - 1` from `u` to `z'` that does not
start with `y'`. -/
theorem main_part2 {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c) {y' u z' : V}
    (hy' : G.Adj (c 0) y') (hy'C : y' ∉ Set.range c) (hu : G.Adj y' u) (hu0 : u ≠ c 0)
    (hz' : G.Adj (c ((D - 1 : ℕ) : ZMod (2 * D - 1))) z') (hz'C : z' ∉ Set.range c) :
    ∃ Q, Q ∈ nbw G u (D - 1) ∧ Q.headD u = z' ∧ firstStep Q ≠ some y' := by
  have hD := h.four_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  set z := c ((D - 1 : ℕ) : ZMod (2 * D - 1))
  obtain ⟨P, hP, hPend, -⟩ := exists_nbw_of_dist h.conn u (G.dist u z) z rfl
  have hℓ := h.diam u z
  obtain ⟨hℓD, hfs, hpred⟩ := main_part1 h hC hy' hy'C hu hu0 hP hℓ hPend
  rw [hℓD] at hP
  obtain ⟨s, hs, hsadj⟩ := adj_second_of_mem_nbw (show P ∈ nbw G u (D - 1 + 1) by
    rwa [show D - 1 + 1 = D by omega])
  rw [hPend] at hsadj
  have hsC := hpred s (by rw [hs]; rfl)
  -- `s` is the neighbour of `z` off the cycle
  have hsz : s = z' := by
    have h1 := hC.adj ((D - 1 : ℕ) : ZMod (2 * D - 1))
    have h2 := (hC.adj (((D - 1 : ℕ) : ZMod (2 * D - 1)) - 1)).symm
    rw [sub_add_cancel] at h2
    have hne12 : c (((D - 1 : ℕ) : ZMod (2 * D - 1)) + 1) ≠ c (((D - 1 : ℕ) : ZMod (2 * D - 1)) - 1) := by
      intro heq
      have := hC.inj heq
      exact two_ne_zero_zmod hn (by linear_combination this)
    rcases h.eq_of_adj_of_three h1 h2 hz' hne12 (fun e => hz'C ⟨_, e⟩) (fun e => hz'C ⟨_, e⟩) hsadj
      with e | e | e
    · exact absurd ⟨_, e.symm⟩ hsC
    · exact absurd ⟨_, e.symm⟩ hsC
    · exact e
  have hQ := drop_mem_nbw hP (show 1 ≤ D by omega)
  refine ⟨P.drop 1, by simpa using hQ, ?_, ?_⟩
  · rw [← hsz]
    have hlen := length_of_mem_nbw hP
    rcases hd : P with _ | ⟨a, r⟩
    · rw [hd] at hlen; simp at hlen
    · rw [hd] at hs
      simp only [List.tail_cons] at hs
      simp only [List.drop_succ_cons, List.drop_zero]
      rcases r with _ | ⟨b, r'⟩
      · simp at hs
      · simp only [List.head?_cons, Option.some.injEq] at hs
        simp [hs]
  · rw [firstStep_drop (by rw [length_of_mem_nbw hP]; omega)]
    exact hfs

/-- The vertex `z'` is a repeat of `y'`: the walks `y', y₁, …, z'` and `y', y₂, …, z'`. -/
theorem repeat_at_y' {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c) {y' y₁ y₂ z' : V}
    (hy' : G.Adj (c 0) y') (hy'C : y' ∉ Set.range c) (h₁ : G.Adj y' y₁) (h₂ : G.Adj y' y₂)
    (h₁0 : y₁ ≠ c 0) (h₂0 : y₂ ≠ c 0) (h12 : y₁ ≠ y₂)
    (hz' : G.Adj (c ((D - 1 : ℕ) : ZMod (2 * D - 1))) z') (hz'C : z' ∉ Set.range c) :
    2 ≤ mult (G := G) y' D z' := by
  have hD := h.four_le
  have walk : ∀ u, G.Adj y' u → u ≠ c 0 →
      ∃ W, W ∈ nbw G y' D ∧ W.headD y' = z' ∧ firstStep W = some u := by
    intro u hu hu0
    obtain ⟨Q, hQ, hQend, hQfs⟩ := main_part2 h hC hy' hy'C hu hu0 hz' hz'C
    have hB : [u, y'] ∈ nbw G y' 1 :=
      mem_nbw_succ.mpr ⟨u, [y'], rfl, mem_nbw_zero.mpr rfl, by simpa using hu, by simp⟩
    have hjoin : ∀ t ∈ Q.dropLast.getLast?, some t ≠ ([u, y'] : List V).tail.head? := by
      intro t ht
      rw [getLast?_dropLast_eq_firstStep (by rw [length_of_mem_nbw hQ]; omega)] at ht
      intro heq
      simp only [List.tail_cons, List.head?_cons] at heq
      exact hQfs (by rw [ht, heq])
    obtain ⟨hW, hWhead, -⟩ := append_mem_nbw hB (k := D - 1) (p := Q) (by simpa using hQ) hjoin
    refine ⟨Q.dropLast ++ [u, y'], by rwa [show 1 + (D - 1) = D by omega] at hW, ?_, ?_⟩
    · rw [hWhead]; simpa using hQend
    · rw [firstStep_append (by simp)]; simp [firstStep]
  obtain ⟨W₁, hW₁, hW₁e, hW₁f⟩ := walk y₁ h₁ h₁0
  obtain ⟨W₂, hW₂, hW₂e, hW₂f⟩ := walk y₂ h₂ h₂0
  apply two_le_mult (mem_nbwLE hW₁ le_rfl) (mem_nbwLE hW₂ le_rfl) _ hW₁e hW₂e
  intro heq
  rw [heq, hW₂f, Option.some.injEq] at hW₁f
  exact h12 hW₁f.symm

/-- A repeat pair at a vertex of a `(2D-1)`-cycle consists of walks of different lengths
(`D - 1` and `D`). -/
theorem sat_odd_len {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c)
    (a : ZMod (2 * D - 1)) {L₁ L₂ : ℕ} {U₁ U₂ : List V} (hU₁ : U₁ ∈ nbw G (c a) L₁)
    (hU₂ : U₂ ∈ nbw G (c a) L₂) (hL₁ : L₁ ≤ D) (hL₂ : L₂ ≤ D)
    (he : U₁.headD (c a) = U₂.headD (c a)) (hne : U₁ ≠ U₂) : L₁ ≠ L₂ := by
  have hD := h.four_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  set c' := fun j => c (a + j) with hc'
  have hC' := hC.shift a
  have hr := hC'.reflect
  have hm : ∀ k₁ k₂ : ℕ, k₁ + k₂ = 2 * D - 1 → 1 ≤ k₁ → 1 ≤ k₂ → k₁ ≤ D → k₂ ≤ D →
      2 ≤ mult (G := G) (c a) D (c' k₁) := by
    intro k₁ k₂ hk h1 h2 h3 h4
    have := two_le_mult_of_cycle hn hC' (D := D) hk h1 h2 h3 h4
    rw [add_zero] at this; exact this
  have hm₁ := hm (D - 1) D (by omega) (by omega) (by omega) (by omega) le_rfl
  have hm₂ := hm D (D - 1) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hr12 : c' (D - 1 : ℕ) ≠ c' D := by
    intro heq
    have := hC'.inj heq
    have h1 : ((D - 1 : ℕ) : ZMod (2 * D - 1)) + 1 = (D : ℕ) := by
      push_cast [Nat.cast_sub (show 1 ≤ D by omega)]; ring
    rw [this] at h1
    have : (1 : ZMod (2 * D - 1)) = 0 := by linear_combination h1
    have h1' : ((1 : ℕ) : ZMod (2 * D - 1)) = 0 := by exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h1'
    have := Nat.le_of_dvd (by norm_num) h1'
    omega
  have hw := two_le_mult (mem_nbwLE hU₁ hL₁) (mem_nbwLE hU₂ hL₂) hne rfl he.symm
  set w := U₁.headD (c a)
  have pair : ∀ k₁ k₂ : ℕ, k₁ + k₂ = 2 * D - 1 → 1 ≤ k₁ → 1 ≤ k₂ → k₁ ≤ D → k₂ ≤ D → k₁ ≠ k₂ →
      w = c' k₁ → mult (G := G) (c a) D w ≤ 2 → L₁ ≠ L₂ := by
    intro k₁ k₂ hk hk1 hk2 hkD1 hkD2 hk12 hwk hmw
    have hA₁ := arc_mem_nbw hn hC' 0 k₁
    have hA₂ := arc_mem_nbw hn hr 0 k₂
    simp only [neg_zero, add_zero] at hA₁ hA₂
    have hend₂ : (arc (fun j => c' (-j)) 0 k₂).headD (c a) = c' k₁ := by
      rw [headD_arc]
      have : ((k₁ : ℕ) : ZMod (2 * D - 1)) + (k₂ : ℕ) = 0 := by
        rw [← Nat.cast_add, hk, ZMod.natCast_self]
      exact congrArg c' (by linear_combination -this)
    have hneA : arc c' 0 k₁ ≠ arc (fun j => c' (-j)) 0 k₂ := by
      intro heq
      have := congrArg List.length heq
      rw [length_of_mem_nbw hA₁, length_of_mem_nbw hA₂] at this
      omega
    have e₁ := eq_or_eq_of_mult_le_two hmw (mem_nbwLE hA₁ hkD1) (mem_nbwLE hA₂ hkD2)
      (mem_nbwLE hU₁ hL₁) (by rw [headD_arc, zero_add]; exact hwk.symm)
      (by rw [hend₂]; exact hwk.symm) rfl hneA
    have e₂ := eq_or_eq_of_mult_le_two hmw (mem_nbwLE hA₁ hkD1) (mem_nbwLE hA₂ hkD2)
      (mem_nbwLE hU₂ hL₂) (by rw [headD_arc, zero_add]; exact hwk.symm)
      (by rw [hend₂]; exact hwk.symm) he.symm hneA
    have l₁ := length_of_mem_nbw hU₁
    have l₂ := length_of_mem_nbw hU₂
    have a₁ := length_of_mem_nbw hA₁
    have a₂ := length_of_mem_nbw hA₂
    intro hL
    rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
    · exact hne (e₁.trans e₂.symm)
    · rw [e₁] at l₁; rw [e₂] at l₂; omega
    · rw [e₁] at l₁; rw [e₂] at l₂; omega
    · exact hne (e₁.trans e₂.symm)
  by_cases hw1 : w = c' (D - 1 : ℕ)
  · exact pair (D - 1) D (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) hw1
      (hw1 ▸ h.mult_le_two_of_two_repeats (c a) hm₁ hm₂ hr12)
  · by_cases hw2 : w = c' D
    · exact pair D (D - 1) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) hw2
        (hw2 ▸ h.mult_le_two_of_two_repeats (c a) hm₂ hm₁ (Ne.symm hr12))
    · have := h.mult_le_one_of_two_repeats (c a) hm₁ hm₂ hr12 hw1 hw2
      omega

/-- No vertex lies on both a `(2D-1)`-cycle and a `2D`-cycle. -/
theorem not_odd_and_even {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c)
    {e : ZMod (2 * D) → V} (hE : IsCycleMap G (2 * D) e) {a : ZMod (2 * D - 1)} {b : ZMod (2 * D)}
    (hab : c a = e b) : False := by
  have hD := h.four_le
  have hn : 3 ≤ 2 * D := by omega
  have hE' := hE.shift b
  have hr := hE'.reflect
  have hA₁ := arc_mem_nbw hn hE' 0 D
  have hA₂ := arc_mem_nbw hn hr 0 D
  simp only [neg_zero, add_zero] at hA₁ hA₂
  rw [← hab] at hA₁ hA₂
  have hend : (arc (fun j => e (b + j)) 0 D).headD (c a) =
      (arc (fun j => (fun j => e (b + j)) (-j)) 0 D).headD (c a) := by
    rw [headD_arc, headD_arc]
    simp only [zero_add]
    congr 1
    have : ((D : ℕ) : ZMod (2 * D)) + (D : ℕ) = 0 := by
      rw [← Nat.cast_add, show D + D = 2 * D by ring, ZMod.natCast_self]
    linear_combination this
  have hne : arc (fun j => e (b + j)) 0 D ≠ arc (fun j => (fun j => e (b + j)) (-j)) 0 D := by
    intro heq
    have f₁ := firstStep_arc hn hE' 0 (k := D) (by omega)
    have f₂ := firstStep_arc hn hr 0 (k := D) (by omega)
    rw [heq, f₂, Option.some.injEq] at f₁
    have := hE'.inj f₁
    exact two_ne_zero_zmod hn (by linear_combination -this)
  exact sat_odd_len h hC a hA₁ hA₂ le_rfl le_rfl hend hne rfl

lemma reflect_D_sub_one {D : ℕ} (hD : 1 ≤ D) :
    -(((D - 1 : ℕ) : ZMod (2 * D - 1))) = ((D : ℕ) : ZMod (2 * D - 1)) := by
  have : ((D - 1 : ℕ) : ZMod (2 * D - 1)) + (D : ℕ) = 0 := by
    rw [← Nat.cast_add, show D - 1 + D = 2 * D - 1 by omega, ZMod.natCast_self]
  linear_combination -this

/-- **(S1)** The walks from `y₁` to `z₁'` and to `z₂'` leave `y₁` in different directions. -/
theorem first_steps_differ {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c)
    {y' y₁ y₂ z₁' z₂' : V} (hy' : G.Adj (c 0) y') (hy'C : y' ∉ Set.range c)
    (h₁ : G.Adj y' y₁) (h₂ : G.Adj y' y₂) (h₁0 : y₁ ≠ c 0) (h₂0 : y₂ ≠ c 0) (h12 : y₁ ≠ y₂)
    (hz₁ : G.Adj (c ((D - 1 : ℕ) : ZMod (2 * D - 1))) z₁') (hz₁C : z₁' ∉ Set.range c)
    (hz₂ : G.Adj (c ((D : ℕ) : ZMod (2 * D - 1))) z₂') (hz₂C : z₂' ∉ Set.range c)
    {P Q : List V} (hP : P ∈ nbw G y₁ (D - 1)) (hPe : P.headD y₁ = z₁') (hPf : firstStep P ≠ some y')
    (hQ : Q ∈ nbw G y₁ (D - 1)) (hQe : Q.headD y₁ = z₂') (hQf : firstStep Q ≠ some y') :
    firstStep P ≠ firstStep Q := by
  intro hfs
  have hD := h.four_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  set z₁ := c ((D - 1 : ℕ) : ZMod (2 * D - 1))
  set z₂ := c ((D : ℕ) : ZMod (2 * D - 1))
  -- the reflected cycle has `z₂` in the place of `z₁`
  have hC' := hC.reflect
  have hC'0 : (fun j => c (-j)) 0 = c 0 := by simp
  have hrange : Set.range (fun j => c (-j)) = Set.range c := by
    ext v; constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨-j, by simp⟩
  have h1D : 1 ≤ D := by omega
  have hz₂' : c (-(((D - 1 : ℕ) : ZMod (2 * D - 1)))) = z₂ := by
    rw [reflect_D_sub_one h h1D]
  -- the vertices before `z₁'` on `P` and before `z₂'` on `Q` are not `z₁`, `z₂`
  have predP : ∀ t ∈ P.tail.head?, t ≠ z₁ := by
    intro t ht heq
    have hd := drop_mem_nbw hP (show 1 ≤ D - 1 by omega)
    have hdh : (P.drop 1).headD y₁ = z₁ := by
      rcases hp : P with _ | ⟨a, r⟩
      · exact absurd hp (ne_nil_of_mem_nbw hP)
      · rw [hp] at ht; rcases r with _ | ⟨b, r'⟩
        · simp at ht
        · simp only [List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ht
          simp [ht, heq]
    have := (main_part1 h hC hy' hy'C h₁ h₁0 hd (by omega) hdh).1
    omega
  have predQ : ∀ t ∈ Q.tail.head?, t ≠ z₂ := by
    intro t ht heq
    have hd := drop_mem_nbw hQ (show 1 ≤ D - 1 by omega)
    have hdh : (Q.drop 1).headD y₁ = c (-(((D - 1 : ℕ) : ZMod (2 * D - 1)))) := by
      rw [hz₂']
      rcases hq : Q with _ | ⟨a, r⟩
      · exact absurd hq (ne_nil_of_mem_nbw hQ)
      · rw [hq] at ht; rcases r with _ | ⟨b, r'⟩
        · simp at ht
        · simp only [List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ht
          simp [ht, heq]
    have := (main_part1 h hC' (by simpa using hy') (by rwa [hrange]) h₁ (by simpa using h₁0) hd
      (by omega) hdh).1
    omega
  -- the common first step `s`
  obtain ⟨s, hPs, hPd, hPdh⟩ := dropLast_mem_nbw (show P ∈ nbw G y₁ (D - 2 + 1) by
    rwa [show D - 2 + 1 = D - 1 by omega])
  obtain ⟨s', hQs, hQd, hQdh⟩ := dropLast_mem_nbw (show Q ∈ nbw G y₁ (D - 2 + 1) by
    rwa [show D - 2 + 1 = D - 1 by omega])
  rw [hfs, hQs, Option.some.injEq] at hPs
  have hss := hPs.symm
  subst hss
  -- two walks from `s` to `z₁`: along `P`, and along `Q` then `z₂`
  have hPt := tail_head?_dropLast (l := P) (by rw [length_of_mem_nbw hP]; omega)
  have hQt := tail_head?_dropLast (l := Q) (by rw [length_of_mem_nbw hQ]; omega)
  have hW₁ : z₁ :: P.dropLast ∈ nbw G s (D - 2 + 1) := by
    refine mem_nbw_succ.mpr ⟨z₁, P.dropLast, rfl, hPd, by rw [hPdh, hPe]; exact hz₁.symm, ?_⟩
    rw [hPt]; intro e; exact predP z₁ (by rw [← e]; rfl) rfl
  have hz₂z₁ : G.Adj z₂ z₁ := by
    have := hC.adj ((D - 1 : ℕ) : ZMod (2 * D - 1))
    rw [show ((D - 1 : ℕ) : ZMod (2 * D - 1)) + 1 = ((D : ℕ) : ZMod (2 * D - 1)) by
      push_cast [Nat.cast_sub (show 1 ≤ D by omega)]; ring] at this
    exact this.symm
  have hW₂' : z₂ :: Q.dropLast ∈ nbw G s (D - 2 + 1) := by
    refine mem_nbw_succ.mpr ⟨z₂, Q.dropLast, rfl, hQd, by rw [hQdh, hQe]; exact hz₂.symm, ?_⟩
    rw [hQt]; intro e; exact predQ z₂ (by rw [← e]; rfl) rfl
  have hW₂ : z₁ :: z₂ :: Q.dropLast ∈ nbw G s (D - 2 + 1 + 1) := by
    refine mem_nbw_succ.mpr ⟨z₁, _, rfl, hW₂', by simpa using hz₂z₁, ?_⟩
    simp only [List.tail_cons]
    have hne := ne_nil_of_mem_nbw hQd
    rcases hq : Q.dropLast with _ | ⟨a, r⟩
    · exact absurd hq hne
    · rw [hq] at hQdh
      simp only [List.headD_cons] at hQdh
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      rw [hQdh, hQe]
      intro e; exact hz₂C ⟨_, e⟩
  have hne : z₁ :: P.dropLast ≠ z₁ :: z₂ :: Q.dropLast := by
    intro e
    have := congrArg List.length e
    rw [length_of_mem_nbw hW₁, length_of_mem_nbw hW₂] at this
    omega
  obtain ⟨Codd, hCodd, hCodd1, -⟩ := h.cycle_of_repeat s hW₁ hW₂ (by omega) (by omega) rfl hne
    (2 * D - 1) (by omega)
  have hCodd0 : Codd 0 = s := by
    have := hCodd1 0 (by omega)
    rw [Nat.cast_zero, pos_zero hW₁] at this
    exact this
  -- the `2D`-cycle through `y'`, `y₁`, `s`
  obtain ⟨P₂, hP₂, hP₂e, hP₂f⟩ := main_part2 h hC hy' hy'C h₂ h₂0 hz₁ hz₁C
  obtain ⟨hWP, hWPe, hWPf, hWPpos⟩ := prepend_step h₁ hP (fun _ => hPf)
  obtain ⟨hWP₂, hWP₂e, hWP₂f, -⟩ := prepend_step h₂ hP₂ (fun _ => hP₂f)
  have hneE : P.dropLast ++ [y₁, y'] ≠ P₂.dropLast ++ [y₂, y'] := by
    intro e; rw [e, hWP₂f, Option.some.injEq] at hWPf; exact h12 hWPf.symm
  obtain ⟨E, hE, hE1, -⟩ := h.cycle_of_repeat y' hWP hWP₂ (by omega) (by omega)
    (by rw [hWPe, hWP₂e, hPe, hP₂e]) hneE (2 * D) (by omega)
  have hE2 : E ((2 : ℕ) : ZMod (2 * D)) = s := by
    rw [hE1 2 (by omega), hWPpos 1 (by omega)]
    have := firstStep_pos_one hP (show 1 ≤ D - 1 by omega)
    rw [hfs, hQs, Option.some.injEq] at this
    exact this.symm
  exact not_odd_and_even h hCodd hE (a := 0) (b := ((2 : ℕ) : ZMod (2 * D))) (by rw [hCodd0, hE2])

/-- **Saturation by two known repeats.** If `x` has repeats `r₁ ≠ r₂` reached by the different
walks `A₁, B₁` and `A₂, B₂`, every repeat pair at `x` is one of these two pairs. -/
theorem sat_two (x : V) {r₁ r₂ : V} (hr : r₁ ≠ r₂) {A₁ B₁ A₂ B₂ : List V}
    (hA₁ : A₁ ∈ nbwLE G x D) (hB₁ : B₁ ∈ nbwLE G x D) (hA₂ : A₂ ∈ nbwLE G x D)
    (hB₂ : B₂ ∈ nbwLE G x D) (eA₁ : A₁.headD x = r₁) (eB₁ : B₁.headD x = r₁)
    (eA₂ : A₂.headD x = r₂) (eB₂ : B₂.headD x = r₂) (n₁ : A₁ ≠ B₁) (n₂ : A₂ ≠ B₂)
    {U₁ U₂ : List V} (hU₁ : U₁ ∈ nbwLE G x D) (hU₂ : U₂ ∈ nbwLE G x D)
    (he : U₁.headD x = U₂.headD x) (hne : U₁ ≠ U₂) :
    ((U₁ = A₁ ∨ U₁ = B₁) ∧ (U₂ = A₁ ∨ U₂ = B₁)) ∨ ((U₁ = A₂ ∨ U₁ = B₂) ∧ (U₂ = A₂ ∨ U₂ = B₂)) := by
  have m₁ := two_le_mult hA₁ hB₁ n₁ eA₁ eB₁
  have m₂ := two_le_mult hA₂ hB₂ n₂ eA₂ eB₂
  have mw := two_le_mult hU₁ hU₂ hne rfl he.symm
  by_cases hw₁ : U₁.headD x = r₁
  · left
    have hm := h.mult_le_two_of_two_repeats x m₁ m₂ hr
    rw [← hw₁] at hm
    exact ⟨eq_or_eq_of_mult_le_two hm hA₁ hB₁ hU₁ (by rw [eA₁, hw₁])
        (by rw [eB₁, hw₁]) rfl n₁,
      eq_or_eq_of_mult_le_two hm hA₁ hB₁ hU₂ (by rw [eA₁, hw₁]) (by rw [eB₁, hw₁]) he.symm n₁⟩
  · by_cases hw₂ : U₁.headD x = r₂
    · right
      have hm := h.mult_le_two_of_two_repeats x m₂ m₁ (Ne.symm hr)
      rw [← hw₂] at hm
      exact ⟨eq_or_eq_of_mult_le_two hm hA₂ hB₂ hU₁ (by rw [eA₂, hw₂]) (by rw [eB₂, hw₂]) rfl n₂,
        eq_or_eq_of_mult_le_two hm hA₂ hB₂ hU₂ (by rw [eA₂, hw₂]) (by rw [eB₂, hw₂]) he.symm n₂⟩
    · have := h.mult_le_one_of_two_repeats x m₁ m₂ hr hw₁ hw₂
      omega

/-- A vertex has a third neighbour besides two given ones. -/
theorem third_neighbor {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ w, G.Adj v w ∧ w ≠ a ∧ w ≠ b := by
  have hcard : #((G.neighborFinset v).erase a |>.erase b) = 1 := by
    rw [card_erase_of_mem (by simp [hb, Ne.symm hab]), card_erase_of_mem (by simpa using ha),
      card_neighborFinset_eq_degree, h.cubic v]
  obtain ⟨w, hw⟩ := card_eq_one.mp hcard
  have : w ∈ ((G.neighborFinset v).erase a).erase b := by rw [hw]; exact mem_singleton_self w
  simp only [mem_erase, mem_neighborFinset] at this
  exact ⟨w, this.2.2, this.2.1, this.1⟩

/-- Besides one neighbour, a vertex has two more, distinct. -/
theorem two_more_neighbors {v a : V} (ha : G.Adj v a) :
    ∃ b c, G.Adj v b ∧ G.Adj v c ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  have hcard : #((G.neighborFinset v).erase a) = 2 := by
    rw [card_erase_of_mem (by simpa using ha), card_neighborFinset_eq_degree, h.cubic v]
  obtain ⟨b, c, hbc, hbc'⟩ := card_eq_two.mp hcard
  have hb : b ∈ (G.neighborFinset v).erase a := by rw [hbc']; simp
  have hc : c ∈ (G.neighborFinset v).erase a := by rw [hbc']; simp
  simp only [mem_erase, mem_neighborFinset] at hb hc
  exact ⟨b, c, hb.2, hc.2, hb.1, hc.1, hbc⟩

/-- On a `(2D-1)`-cycle, each vertex has a neighbour off the cycle. -/
theorem third_neighbor_off {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c)
    (a : ZMod (2 * D - 1)) : ∃ w, G.Adj (c a) w ∧ w ∉ Set.range c := by
  have hD := h.four_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  have : NeZero (2 * D - 1) := ⟨by omega⟩
  have h1 := hC.adj a
  have h2 := (hC.adj (a - 1)).symm
  rw [sub_add_cancel] at h2
  have h12 : c (a + 1) ≠ c (a - 1) := by
    intro heq; have := hC.inj heq
    exact two_ne_zero_zmod hn (by linear_combination this)
  obtain ⟨w, hw, hw1, hw2⟩ := third_neighbor h h1 h2 h12
  refine ⟨w, hw, ?_⟩
  rintro ⟨m, rfl⟩
  have hma : m ≠ a := fun e => hw.ne (by rw [e])
  have hm1 : m ≠ a + 1 := fun e => hw1 (by rw [e])
  have hm2 : m ≠ a - 1 := fun e => hw2 (by rw [e])
  set v := (m - a).val with hv
  have hvlt : v < 2 * D - 1 := ZMod.val_lt _
  have hmv : m = a + (v : ℕ) := by rw [hv, ZMod.natCast_zmod_val]; ring
  have hv0 : v ≠ 0 := by intro e; rw [e, Nat.cast_zero, add_zero] at hmv; exact hma hmv
  have hv1 : v ≠ 1 := by intro e; rw [e, Nat.cast_one] at hmv; exact hm1 hmv
  have hv2 : v ≠ 2 * D - 2 := by
    intro e; apply hm2; rw [hmv, e]
    have : ((2 * D - 2 : ℕ) : ZMod (2 * D - 1)) + 1 = 0 := by
      have e : ((2 * D - 2 : ℕ) : ZMod (2 * D - 1)) + 1 = ((2 * D - 2 + 1 : ℕ) : ZMod (2 * D - 1)) := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [e, show 2 * D - 2 + 1 = 2 * D - 1 by omega, ZMod.natCast_self]
    linear_combination this
  have hstep : [c m, c a] ∈ nbw G (c a) 1 :=
    mem_nbw_succ.mpr ⟨c m, [c a], rfl, mem_nbw_zero.mpr rfl, by simpa using hw, by simp⟩
  rcases Nat.lt_or_ge v D with hvD | hvD
  · have hA := arc_mem_nbw hn hC a v
    have := h.unique (c a) (mem_nbwLE hstep (by omega)) (mem_nbwLE hA (by omega))
      (by rw [headD_arc, ← hmv]; rfl)
    have e1 := congrArg List.length this
    rw [length_of_mem_nbw hA] at e1
    simp at e1; omega
  · have hC' : IsCycleMap G (2 * D - 1) fun j => c (a + -j) := (hC.shift a).reflect
    set k := 2 * D - 1 - v
    have hA := arc_mem_nbw hn hC' 0 k
    simp only [neg_zero, add_zero] at hA
    have := h.unique (c a) (mem_nbwLE hstep (by omega)) (mem_nbwLE hA (by omega)) (by
      rw [headD_arc, zero_add]
      show c m = c (a + -(k : ZMod (2 * D - 1)))
      rw [hmv]
      congr 1
      have : ((v : ℕ) : ZMod (2 * D - 1)) + (k : ℕ) = 0 := by
        rw [← Nat.cast_add, show v + k = 2 * D - 1 by omega, ZMod.natCast_self]
      linear_combination this)
    have e1 := congrArg List.length this
    rw [length_of_mem_nbw hA] at e1
    simp at e1; omega

/-- **No `(2D-1)`-cycle** ([J92], main argument). -/
theorem no_odd_cycle {c : ZMod (2 * D - 1) → V} (hC : IsCycleMap G (2 * D - 1) c) : False := by
  classical
  have hD := h.four_le
  have hn : 3 ≤ 2 * D - 1 := by omega
  have h1D : 1 ≤ D := by omega
  -- the cycle reflected, with `z₂ = c D` in the place of `z₁ = c (D - 1)`
  have hC' := hC.reflect
  have hrange : Set.range (fun j => c (-j)) = Set.range c := by
    ext v; constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨-j, by simp⟩
  -- the vertices
  obtain ⟨y', hy', hy'C⟩ := third_neighbor_off h hC 0
  obtain ⟨y₁, y₂, h₁, h₂, h₁0, h₂0, h12⟩ := two_more_neighbors h hy'.symm
  obtain ⟨z₁', hz₁, hz₁C⟩ := third_neighbor_off h hC ((D - 1 : ℕ) : ZMod (2 * D - 1))
  obtain ⟨z₂', hz₂', hz₂C'⟩ := third_neighbor_off h hC' ((D - 1 : ℕ) : ZMod (2 * D - 1))
  have hz₂ : G.Adj (c ((D : ℕ) : ZMod (2 * D - 1))) z₂' := by
    simpa [reflect_D_sub_one h h1D] using hz₂'
  have hz₂C : z₂' ∉ Set.range c := by rwa [hrange] at hz₂C'
  have hy'' : G.Adj ((fun j => c (-j)) 0) y' := by simpa using hy'
  have hy'C' : y' ∉ Set.range (fun j => c (-j)) := by rwa [hrange]
  -- the four walks of length `D - 1`
  obtain ⟨P₁, hP₁, hP₁e, hP₁f⟩ := main_part2 h hC hy' hy'C h₁ h₁0 hz₁ hz₁C
  obtain ⟨P₂, hP₂, hP₂e, hP₂f⟩ := main_part2 h hC hy' hy'C h₂ h₂0 hz₁ hz₁C
  obtain ⟨Q₁, hQ₁, hQ₁e, hQ₁f⟩ := main_part2 h hC' hy'' hy'C' h₁ (by simpa using h₁0) hz₂' hz₂C'
  obtain ⟨Q₂, hQ₂, hQ₂e, hQ₂f⟩ := main_part2 h hC' hy'' hy'C' h₂ (by simpa using h₂0) hz₂' hz₂C'
  -- (S1) at `y₁` and at `y₂`
  have S1₁ := first_steps_differ h hC hy' hy'C h₁ h₂ h₁0 h₂0 h12 hz₁ hz₁C hz₂ hz₂C hP₁ hP₁e hP₁f
    hQ₁ hQ₁e hQ₁f
  have S1₂ := first_steps_differ h hC hy' hy'C h₂ h₁ h₂0 h₁0 (Ne.symm h12) hz₁ hz₁C hz₂ hz₂C hP₂ hP₂e
    hP₂f hQ₂ hQ₂e hQ₂f
  -- the walks from `y'`
  obtain ⟨hWP₁, hWP₁e, hWP₁f, hWP₁p⟩ := prepend_step h₁ hP₁ (fun _ => hP₁f)
  obtain ⟨hWP₂, hWP₂e, hWP₂f, hWP₂p⟩ := prepend_step h₂ hP₂ (fun _ => hP₂f)
  obtain ⟨hWQ₁, hWQ₁e, hWQ₁f, hWQ₁p⟩ := prepend_step h₁ hQ₁ (fun _ => hQ₁f)
  obtain ⟨hWQ₂, hWQ₂e, hWQ₂f, hWQ₂p⟩ := prepend_step h₂ hQ₂ (fun _ => hQ₂f)
  rw [show D - 1 + 1 = D by omega] at hWP₁ hWP₂ hWQ₁ hWQ₂
  have hneP : P₁.dropLast ++ [y₁, y'] ≠ P₂.dropLast ++ [y₂, y'] := by
    intro e; rw [e, hWP₂f, Option.some.injEq] at hWP₁f; exact h12 hWP₁f.symm
  have hneQ : Q₁.dropLast ++ [y₁, y'] ≠ Q₂.dropLast ++ [y₂, y'] := by
    intro e; rw [e, hWQ₂f, Option.some.injEq] at hWQ₁f; exact h12 hWQ₁f.symm
  -- the two `2D`-cycles through `y'`
  obtain ⟨E₁, hE₁, hE₁a, hE₁b⟩ := h.cycle_of_repeat y' hWP₁ hWP₂ le_rfl le_rfl
    (by rw [hWP₁e, hWP₂e, hP₁e, hP₂e]) hneP (2 * D) (by omega)
  obtain ⟨E₂, hE₂, hE₂a, hE₂b⟩ := h.cycle_of_repeat y' hWQ₁ hWQ₂ le_rfl le_rfl
    (by rw [hWQ₁e, hWQ₂e, hQ₁e, hQ₂e]) hneQ (2 * D) (by omega)
  -- named positions
  set p := pos y₁ P₁ 1
  set q := pos y₁ Q₁ 1
  set p₂ := pos y₂ P₂ 1
  set q₂ := pos y₂ Q₂ 1
  have fsP₁ := firstStep_pos_one hP₁ (by omega)
  have fsQ₁ := firstStep_pos_one hQ₁ (by omega)
  have fsP₂ := firstStep_pos_one hP₂ (by omega)
  have fsQ₂ := firstStep_pos_one hQ₂ (by omega)
  have hpq : p ≠ q := by intro e; apply S1₁; rw [fsP₁, fsQ₁]; exact congrArg some e
  have hpq₂ : p₂ ≠ q₂ := by intro e; apply S1₂; rw [fsP₂, fsQ₂]; exact congrArg some e
  have hpy' : p ≠ y' := by intro e; apply hP₁f; rw [fsP₁]; exact congrArg some e
  have hqy' : q ≠ y' := by intro e; apply hQ₁f; rw [fsQ₁]; exact congrArg some e
  have cast2 : ((2 : ℕ) : ZMod (2 * D)) = 1 + 1 := by norm_num
  have E₁0 : E₁ 0 = y' := by have := hE₁a 0 (by omega); simpa [pos_zero hWP₁] using this
  have E₁1 : E₁ 1 = y₁ := by
    have := hE₁a 1 (by omega); rw [Nat.cast_one, hWP₁p 0 (by omega), pos_zero hP₁] at this; exact this
  have E₁2 : E₁ (1 + 1) = p := by
    have := hE₁a 2 (by omega); rw [cast2, hWP₁p 1 (by omega)] at this; exact this
  have E₁m1 : E₁ (1 - 1 - 1) = y₂ := by
    have := hE₁b 1 (by omega)
    rw [Nat.cast_one, hWP₂p 0 (by omega), pos_zero hP₂] at this
    rw [show (1 : ZMod (2 * D)) - 1 - 1 = -1 by ring]; exact this
  have E₁m2 : E₁ (1 - 1 - 1 - 1) = p₂ := by
    have := hE₁b 2 (by omega)
    rw [cast2, hWP₂p 1 (by omega)] at this
    rw [show (1 : ZMod (2 * D)) - 1 - 1 - 1 = -(1 + 1) by ring]; exact this
  have E₂0 : E₂ 0 = y' := by have := hE₂a 0 (by omega); simpa [pos_zero hWQ₁] using this
  have E₂1 : E₂ 1 = y₁ := by
    have := hE₂a 1 (by omega); rw [Nat.cast_one, hWQ₁p 0 (by omega), pos_zero hQ₁] at this; exact this
  have E₂2 : E₂ (1 + 1) = q := by
    have := hE₂a 2 (by omega); rw [cast2, hWQ₁p 1 (by omega)] at this; exact this
  have E₂m2 : E₂ (1 - 1 - 1 - 1) = q₂ := by
    have := hE₂b 2 (by omega)
    rw [cast2, hWQ₂p 1 (by omega)] at this
    rw [show (1 : ZMod (2 * D)) - 1 - 1 - 1 = -(1 + 1) by ring]; exact this
  -- the arcs at `y₁` on `E₁` and `E₂`
  obtain ⟨hA₁, hB₁, eA₁, eB₁, nAB₁, fA₁, fB₁, pA₁, pB₁⟩ := even_arcs (show 2 ≤ D by omega) hE₁ 1
  obtain ⟨hA₂, hB₂, eA₂, eB₂, nAB₂, fA₂, fB₂, pA₂, pB₂⟩ := even_arcs (show 2 ≤ D by omega) hE₂ 1
  rw [E₁1] at hA₁ hB₁ eA₁ eB₁ pA₁ pB₁
  rw [E₂1] at hA₂ hB₂ eA₂ eB₂ pA₂ pB₂
  rw [E₁2] at fA₁
  rw [E₂2] at fA₂
  rw [sub_self, E₁0] at fB₁
  rw [sub_self, E₂0] at fB₂
  set A₁ := arc (fun j => E₁ (1 + j)) 0 D
  set B₁ := arc (fun j => E₁ (1 + -j)) 0 D
  set A₂ := arc (fun j => E₂ (1 + j)) 0 D
  set B₂ := arc (fun j => E₂ (1 + -j)) 0 D
  set a₁ := E₁ (1 + (D : ℕ))
  set a₂ := E₂ (1 + (D : ℕ))
  have castA : (1 : ZMod (2 * D)) + ((D : ℕ) : ZMod (2 * D)) = -((D - 1 : ℕ) : ZMod (2 * D)) := by
    have : ((D - 1 : ℕ) : ZMod (2 * D)) + 1 + (D : ℕ) = 0 := by
      have e : ((D - 1 : ℕ) : ZMod (2 * D)) + 1 + (D : ℕ) = ((D - 1 + 1 + D : ℕ) : ZMod (2 * D)) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [e, show D - 1 + 1 + D = 2 * D by omega, ZMod.natCast_self]
    linear_combination this
  have ha₁ : a₁ = pos y' (P₂.dropLast ++ [y₂, y']) (D - 1) := by
    rw [← hE₁b (D - 1) (by omega), ← castA]
  have ha₂ : a₂ = pos y' (Q₂.dropLast ++ [y₂, y']) (D - 1) := by
    rw [← hE₂b (D - 1) (by omega), ← castA]
  have ha₁₂ : a₁ ≠ a₂ := by
    intro e
    rw [ha₁, ha₂] at e
    obtain ⟨hp1, hp1e⟩ := prefix_mem_nbw hWP₂ (show D - 1 ≤ D by omega)
    obtain ⟨hp2, hp2e⟩ := prefix_mem_nbw hWQ₂ (show D - 1 ≤ D by omega)
    have := h.unique y' (mem_nbwLE hp1 le_rfl) (mem_nbwLE hp2 le_rfl) (by rw [hp1e, hp2e, e])
    have e2 : pos y' ((P₂.dropLast ++ [y₂, y']).drop (D - (D - 1))) 2 =
        pos y' ((Q₂.dropLast ++ [y₂, y']).drop (D - (D - 1))) 2 := by rw [this]
    rw [pos_prefix hWP₂ (by omega) (by omega), pos_prefix hWQ₂ (by omega) (by omega),
      hWP₂p 1 (by omega), hWQ₂p 1 (by omega)] at e2
    exact hpq₂ e2
  have lenA₁ := length_of_mem_nbw hA₁
  have lenB₁ := length_of_mem_nbw hB₁
  have lenA₂ := length_of_mem_nbw hA₂
  have lenB₂ := length_of_mem_nbw hB₂
  -- saturation at `y₁`
  have SAT : ∀ U₁ U₂, U₁ ∈ nbwLE G y₁ D → U₂ ∈ nbwLE G y₁ D → U₁.headD y₁ = U₂.headD y₁ →
      U₁ ≠ U₂ → ((U₁ = A₁ ∨ U₁ = B₁) ∧ (U₂ = A₁ ∨ U₂ = B₁)) ∨
        ((U₁ = A₂ ∨ U₁ = B₂) ∧ (U₂ = A₂ ∨ U₂ = B₂)) :=
    fun U₁ U₂ hU₁ hU₂ he hne => sat_two h y₁ ha₁₂ (mem_nbwLE hA₁ le_rfl) (mem_nbwLE hB₁ le_rfl)
      (mem_nbwLE hA₂ le_rfl) (mem_nbwLE hB₂ le_rfl) eA₁ eB₁ eA₂ eB₂ nAB₁ nAB₂ hU₁ hU₂ he hne
  have hqadj : G.Adj y₁ q := by
    have := adj_pos hQ₁ (show 0 < D - 1 by omega); rwa [pos_zero hQ₁] at this
  -- (S2) no short walk to `a₁` from `y₁` or from `q`
  have S2a : ∀ ℓ W, W ∈ nbw G y₁ ℓ → W.headD y₁ = a₁ → ℓ + 1 ≤ D → False := by
    intro ℓ W hW hWe hℓ
    have lenW := length_of_mem_nbw hW
    have hne : W ≠ A₁ := by intro e; rw [e] at lenW; omega
    rcases SAT W A₁ (mem_nbwLE hW (by omega)) (mem_nbwLE hA₁ le_rfl) (by rw [hWe, eA₁]) hne with
      ⟨h1 | h1, -⟩ | ⟨h1 | h1, -⟩ <;> (rw [h1] at lenW; omega)
  have S2b : ∀ ℓ R, R ∈ nbw G q ℓ → R.headD q = a₁ → ℓ + 1 ≤ D → False := by
    intro ℓ R hR hRe hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
    · rw [mem_nbw_zero.mp hR] at hRe
      simp only [List.headD_cons] at hRe
      have hst : [q, y₁] ∈ nbw G y₁ 1 :=
        mem_nbw_succ.mpr ⟨q, [y₁], rfl, mem_nbw_zero.mpr rfl, by simpa using hqadj, by simp⟩
      exact S2a 1 [q, y₁] hst (by simpa using hRe) (by omega)
    by_cases hfy : firstStep R = some y₁
    · obtain ⟨s, hs, hRd, hRde⟩ := dropLast_mem_nbw (show R ∈ nbw G q (ℓ - 1 + 1) by
        rwa [show ℓ - 1 + 1 = ℓ by omega])
      rw [hfy, Option.some.injEq] at hs
      subst hs
      exact S2a (ℓ - 1) R.dropLast hRd (by rw [hRde, hRe]) (by omega)
    · obtain ⟨hW, hWe, hWf, -⟩ := prepend_step hqadj hR (fun _ => hfy)
      have hne : R.dropLast ++ [q, y₁] ≠ A₁ := by
        intro e; rw [e, fA₁, Option.some.injEq] at hWf; exact hpq hWf
      rcases SAT _ A₁ (mem_nbwLE hW (by omega)) (mem_nbwLE hA₁ le_rfl) (by rw [hWe, hRe, eA₁]) hne
        with ⟨h1 | h1, -⟩ | ⟨h1 | h1, -⟩
      · rw [h1, fA₁, Option.some.injEq] at hWf; exact hpq hWf
      · rw [h1, fB₁, Option.some.injEq] at hWf; exact hqy' hWf.symm
      · rw [h1, eA₂, hRe] at hWe; exact ha₁₂ hWe.symm
      · rw [h1, eB₂, hRe] at hWe; exact ha₁₂ hWe.symm
  -- the neighbours of `a₁` on `E₁`, each `D - 1` steps from `y₁` along an arc
  set Na := pos y₁ A₁ (D - 1)
  set Nb := pos y₁ B₁ (D - 1)
  obtain ⟨hZa, hZae⟩ := prefix_mem_nbw hA₁ (show D - 1 ≤ D by omega)
  obtain ⟨hZb, hZbe⟩ := prefix_mem_nbw hB₁ (show D - 1 ≤ D by omega)
  set Za := A₁.drop (D - (D - 1))
  set Zb := B₁.drop (D - (D - 1))
  have lenZa := length_of_mem_nbw hZa
  have lenZb := length_of_mem_nbw hZb
  have fZa : firstStep Za = some p := by rw [firstStep_prefix hA₁ (by omega) (by omega), fA₁]
  have fZb : firstStep Zb = some y' := by rw [firstStep_prefix hB₁ (by omega) (by omega), fB₁]
  -- a walk of length `≤ D` to `Na` or `Nb` other than `Za`, `Zb` is impossible
  have noZ : ∀ ℓ W Z, W ∈ nbw G y₁ ℓ → ℓ ≤ D → Z ∈ nbw G y₁ (D - 1) → W.headD y₁ = Z.headD y₁ →
      W ≠ Z → False := by
    intro ℓ W Z hW hℓ hZ he hne
    have lenZ := length_of_mem_nbw hZ
    rcases SAT W Z (mem_nbwLE hW hℓ) (mem_nbwLE hZ (by omega)) he hne with
      ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩ <;> (rw [h1] at lenZ; omega)
  have Na_adj : G.Adj a₁ Na := by
    have := adj_pos hA₁ (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hA₁, eA₁] at this
    exact this.symm
  have Nb_adj : G.Adj a₁ Nb := by
    have := adj_pos hB₁ (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hB₁, eB₁] at this
    exact this.symm
  have hNab : Na ≠ Nb := by
    intro e
    have e1 := pA₁ (D - 1) (by omega)
    have e2 := pB₁ (D - 1) (by omega)
    have e3 : E₁ (1 + ((D - 1 : ℕ) : ZMod (2 * D))) = E₁ (1 - ((D - 1 : ℕ) : ZMod (2 * D))) := by
      rw [← e1, ← e2]; exact e
    have := hE₁.inj e3
    have hn2 : 3 ≤ 2 * D := by omega
    have : (2 : ZMod (2 * D)) = 0 := by
      have h' : ((D - 1 : ℕ) : ZMod (2 * D)) + ((D - 1 : ℕ) : ZMod (2 * D)) + 2 = 0 := by
        have e3 : ((D - 1 : ℕ) : ZMod (2 * D)) + ((D - 1 : ℕ) : ZMod (2 * D)) + 2 =
            ((D - 1 + (D - 1) + 2 : ℕ) : ZMod (2 * D)) := by push_cast; ring
        rw [e3, show D - 1 + (D - 1) + 2 = 2 * D by omega, ZMod.natCast_self]
      linear_combination h' - this
    exact two_ne_zero_zmod hn2 this
  -- (S3) a shortest `q`–`a₁` walk `R`
  obtain ⟨R, hR, hRe, -⟩ := exists_nbw_of_dist h.conn q (G.dist q a₁) a₁ rfl
  have hRD : G.dist q a₁ = D := by
    have := h.diam q a₁
    by_contra hne
    exact S2b _ R hR hRe (by omega)
  rw [hRD] at hR
  have hRf : firstStep R ≠ some y₁ := by
    intro hfy
    obtain ⟨s, hs, hRd, hRde⟩ := dropLast_mem_nbw (show R ∈ nbw G q (D - 1 + 1) by
      rwa [show D - 1 + 1 = D by omega])
    rw [hfy, Option.some.injEq] at hs
    subst hs
    exact S2a (D - 1) R.dropLast hRd (by rw [hRde, hRe]) (by omega)
  obtain ⟨r, hr, hradj⟩ := adj_second_of_mem_nbw (show R ∈ nbw G q (D - 1 + 1) by
    rwa [show D - 1 + 1 = D by omega])
  rw [hRe] at hradj
  have hR'' := drop_mem_nbw hR (show 1 ≤ D by omega)
  have hR''e : (R.drop 1).headD q = r := by
    have hne := ne_nil_of_mem_nbw hR
    rcases hR' : R with _ | ⟨a, t⟩
    · exact absurd hR' hne
    · rw [hR'] at hr
      simp only [List.tail_cons] at hr
      rcases t with _ | ⟨b, t'⟩
      · simp at hr
      · simp only [List.head?_cons, Option.some.injEq] at hr
        simp [hr]
  have hR''f : firstStep (R.drop 1) = firstStep R :=
    firstStep_drop (by rw [length_of_mem_nbw hR]; omega)
  -- `y₁, q, R''` reaches `r` in `D` steps
  obtain ⟨hWr, hWre, hWrf, -⟩ := prepend_step hqadj hR'' (fun _ => by rw [hR''f]; exact hRf)
  rw [show D - 1 + 1 = D by omega] at hWr
  have hrNa : r ≠ Na := by
    intro e
    refine noZ D _ Za hWr le_rfl hZa (by rw [hWre, hR''e, e, hZae]) ?_
    intro e'; rw [e', fZa, Option.some.injEq] at hWrf; exact hpq hWrf
  have hrNb : r ≠ Nb := by
    intro e
    refine noZ D _ Zb hWr le_rfl hZb (by rw [hWre, hR''e, e, hZbe]) ?_
    intro e'; rw [e', fZb, Option.some.injEq] at hWrf; exact hqy' hWrf.symm
  -- (S4) the third neighbour `r₂` of `q`, and a shortest `r₂`–`a₁` walk `S`
  obtain ⟨r₁, hr₁, hqr₁⟩ := firstStep_adj (show R ∈ nbw G q (D - 1 + 1) by
    rwa [show D - 1 + 1 = D by omega])
  have hr₁y : r₁ ≠ y₁ := by intro e; apply hRf; rw [hr₁, e]
  obtain ⟨r₂, hqr₂, hr₂y, hr₂r₁⟩ := third_neighbor h hqadj.symm hqr₁ (Ne.symm hr₁y)
  obtain ⟨S, hS, hSe, -⟩ := exists_nbw_of_dist h.conn r₂ (G.dist r₂ a₁) a₁ rfl
  set ℓS := G.dist r₂ a₁
  have hℓS := h.diam r₂ a₁
  have hℓS1 : 1 ≤ ℓS := by
    by_contra h0
    have h0' : ℓS = 0 := by omega
    rw [h0', mem_nbw_zero] at hS
    rw [hS] at hSe
    simp only [List.headD_cons] at hSe
    have hst : [r₂, q] ∈ nbw G q 1 :=
      mem_nbw_succ.mpr ⟨r₂, [q], rfl, mem_nbw_zero.mpr rfl, by simpa using hqr₂, by simp⟩
    exact S2b 1 [r₂, q] hst (by simpa using hSe) (by omega)
  have hSf : firstStep S ≠ some q := by
    intro hfq
    obtain ⟨s, hs, hSd, hSde⟩ := dropLast_mem_nbw (show S ∈ nbw G r₂ (ℓS - 1 + 1) by
      rwa [show ℓS - 1 + 1 = ℓS by omega])
    rw [hfq, Option.some.injEq] at hs
    subst hs
    exact S2b (ℓS - 1) S.dropLast hSd (by rw [hSde, hSe]) (by omega)
  obtain ⟨b', hb', hb'adj⟩ := adj_second_of_mem_nbw (show S ∈ nbw G r₂ (ℓS - 1 + 1) by
    rwa [show ℓS - 1 + 1 = ℓS by omega])
  rw [hSe] at hb'adj
  have hS' := drop_mem_nbw hS (show 1 ≤ ℓS by omega)
  have hS'e : (S.drop 1).headD r₂ = b' := by
    have hne := ne_nil_of_mem_nbw hS
    rcases hS0 : S with _ | ⟨a, t⟩
    · exact absurd hS0 hne
    · rw [hS0] at hb'
      simp only [List.tail_cons] at hb'
      rcases t with _ | ⟨b, t'⟩
      · simp at hb'
      · simp only [List.head?_cons, Option.some.injEq] at hb'
        simp [hb']
  obtain ⟨hV₁, hV₁e, hV₁f, -⟩ := prepend_step hqr₂ hS' (fun hk => by
    rw [firstStep_drop (by rw [length_of_mem_nbw hS]; omega)]; exact hSf)
  rw [show ℓS - 1 + 1 = ℓS by omega] at hV₁
  rw [hS'e] at hV₁e
  -- `y₁, q, r₂, S'`
  obtain ⟨hW, hWe, hWf, -⟩ := prepend_step hqadj hV₁ (fun _ => by
    rw [hV₁f]; intro e; exact hr₂y (Option.some.inj e))
  rw [hV₁e] at hWe
  set V₁ := (S.drop 1).dropLast ++ [r₂, q]
  set W := V₁.dropLast ++ [q, y₁]
  -- general form of the arc argument
  have noZ2 : ∀ ℓ U Z ℓz, U ∈ nbw G y₁ ℓ → ℓ ≤ D → Z ∈ nbw G y₁ ℓz → ℓz + 1 ≤ D →
      U.headD y₁ = Z.headD y₁ → U ≠ Z → False := by
    intro ℓ U Z ℓz hU hℓ hZ hℓz he hne
    have lenZ := length_of_mem_nbw hZ
    rcases SAT U Z (mem_nbwLE hU hℓ) (mem_nbwLE hZ (by omega)) he hne with
      ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩ <;> (rw [h1] at lenZ; omega)
  have hpred_ne : ℓS = D → ∀ (Z : List V), Z ∈ nbw G y₁ (D - 1) → W.headD y₁ = Z.headD y₁ →
      firstStep W ≠ firstStep Z → W.tail.head? ≠ Z.tail.head? := by
    intro hℓD Z hZ he hfz heq
    have hW1 := drop_mem_nbw hW (show 1 ≤ ℓS + 1 by omega)
    have hZ1 := drop_mem_nbw hZ (show 1 ≤ D - 1 by omega)
    refine noZ2 _ _ _ _ hW1 (by omega) hZ1 (by omega) ?_ ?_
    · rw [List.drop_one, List.drop_one, List.headD_eq_head?_getD, List.headD_eq_head?_getD, heq]
    · intro e
      have := congrArg List.length e
      rw [length_of_mem_nbw hW1, length_of_mem_nbw hZ1] at this
      omega
  rcases h.eq_of_adj_of_three hradj Na_adj Nb_adj hrNa hrNb hNab hb'adj with hb | hb | hb
  · -- entering through `r`: an odd cycle through `q`, which is on `E₂`
    have hne : V₁ ≠ R.drop 1 := by
      intro e; rw [e, hR''f, hr₁, Option.some.injEq] at hV₁f; exact hr₂r₁ hV₁f.symm
    have hlens := h.repeat_lengths q hV₁ hR'' hℓS (by omega) (by rw [hV₁e, hR''e, hb]) hne
    obtain ⟨Codd, hCodd, hCo, -⟩ := h.cycle_of_repeat q hV₁ hR'' hℓS (by omega)
      (by rw [hV₁e, hR''e, hb]) hne (2 * D - 1) (by omega)
    have hC0 : Codd 0 = q := by
      have := hCo 0 (by omega); rwa [Nat.cast_zero, pos_zero hV₁] at this
    exact not_odd_and_even h hCodd hE₂ (a := 0) (b := 1 + 1) (by rw [hC0, E₂2])
  · -- entering through `Na`
    rcases Nat.lt_or_ge ℓS D with hlt | hge
    · refine noZ (ℓS + 1) W Za hW (by omega) hZa (by rw [hWe, hb, hZae]) ?_
      intro e; rw [e, fZa, Option.some.injEq] at hWf; exact hpq hWf
    · have hℓD : ℓS = D := by omega
      rw [hℓD] at hW
      have hfirst : firstStep W ≠ firstStep Za := by
        rw [hWf, fZa]; intro e; exact hpq (Option.some.inj e).symm
      obtain ⟨U₁, U₂, hU₁, hU₂, hUe, hU₁f, hU₂f, hUne, -, -⟩ := rebalance' (R := D) hW hZa
        (by rw [hWe, hb, hZae]) (hpred_ne hℓD Za hZa (by rw [hWe, hb, hZae]) hfirst) hfirst
        (by omega) (by omega) (by omega)
      rw [hWf] at hU₁f
      rw [fZa] at hU₂f
      rcases SAT U₁ U₂ hU₁ hU₂ hUe hUne with ⟨h1 | h1, -⟩ | ⟨-, h1 | h1⟩
      · rw [h1, fA₁, Option.some.injEq] at hU₁f; exact hpq hU₁f
      · rw [h1, fB₁, Option.some.injEq] at hU₁f; exact hqy' hU₁f.symm
      · rw [h1, fA₂, Option.some.injEq] at hU₂f; exact hpq hU₂f.symm
      · rw [h1, fB₂, Option.some.injEq] at hU₂f; exact hpy' hU₂f.symm
  · -- entering through `Nb`
    rcases Nat.lt_or_ge ℓS D with hlt | hge
    · refine noZ (ℓS + 1) W Zb hW (by omega) hZb (by rw [hWe, hb, hZbe]) ?_
      intro e; rw [e, fZb, Option.some.injEq] at hWf; exact hqy' hWf.symm
    · have hℓD : ℓS = D := by omega
      rw [hℓD] at hW
      have hfirst : firstStep W ≠ firstStep Zb := by
        rw [hWf, fZb]; intro e; exact hqy' (Option.some.inj e)
      obtain ⟨U₁, U₂, hU₁, hU₂, hUe, hU₁f, hU₂f, hUne, -, hU₂p⟩ := rebalance' (R := D) hW hZb
        (by rw [hWe, hb, hZbe]) (hpred_ne hℓD Zb hZb (by rw [hWe, hb, hZbe]) hfirst) hfirst
        (by omega) (by omega) (by omega)
      rw [hWf] at hU₁f
      rw [fZb] at hU₂f
      rcases SAT U₁ U₂ hU₁ hU₂ hUe hUne with ⟨h1 | h1, -⟩ | ⟨-, h1 | h1⟩
      · rw [h1, fA₁, Option.some.injEq] at hU₁f; exact hpq hU₁f
      · rw [h1, fB₁, Option.some.injEq] at hU₁f; exact hqy' hU₁f.symm
      · rw [h1, fA₂, Option.some.injEq] at hU₂f; exact hqy' hU₂f
      · -- `U₂` is the `y'`-arc of `E₂`, and agrees with `Zb` for `D - 1` steps
        have e3 := hU₂p 3 (by omega)
        rw [pos_prefix hB₁ (by omega) (by omega), h1, pB₂ 3 (by omega), pB₁ 3 (by omega)] at e3
        have c3 : (1 : ZMod (2 * D)) - ((3 : ℕ) : ZMod (2 * D)) = 1 - 1 - 1 - 1 := by
          push_cast; ring
        rw [c3, E₂m2, E₁m2] at e3
        exact hpq₂ e3.symm

/-- **Core of [J92] Lemma 4.** Two `2D`-cycles through `u` that leave `u` by a common neighbour
`s` and by different second neighbours, and that separate on the side of `s` within `D - 1` steps,
cannot exist. -/
theorem lemma4core {E₁ E₂ : ZMod (2 * D) → V} (hE₁ : IsCycleMap G (2 * D) E₁)
    (hE₂ : IsCycleMap G (2 * D) E₂) {u s : V} (E₁0 : E₁ 0 = s) (E₂0 : E₂ 0 = s)
    (E₁1 : E₁ 1 = u) (E₂1 : E₂ 1 = u) (hpq : E₁ (1 + 1) ≠ E₂ (1 + 1)) {j : ℕ} (hj2 : 2 ≤ j)
    (hjD : j + 1 ≤ D) (hdiv : E₁ (1 - (j : ZMod (2 * D))) ≠ E₂ (1 - (j : ZMod (2 * D)))) : False := by
  classical
  have hD := h.four_le
  have hn2 : 3 ≤ 2 * D := by omega
  set p := E₁ (1 + 1)
  set q := E₂ (1 + 1)
  have hps : p ≠ s := by
    intro e; rw [← E₁0] at e; have := hE₁.inj e
    exact two_ne_zero_zmod hn2 (by linear_combination this)
  have hqs : q ≠ s := by
    intro e; rw [← E₂0] at e; have := hE₂.inj e
    exact two_ne_zero_zmod hn2 (by linear_combination this)
  -- the arcs at `u`
  obtain ⟨hA₁, hB₁, eA₁, eB₁, nAB₁, fA₁, fB₁, pA₁, pB₁⟩ := even_arcs (show 2 ≤ D by omega) hE₁ 1
  obtain ⟨hA₂, hB₂, eA₂, eB₂, nAB₂, fA₂, fB₂, pA₂, pB₂⟩ := even_arcs (show 2 ≤ D by omega) hE₂ 1
  rw [E₁1] at hA₁ hB₁ eA₁ eB₁ pA₁ pB₁
  rw [E₂1] at hA₂ hB₂ eA₂ eB₂ pA₂ pB₂
  rw [sub_self, E₁0] at fB₁
  rw [sub_self, E₂0] at fB₂
  set A₁ := arc (fun j => E₁ (1 + j)) 0 D
  set B₁ := arc (fun j => E₁ (1 + -j)) 0 D
  set A₂ := arc (fun j => E₂ (1 + j)) 0 D
  set B₂ := arc (fun j => E₂ (1 + -j)) 0 D
  set a₁ := E₁ (1 + (D : ℕ))
  set a₂ := E₂ (1 + (D : ℕ))
  have lenA₁ := length_of_mem_nbw hA₁
  have lenB₁ := length_of_mem_nbw hB₁
  have lenA₂ := length_of_mem_nbw hA₂
  have lenB₂ := length_of_mem_nbw hB₂
  have ha₁₂ : a₁ ≠ a₂ := by
    intro e
    have hne : B₁ ≠ B₂ := by
      intro e'
      have := pB₁ j (by omega)
      rw [e', pB₂ j (by omega)] at this
      exact hdiv this.symm
    exact h.firstStep_ne u hB₁ hB₂ le_rfl le_rfl (by rw [eB₁, eB₂, e]) hne (by rw [fB₁, fB₂])
  have SAT : ∀ U₁ U₂, U₁ ∈ nbwLE G u D → U₂ ∈ nbwLE G u D → U₁.headD u = U₂.headD u →
      U₁ ≠ U₂ → ((U₁ = A₁ ∨ U₁ = B₁) ∧ (U₂ = A₁ ∨ U₂ = B₁)) ∨
        ((U₁ = A₂ ∨ U₁ = B₂) ∧ (U₂ = A₂ ∨ U₂ = B₂)) :=
    fun U₁ U₂ hU₁ hU₂ he hne => sat_two h u ha₁₂ (mem_nbwLE hA₁ le_rfl) (mem_nbwLE hB₁ le_rfl)
      (mem_nbwLE hA₂ le_rfl) (mem_nbwLE hB₂ le_rfl) eA₁ eB₁ eA₂ eB₂ nAB₁ nAB₂ hU₁ hU₂ he hne
  have hqadj : G.Adj u q := by have := hE₂.adj 1; rwa [E₂1] at this
  -- (S2)
  have S2a : ∀ ℓ W, W ∈ nbw G u ℓ → W.headD u = a₁ → ℓ + 1 ≤ D → False := by
    intro ℓ W hW hWe hℓ
    have lenW := length_of_mem_nbw hW
    have hne : W ≠ A₁ := by intro e; rw [e] at lenW; omega
    rcases SAT W A₁ (mem_nbwLE hW (by omega)) (mem_nbwLE hA₁ le_rfl) (by rw [hWe, eA₁]) hne with
      ⟨h1 | h1, -⟩ | ⟨h1 | h1, -⟩ <;> (rw [h1] at lenW; omega)
  have S2b : ∀ ℓ R, R ∈ nbw G q ℓ → R.headD q = a₁ → ℓ + 1 ≤ D → False := by
    intro ℓ R hR hRe hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
    · rw [mem_nbw_zero.mp hR] at hRe
      simp only [List.headD_cons] at hRe
      have hst : [q, u] ∈ nbw G u 1 :=
        mem_nbw_succ.mpr ⟨q, [u], rfl, mem_nbw_zero.mpr rfl, by simpa using hqadj, by simp⟩
      exact S2a 1 [q, u] hst (by simpa using hRe) (by omega)
    by_cases hfy : firstStep R = some u
    · obtain ⟨s', hs, hRd, hRde⟩ := dropLast_mem_nbw (show R ∈ nbw G q (ℓ - 1 + 1) by
        rwa [show ℓ - 1 + 1 = ℓ by omega])
      rw [hfy, Option.some.injEq] at hs
      subst hs
      exact S2a (ℓ - 1) R.dropLast hRd (by rw [hRde, hRe]) (by omega)
    · obtain ⟨hW, hWe, hWf, -⟩ := prepend_step hqadj hR (fun _ => hfy)
      have hne : R.dropLast ++ [q, u] ≠ A₁ := by
        intro e; rw [e, fA₁, Option.some.injEq] at hWf; exact hpq hWf
      rcases SAT _ A₁ (mem_nbwLE hW (by omega)) (mem_nbwLE hA₁ le_rfl) (by rw [hWe, hRe, eA₁]) hne
        with ⟨h1 | h1, -⟩ | ⟨h1 | h1, -⟩
      · rw [h1, fA₁, Option.some.injEq] at hWf; exact hpq hWf
      · rw [h1, fB₁, Option.some.injEq] at hWf; exact hqs hWf.symm
      · rw [h1, eA₂, hRe] at hWe; exact ha₁₂ hWe.symm
      · rw [h1, eB₂, hRe] at hWe; exact ha₁₂ hWe.symm
  -- the neighbours of `a₁` on `E₁`, each `D - 1` steps from `u` along an arc
  set Na := pos u A₁ (D - 1)
  set Nb := pos u B₁ (D - 1)
  obtain ⟨hZa, hZae⟩ := prefix_mem_nbw hA₁ (show D - 1 ≤ D by omega)
  obtain ⟨hZb, hZbe⟩ := prefix_mem_nbw hB₁ (show D - 1 ≤ D by omega)
  set Za := A₁.drop (D - (D - 1))
  set Zb := B₁.drop (D - (D - 1))
  have lenZa := length_of_mem_nbw hZa
  have lenZb := length_of_mem_nbw hZb
  have fZa : firstStep Za = some p := by rw [firstStep_prefix hA₁ (by omega) (by omega), fA₁]
  have fZb : firstStep Zb = some s := by rw [firstStep_prefix hB₁ (by omega) (by omega), fB₁]
  -- a walk of length `≤ D` to `Na` or `Nb` other than `Za`, `Zb` is impossible
  have noZ : ∀ ℓ W Z, W ∈ nbw G u ℓ → ℓ ≤ D → Z ∈ nbw G u (D - 1) → W.headD u = Z.headD u →
      W ≠ Z → False := by
    intro ℓ W Z hW hℓ hZ he hne
    have lenZ := length_of_mem_nbw hZ
    rcases SAT W Z (mem_nbwLE hW hℓ) (mem_nbwLE hZ (by omega)) he hne with
      ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩ <;> (rw [h1] at lenZ; omega)
  have Na_adj : G.Adj a₁ Na := by
    have := adj_pos hA₁ (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hA₁, eA₁] at this
    exact this.symm
  have Nb_adj : G.Adj a₁ Nb := by
    have := adj_pos hB₁ (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hB₁, eB₁] at this
    exact this.symm
  have hNab : Na ≠ Nb := by
    intro e
    have e1 := pA₁ (D - 1) (by omega)
    have e2 := pB₁ (D - 1) (by omega)
    have e3 : E₁ (1 + ((D - 1 : ℕ) : ZMod (2 * D))) = E₁ (1 - ((D - 1 : ℕ) : ZMod (2 * D))) := by
      rw [← e1, ← e2]; exact e
    have := hE₁.inj e3
    have hn2 : 3 ≤ 2 * D := by omega
    have : (2 : ZMod (2 * D)) = 0 := by
      have h' : ((D - 1 : ℕ) : ZMod (2 * D)) + ((D - 1 : ℕ) : ZMod (2 * D)) + 2 = 0 := by
        have e3 : ((D - 1 : ℕ) : ZMod (2 * D)) + ((D - 1 : ℕ) : ZMod (2 * D)) + 2 =
            ((D - 1 + (D - 1) + 2 : ℕ) : ZMod (2 * D)) := by push_cast; ring
        rw [e3, show D - 1 + (D - 1) + 2 = 2 * D by omega, ZMod.natCast_self]
      linear_combination h' - this
    exact two_ne_zero_zmod hn2 this
  -- (S3) a shortest `q`–`a₁` walk `R`
  obtain ⟨R, hR, hRe, -⟩ := exists_nbw_of_dist h.conn q (G.dist q a₁) a₁ rfl
  have hRD : G.dist q a₁ = D := by
    have := h.diam q a₁
    by_contra hne
    exact S2b _ R hR hRe (by omega)
  rw [hRD] at hR
  have hRf : firstStep R ≠ some u := by
    intro hfy
    obtain ⟨s₀, hs, hRd, hRde⟩ := dropLast_mem_nbw (show R ∈ nbw G q (D - 1 + 1) by
      rwa [show D - 1 + 1 = D by omega])
    rw [hfy, Option.some.injEq] at hs
    subst hs
    exact S2a (D - 1) R.dropLast hRd (by rw [hRde, hRe]) (by omega)
  obtain ⟨r, hr, hradj⟩ := adj_second_of_mem_nbw (show R ∈ nbw G q (D - 1 + 1) by
    rwa [show D - 1 + 1 = D by omega])
  rw [hRe] at hradj
  have hR'' := drop_mem_nbw hR (show 1 ≤ D by omega)
  have hR''e : (R.drop 1).headD q = r := by
    have hne := ne_nil_of_mem_nbw hR
    rcases hR' : R with _ | ⟨a, t⟩
    · exact absurd hR' hne
    · rw [hR'] at hr
      simp only [List.tail_cons] at hr
      rcases t with _ | ⟨b, t'⟩
      · simp at hr
      · simp only [List.head?_cons, Option.some.injEq] at hr
        simp [hr]
  have hR''f : firstStep (R.drop 1) = firstStep R :=
    firstStep_drop (by rw [length_of_mem_nbw hR]; omega)
  -- `u, q, R''` reaches `r` in `D` steps
  obtain ⟨hWr, hWre, hWrf, -⟩ := prepend_step hqadj hR'' (fun _ => by rw [hR''f]; exact hRf)
  rw [show D - 1 + 1 = D by omega] at hWr
  have hrNa : r ≠ Na := by
    intro e
    refine noZ D _ Za hWr le_rfl hZa (by rw [hWre, hR''e, e, hZae]) ?_
    intro e'; rw [e', fZa, Option.some.injEq] at hWrf; exact hpq hWrf
  have hrNb : r ≠ Nb := by
    intro e
    refine noZ D _ Zb hWr le_rfl hZb (by rw [hWre, hR''e, e, hZbe]) ?_
    intro e'; rw [e', fZb, Option.some.injEq] at hWrf; exact hqs hWrf.symm
  -- (S4) the third neighbour `r₂` of `q`, and a shortest `r₂`–`a₁` walk `S`
  obtain ⟨r₁, hr₁, hqr₁⟩ := firstStep_adj (show R ∈ nbw G q (D - 1 + 1) by
    rwa [show D - 1 + 1 = D by omega])
  have hr₁y : r₁ ≠ u := by intro e; apply hRf; rw [hr₁, e]
  obtain ⟨r₂, hqr₂, hr₂y, hr₂r₁⟩ := third_neighbor h hqadj.symm hqr₁ (Ne.symm hr₁y)
  obtain ⟨S, hS, hSe, -⟩ := exists_nbw_of_dist h.conn r₂ (G.dist r₂ a₁) a₁ rfl
  set ℓS := G.dist r₂ a₁
  have hℓS := h.diam r₂ a₁
  have hℓS1 : 1 ≤ ℓS := by
    by_contra h0
    have h0' : ℓS = 0 := by omega
    rw [h0', mem_nbw_zero] at hS
    rw [hS] at hSe
    simp only [List.headD_cons] at hSe
    have hst : [r₂, q] ∈ nbw G q 1 :=
      mem_nbw_succ.mpr ⟨r₂, [q], rfl, mem_nbw_zero.mpr rfl, by simpa using hqr₂, by simp⟩
    exact S2b 1 [r₂, q] hst (by simpa using hSe) (by omega)
  have hSf : firstStep S ≠ some q := by
    intro hfq
    obtain ⟨s₀, hs, hSd, hSde⟩ := dropLast_mem_nbw (show S ∈ nbw G r₂ (ℓS - 1 + 1) by
      rwa [show ℓS - 1 + 1 = ℓS by omega])
    rw [hfq, Option.some.injEq] at hs
    subst hs
    exact S2b (ℓS - 1) S.dropLast hSd (by rw [hSde, hSe]) (by omega)
  obtain ⟨b', hb', hb'adj⟩ := adj_second_of_mem_nbw (show S ∈ nbw G r₂ (ℓS - 1 + 1) by
    rwa [show ℓS - 1 + 1 = ℓS by omega])
  rw [hSe] at hb'adj
  have hS' := drop_mem_nbw hS (show 1 ≤ ℓS by omega)
  have hS'e : (S.drop 1).headD r₂ = b' := by
    have hne := ne_nil_of_mem_nbw hS
    rcases hS0 : S with _ | ⟨a, t⟩
    · exact absurd hS0 hne
    · rw [hS0] at hb'
      simp only [List.tail_cons] at hb'
      rcases t with _ | ⟨b, t'⟩
      · simp at hb'
      · simp only [List.head?_cons, Option.some.injEq] at hb'
        simp [hb']
  obtain ⟨hV₁, hV₁e, hV₁f, -⟩ := prepend_step hqr₂ hS' (fun hk => by
    rw [firstStep_drop (by rw [length_of_mem_nbw hS]; omega)]; exact hSf)
  rw [show ℓS - 1 + 1 = ℓS by omega] at hV₁
  rw [hS'e] at hV₁e
  -- `u, q, r₂, S'`
  obtain ⟨hW, hWe, hWf, -⟩ := prepend_step hqadj hV₁ (fun _ => by
    rw [hV₁f]; intro e; exact hr₂y (Option.some.inj e))
  rw [hV₁e] at hWe
  set V₁ := (S.drop 1).dropLast ++ [r₂, q]
  set W := V₁.dropLast ++ [q, u]
  -- general form of the arc argument
  have noZ2 : ∀ ℓ U Z ℓz, U ∈ nbw G u ℓ → ℓ ≤ D → Z ∈ nbw G u ℓz → ℓz + 1 ≤ D →
      U.headD u = Z.headD u → U ≠ Z → False := by
    intro ℓ U Z ℓz hU hℓ hZ hℓz he hne
    have lenZ := length_of_mem_nbw hZ
    rcases SAT U Z (mem_nbwLE hU hℓ) (mem_nbwLE hZ (by omega)) he hne with
      ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩ <;> (rw [h1] at lenZ; omega)
  have hpred_ne : ℓS = D → ∀ (Z : List V), Z ∈ nbw G u (D - 1) → W.headD u = Z.headD u →
      firstStep W ≠ firstStep Z → W.tail.head? ≠ Z.tail.head? := by
    intro hℓD Z hZ he hfz heq
    have hW1 := drop_mem_nbw hW (show 1 ≤ ℓS + 1 by omega)
    have hZ1 := drop_mem_nbw hZ (show 1 ≤ D - 1 by omega)
    refine noZ2 _ _ _ _ hW1 (by omega) hZ1 (by omega) ?_ ?_
    · rw [List.drop_one, List.drop_one, List.headD_eq_head?_getD, List.headD_eq_head?_getD, heq]
    · intro e
      have := congrArg List.length e
      rw [length_of_mem_nbw hW1, length_of_mem_nbw hZ1] at this
      omega
  rcases h.eq_of_adj_of_three hradj Na_adj Nb_adj hrNa hrNb hNab hb'adj with hb | hb | hb
  · -- entering through `r`: an odd cycle through `q`, which is on `E₂`
    have hne : V₁ ≠ R.drop 1 := by
      intro e; rw [e, hR''f, hr₁, Option.some.injEq] at hV₁f; exact hr₂r₁ hV₁f.symm
    have hlens := h.repeat_lengths q hV₁ hR'' hℓS (by omega) (by rw [hV₁e, hR''e, hb]) hne
    obtain ⟨Codd, hCodd, hCo, -⟩ := h.cycle_of_repeat q hV₁ hR'' hℓS (by omega)
      (by rw [hV₁e, hR''e, hb]) hne (2 * D - 1) (by omega)
    have hC0 : Codd 0 = q := by
      have := hCo 0 (by omega); rwa [Nat.cast_zero, pos_zero hV₁] at this
    exact no_odd_cycle h hCodd
  · -- entering through `Na`
    rcases Nat.lt_or_ge ℓS D with hlt | hge
    · refine noZ (ℓS + 1) W Za hW (by omega) hZa (by rw [hWe, hb, hZae]) ?_
      intro e; rw [e, fZa, Option.some.injEq] at hWf; exact hpq hWf
    · have hℓD : ℓS = D := by omega
      rw [hℓD] at hW
      have hfirst : firstStep W ≠ firstStep Za := by
        rw [hWf, fZa]; intro e; exact hpq (Option.some.inj e).symm
      obtain ⟨U₁, U₂, hU₁, hU₂, hUe, hU₁f, hU₂f, hUne, -, -⟩ := rebalance' (R := D) hW hZa
        (by rw [hWe, hb, hZae]) (hpred_ne hℓD Za hZa (by rw [hWe, hb, hZae]) hfirst) hfirst
        (by omega) (by omega) (by omega)
      rw [hWf] at hU₁f
      rw [fZa] at hU₂f
      rcases SAT U₁ U₂ hU₁ hU₂ hUe hUne with ⟨h1 | h1, -⟩ | ⟨-, h1 | h1⟩
      · rw [h1, fA₁, Option.some.injEq] at hU₁f; exact hpq hU₁f
      · rw [h1, fB₁, Option.some.injEq] at hU₁f; exact hqs hU₁f.symm
      · rw [h1, fA₂, Option.some.injEq] at hU₂f; exact hpq hU₂f.symm
      · rw [h1, fB₂, Option.some.injEq] at hU₂f; exact hps hU₂f.symm
  · -- entering through `Nb`
    rcases Nat.lt_or_ge ℓS D with hlt | hge
    · refine noZ (ℓS + 1) W Zb hW (by omega) hZb (by rw [hWe, hb, hZbe]) ?_
      intro e; rw [e, fZb, Option.some.injEq] at hWf; exact hqs hWf.symm
    · have hℓD : ℓS = D := by omega
      rw [hℓD] at hW
      have hfirst : firstStep W ≠ firstStep Zb := by
        rw [hWf, fZb]; intro e; exact hqs (Option.some.inj e)
      obtain ⟨U₁, U₂, hU₁, hU₂, hUe, hU₁f, hU₂f, hUne, -, hU₂p⟩ := rebalance' (R := D) hW hZb
        (by rw [hWe, hb, hZbe]) (hpred_ne hℓD Zb hZb (by rw [hWe, hb, hZbe]) hfirst) hfirst
        (by omega) (by omega) (by omega)
      rw [hWf] at hU₁f
      rw [fZb] at hU₂f
      rcases SAT U₁ U₂ hU₁ hU₂ hUe hUne with ⟨h1 | h1, -⟩ | ⟨-, h1 | h1⟩
      · rw [h1, fA₁, Option.some.injEq] at hU₁f; exact hpq hU₁f
      · rw [h1, fB₁, Option.some.injEq] at hU₁f; exact hqs hU₁f.symm
      · rw [h1, fA₂, Option.some.injEq] at hU₂f; exact hqs hU₂f
      · -- `U₂` is the `s`-arc of `E₂`, and agrees with `Zb` for `D - 1` steps
        have e3 := hU₂p j (by omega)
        rw [pos_prefix hB₁ (by omega) (by omega), h1, pB₂ j (by omega), pB₁ j (by omega)] at e3
        exact hdiv e3.symm

/-- With no odd cycles, both walks of a repeat pair have length `D`. -/
theorem pair_lengths (x : V) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (hL₁ : L₁ ≤ D) (hL₂ : L₂ ≤ D) (he : W₁.headD x = W₂.headD x)
    (hne : W₁ ≠ W₂) : L₁ = D ∧ L₂ = D := by
  obtain ⟨-, -, hsum⟩ := h.repeat_lengths x h₁ h₂ hL₁ hL₂ he hne
  by_contra hc
  have : L₁ + L₂ = 2 * D - 1 := by omega
  obtain ⟨c, hc', -, -⟩ := h.cycle_of_repeat x h₁ h₂ hL₁ hL₂ he hne (2 * D - 1) this
  exact no_odd_cycle h hc'

/-- **A free direction is impossible** (Claims G and H). If every repeat pair at `u` leaves `u` by
`E 1` or `E (-1)`, where `E` is a `2D`-cycle with `E 0 = u`, then no third neighbour `u'` exists. -/
theorem free_dir {E : ZMod (2 * D) → V} (hE : IsCycleMap G (2 * D) E) {u u' : V} (hE0 : E 0 = u)
    (hsat : ∀ U₁ U₂, U₁ ∈ nbwLE G u D → U₂ ∈ nbwLE G u D → U₁.headD u = U₂.headD u → U₁ ≠ U₂ →
      firstStep U₁ = some (E 1) ∨ firstStep U₁ = some (E (-1)))
    (hu' : G.Adj u u') (hu'1 : u' ≠ E 1) (hu'2 : u' ≠ E (-1)) : False := by
  classical
  have hD := h.four_le
  have hn2 : 3 ≤ 2 * D := by omega
  obtain ⟨hA, hB, eA, eB, nAB, fA, fB, pA, pB⟩ := even_arcs (show 2 ≤ D by omega) hE 0
  simp only [zero_add, zero_sub, neg_zero] at hA hB eA eB fA fB pA pB
  rw [hE0] at hA hB eA eB pA pB
  set A := arc (fun j => E j) 0 D
  set B := arc (fun j => E (-j)) 0 D
  set y := E (D : ℕ)
  have hfs : ∀ U, firstStep U = some u' → ∀ U₂, U ∈ nbwLE G u D → U₂ ∈ nbwLE G u D →
      U.headD u = U₂.headD u → U ≠ U₂ → False := by
    intro U hU U₂ h1 h2 he hne
    rcases hsat U U₂ h1 h2 he hne with e | e <;> rw [hU, Option.some.injEq] at e
    · exact hu'1 e
    · exact hu'2 e
  -- the arcs of length `D - 1` to the neighbours of `y` on the cycle
  obtain ⟨hZa, hZae⟩ := prefix_mem_nbw hA (show D - 1 ≤ D by omega)
  obtain ⟨hZb, hZbe⟩ := prefix_mem_nbw hB (show D - 1 ≤ D by omega)
  have fZa : firstStep (A.drop (D - (D - 1))) = some (E 1) := by
    rw [firstStep_prefix hA (by omega) (by omega), fA]
  have fZb : firstStep (B.drop (D - (D - 1))) = some (E (-1)) := by
    rw [firstStep_prefix hB (by omega) (by omega), fB]
  set Na := pos u A (D - 1)
  set Nb := pos u B (D - 1)
  have Na_adj : G.Adj y Na := by
    have := adj_pos hA (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hA, eA] at this; exact this.symm
  have Nb_adj : G.Adj y Nb := by
    have := adj_pos hB (show D - 1 < D by omega)
    rw [show D - 1 + 1 = D by omega, pos_length hB, eB] at this; exact this.symm
  -- (G) walks of length `≤ D` from `u'` to `y`
  have G1 : ∀ ℓ W, W ∈ nbw G u' ℓ → W.headD u' = y → ℓ ≤ D → firstStep W ≠ some u := by
    intro ℓ W hW hWe hℓ hfu
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
    · rw [mem_nbw_zero.mp hW] at hfu; simp [firstStep] at hfu; exact hu'.ne hfu.symm
    obtain ⟨s, hs, hWd, hWde⟩ := dropLast_mem_nbw (show W ∈ nbw G u' (ℓ - 1 + 1) by
      rwa [show ℓ - 1 + 1 = ℓ by omega])
    rw [hfu, Option.some.injEq] at hs
    subst hs
    have hne : W.dropLast ≠ A := by
      intro e; have := congrArg List.length e
      rw [length_of_mem_nbw hWd, length_of_mem_nbw hA] at this; omega
    have := (pair_lengths h u hWd hA (by omega) le_rfl (by rw [hWde, hWe, eA]) hne).1
    omega
  have G2 : ∀ ℓ W, W ∈ nbw G u' ℓ → W.headD u' = y → ℓ ≤ D → ℓ = D := by
    intro ℓ W hW hWe hℓ
    by_contra hlt
    obtain ⟨hV, hVe, hVf, -⟩ := prepend_step hu' hW (fun _ => G1 ℓ W hW hWe hℓ)
    refine hfs _ hVf A (mem_nbwLE hV (by omega)) (mem_nbwLE hA le_rfl) (by rw [hVe, hWe, eA]) ?_
    intro e; rw [e, fA, Option.some.injEq] at hVf; exact hu'1 hVf.symm
  have G3 : ∀ ℓ W, W ∈ nbw G u' ℓ → W.headD u' = y → ℓ ≤ D →
      ∀ t ∈ W.tail.head?, t ≠ Na ∧ t ≠ Nb := by
    intro ℓ W hW hWe hℓ t ht
    have hℓD := G2 ℓ W hW hWe hℓ
    subst hℓD
    have hW1 := drop_mem_nbw hW (show 1 ≤ ℓ by omega)
    have hW1e : (W.drop 1).headD u' = t := by
      rw [List.drop_one, List.headD_eq_head?_getD, Option.mem_def.mp ht]; rfl
    have hW1f : firstStep (W.drop 1) ≠ some u := by
      rw [firstStep_drop (by rw [length_of_mem_nbw hW]; omega)]; exact G1 ℓ W hW hWe le_rfl
    obtain ⟨hV, hVe, hVf, -⟩ := prepend_step hu' hW1 (fun _ => hW1f)
    rw [show ℓ - 1 + 1 = ℓ by omega] at hV
    constructor
    · intro e
      refine hfs _ hVf _ (mem_nbwLE hV le_rfl) (mem_nbwLE hZa (by omega)) (by rw [hVe, hW1e, e, hZae]) ?_
      intro e'; rw [e', fZa, Option.some.injEq] at hVf; exact hu'1 hVf.symm
    · intro e
      refine hfs _ hVf _ (mem_nbwLE hV le_rfl) (mem_nbwLE hZb (by omega)) (by rw [hVe, hW1e, e, hZbe]) ?_
      intro e'; rw [e', fZb, Option.some.injEq] at hVf; exact hu'2 hVf.symm
  -- the shortest walk `P` from `u'` to `y`, entering `y` through `ys` off the cycle
  obtain ⟨P, hP, hPe, -⟩ := exists_nbw_of_dist h.conn u' (G.dist u' y) y rfl
  have hPD := G2 _ P hP hPe (h.diam u' y)
  rw [hPD] at hP
  have hP' : P ∈ nbw G u' (D - 1 + 1) := by rwa [show D - 1 + 1 = D by omega]
  obtain ⟨ys, hys, hysadj⟩ := adj_second_of_mem_nbw hP'
  rw [hPe] at hysadj
  obtain ⟨hysNa, hysNb⟩ := G3 D P hP hPe le_rfl ys (by rw [hys]; rfl)
  have hP1 := drop_mem_nbw hP (show 1 ≤ D by omega)
  have hP1e : (P.drop 1).headD u' = ys := by
    rw [List.drop_one, List.headD_eq_head?_getD, hys]; rfl
  obtain ⟨p₁, hp₁, hu'p₁⟩ := firstStep_adj hP'
  have hp₁u : p₁ ≠ u := by intro e; apply G1 D P hP hPe le_rfl; rw [hp₁, e]
  have hP1f : firstStep (P.drop 1) = some p₁ := by
    rw [firstStep_drop (by rw [length_of_mem_nbw hP]; omega), hp₁]
  obtain ⟨u'', hu'u'', hu''u, hu''p₁⟩ := third_neighbor h hu'.symm hu'p₁ (Ne.symm hp₁u)
  -- a shortest walk `X` from `u''` to `y`
  obtain ⟨X, hX, hXe, -⟩ := exists_nbw_of_dist h.conn u'' (G.dist u'' y) y rfl
  set ℓX := G.dist u'' y
  have hℓX := h.diam u'' y
  have hℓX1 : 1 ≤ ℓX := by
    by_contra h0
    have h0' : ℓX = 0 := by omega
    rw [h0', mem_nbw_zero] at hX
    rw [hX] at hXe
    simp only [List.headD_cons] at hXe
    have hst : [u'', u'] ∈ nbw G u' 1 :=
      mem_nbw_succ.mpr ⟨u'', [u'], rfl, mem_nbw_zero.mpr rfl, by simpa using hu'u'', by simp⟩
    have := G2 1 [u'', u'] hst (by simpa using hXe) (by omega)
    omega
  have hXf : firstStep X ≠ some u' := by
    intro hfu
    obtain ⟨s, hs, hXd, hXde⟩ := dropLast_mem_nbw (show X ∈ nbw G u'' (ℓX - 1 + 1) by
      rwa [show ℓX - 1 + 1 = ℓX by omega])
    rw [hfu, Option.some.injEq] at hs
    subst hs
    have := G2 (ℓX - 1) X.dropLast hXd (by rw [hXde, hXe]) (by omega)
    omega
  obtain ⟨xs, hxs, hxsadj⟩ := adj_second_of_mem_nbw (show X ∈ nbw G u'' (ℓX - 1 + 1) by
    rwa [show ℓX - 1 + 1 = ℓX by omega])
  rw [hXe] at hxsadj
  have hX1 := drop_mem_nbw hX (show 1 ≤ ℓX by omega)
  have hX1e : (X.drop 1).headD u'' = xs := by
    rw [List.drop_one, List.headD_eq_head?_getD, hxs]; rfl
  obtain ⟨hV', hV'e, hV'f, -⟩ := prepend_step hu'u'' hX1 (fun hk => by
    rw [firstStep_drop (by rw [length_of_mem_nbw hX]; omega)]; exact hXf)
  rw [show ℓX - 1 + 1 = ℓX by omega] at hV'
  rw [hX1e] at hV'e
  have hNab : Na ≠ Nb := by
    intro e
    have e1 := pA (D - 1) (by omega)
    have e2 := pB (D - 1) (by omega)
    have e3 : E ((D - 1 : ℕ) : ZMod (2 * D)) = E (-((D - 1 : ℕ) : ZMod (2 * D))) := by
      rw [← e1, ← e2]; exact e
    have := hE.inj e3
    have h' : ((D - 1 + (D - 1) : ℕ) : ZMod (2 * D)) = 0 := by
      push_cast; linear_combination this
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  obtain ⟨hV, hVe, hVf, -⟩ := prepend_step hu' hV' (fun _ => by
    rw [hV'f]; intro e; exact hu''u (Option.some.inj e))
  rw [hV'e] at hVe
  set V := ((X.drop 1).dropLast ++ [u'', u']).dropLast ++ [u', u]
  have finish : ∀ Z, Z ∈ nbw G u (D - 1) → firstStep Z ≠ some u' → Z.headD u = xs → False := by
    intro Z hZ hZf hZe
    have hne : V ≠ Z := by intro e; rw [e] at hVf; exact hZf hVf
    rcases Nat.lt_or_ge ℓX D with hlt | hge
    · exact hfs V hVf Z (mem_nbwLE hV (by omega)) (mem_nbwLE hZ (by omega)) (by rw [hVe, hZe]) hne
    · have hℓD : ℓX = D := by omega
      rw [hℓD] at hV
      have hjunc : V.tail.head? ≠ Z.tail.head? := by
        intro heq
        have hV1 := drop_mem_nbw hV (show 1 ≤ D + 1 by omega)
        have hZ1 := drop_mem_nbw hZ (show 1 ≤ D - 1 by omega)
        have hne1 : V.drop 1 ≠ Z.drop 1 := by
          intro e; have := congrArg List.length e
          rw [length_of_mem_nbw hV1, length_of_mem_nbw hZ1] at this; omega
        have := (pair_lengths h u hV1 hZ1 (by omega) (by omega)
          (by rw [List.drop_one, List.drop_one, List.headD_eq_head?_getD,
            List.headD_eq_head?_getD, heq]) hne1).2
        omega
      have hfirst : firstStep V ≠ firstStep Z := by rw [hVf]; exact Ne.symm hZf
      obtain ⟨U₁, U₂, hU₁, hU₂, hUe, hU₁f, -, hUne, -, -⟩ := rebalance' (R := D) hV hZ
        (by rw [hVe, hZe]) hjunc hfirst (by omega) (by omega) (by omega)
      exact hfs U₁ (by rw [hU₁f, hVf]) U₂ hU₁ hU₂ hUe hUne
  rcases h.eq_of_adj_of_three hysadj Na_adj Nb_adj hysNa hysNb hNab hxsadj with hb | hb | hb
  · -- through `ys`: a pair at `u'` of total length `≤ 2D - 1`
    have hne : (X.drop 1).dropLast ++ [u'', u'] ≠ P.drop 1 := by
      intro e; rw [e, hP1f, Option.some.injEq] at hV'f; exact hu''p₁ hV'f.symm
    have := pair_lengths h u' hV' hP1 hℓX (by omega) (by rw [hV'e, hP1e, hb]) hne
    omega
  · exact finish _ hZa (by rw [fZa]; intro e; exact hu'1 (Option.some.inj e).symm) (by rw [hZae, hb])
  · exact finish _ hZb (by rw [fZb]; intro e; exact hu'2 (Option.some.inj e).symm) (by rw [hZbe, hb])

/-- Two repeat pairs at `x` (to `w` and `w₂`, possibly equal) whose first walks leave `x` the
same way and whose second walks leave differently are impossible. -/
theorem share_one (x : V) {W₁ W₂ W₃ W₄ : List V} (h₁ : W₁ ∈ nbw G x D) (h₂ : W₂ ∈ nbw G x D)
    (h₃ : W₃ ∈ nbw G x D) (h₄ : W₄ ∈ nbw G x D) (e₁₂ : W₁.headD x = W₂.headD x)
    (e₃₄ : W₃.headD x = W₄.headD x) (n₁₂ : W₁ ≠ W₂) (n₃₄ : W₃ ≠ W₄)
    (hs : firstStep W₁ = firstStep W₃) (hpq : firstStep W₂ ≠ firstStep W₄) : False := by
  classical
  have hD := h.four_le
  have hn2 : 3 ≤ 2 * D := by omega
  obtain ⟨C₁, hC₁, hC₁a, hC₁b⟩ := h.cycle_of_repeat x h₁ h₂ le_rfl le_rfl e₁₂ n₁₂ (2 * D) (by omega)
  obtain ⟨C₂, hC₂, hC₂a, hC₂b⟩ := h.cycle_of_repeat x h₃ h₄ le_rfl le_rfl e₃₄ n₃₄ (2 * D) (by omega)
  have fs₁ := firstStep_pos_one h₁ (by omega)
  have fs₂ := firstStep_pos_one h₂ (by omega)
  have fs₃ := firstStep_pos_one h₃ (by omega)
  have fs₄ := firstStep_pos_one h₄ (by omega)
  have hs' : pos x W₁ 1 = pos x W₃ 1 := by rw [fs₁, fs₃] at hs; exact Option.some.inj hs
  have hpq' : pos x W₂ 1 ≠ pos x W₄ 1 := by intro e; apply hpq; rw [fs₂, fs₄, e]
  have c1 : ∀ (C : ZMod (2 * D) → V) (W W' : List V), W ∈ nbw G x D → (∀ k, k ≤ D → C k = pos x W k) →
      (∀ k, k ≤ D → C (-(k : ZMod (2 * D))) = pos x W' k) →
      C 0 = x ∧ C 1 = pos x W 1 ∧ C (1 + 1) = pos x W 2 ∧ C (-1) = pos x W' 1 := by
    intro C W W' hW ha hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := ha 0 (by omega); rw [Nat.cast_zero] at this; rw [this, pos_zero hW]
    · have := ha 1 (by omega); rwa [Nat.cast_one] at this
    · have := ha 2 (by omega); rwa [show ((2 : ℕ) : ZMod (2 * D)) = 1 + 1 by norm_num] at this
    · have := hb 1 (by omega); rwa [Nat.cast_one] at this
  obtain ⟨C₁0, C₁1, C₁2, C₁m1⟩ := c1 C₁ W₁ W₂ h₁ hC₁a hC₁b
  obtain ⟨C₂0, C₂1, C₂2, C₂m1⟩ := c1 C₂ W₃ W₄ h₃ hC₂a hC₂b
  have castA : (1 : ZMod (2 * D)) + ((D : ℕ) : ZMod (2 * D)) = -((D - 1 : ℕ) : ZMod (2 * D)) := by
    have : ((D - 1 : ℕ) : ZMod (2 * D)) + 1 + (D : ℕ) = 0 := by
      have e : ((D - 1 : ℕ) : ZMod (2 * D)) + 1 + (D : ℕ) = ((D - 1 + 1 + D : ℕ) : ZMod (2 * D)) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [e, show D - 1 + 1 + D = 2 * D by omega, ZMod.natCast_self]
    linear_combination this
  have hanti : C₁ (1 + (D : ℕ)) ≠ C₂ (1 + (D : ℕ)) := by
    intro e
    rw [castA, hC₁b (D - 1) (by omega), hC₂b (D - 1) (by omega)] at e
    obtain ⟨hp1, hp1e⟩ := prefix_mem_nbw h₂ (show D - 1 ≤ D by omega)
    obtain ⟨hp2, hp2e⟩ := prefix_mem_nbw h₄ (show D - 1 ≤ D by omega)
    have := h.unique x (mem_nbwLE hp1 le_rfl) (mem_nbwLE hp2 le_rfl) (by rw [hp1e, hp2e, e])
    have e1 : pos x (W₂.drop (D - (D - 1))) 1 = pos x (W₄.drop (D - (D - 1))) 1 := by rw [this]
    rw [pos_prefix h₂ (by omega) (by omega), pos_prefix h₄ (by omega) (by omega)] at e1
    exact hpq' e1
  set sv := pos x W₁ 1
  have C₂1' : C₂ 1 = sv := by rw [C₂1, ← hs']
  by_cases hsame2 : pos x W₁ 2 = pos x W₃ 2
  · -- both cycles leave `sv` by `x` and by `pos x W₁ 2`: a free direction at `sv`
    have hE := hC₁.shift 1
    set E := fun t => C₁ (1 + t)
    have E0 : E 0 = sv := by simp [E, C₁1]
    have E1 : E 1 = pos x W₁ 2 := by simp only [E]; exact C₁2
    have Em1 : E (-1) = x := by simp only [E]; rw [show (1 : ZMod (2 * D)) + -1 = 0 by ring, C₁0]
    obtain ⟨hA₁, hB₁, eA₁, eB₁, nAB₁, fA₁, fB₁, -, -⟩ := even_arcs (show 2 ≤ D by omega) hC₁ 1
    obtain ⟨hA₂, hB₂, eA₂, eB₂, nAB₂, fA₂, fB₂, -, -⟩ := even_arcs (show 2 ≤ D by omega) hC₂ 1
    rw [C₁1] at hA₁ hB₁ eA₁ eB₁
    rw [C₂1'] at hA₂ hB₂ eA₂ eB₂
    rw [sub_self, C₁0] at fB₁
    rw [sub_self, C₂0] at fB₂
    rw [C₁2] at fA₁
    rw [C₂2, ← hsame2] at fA₂
    have hsat : ∀ U₁ U₂, U₁ ∈ nbwLE G sv D → U₂ ∈ nbwLE G sv D → U₁.headD sv = U₂.headD sv →
        U₁ ≠ U₂ → firstStep U₁ = some (E 1) ∨ firstStep U₁ = some (E (-1)) := by
      intro U₁ U₂ hU₁ hU₂ he hne
      rw [E1, Em1]
      rcases sat_two h sv hanti (mem_nbwLE hA₁ le_rfl) (mem_nbwLE hB₁ le_rfl) (mem_nbwLE hA₂ le_rfl)
        (mem_nbwLE hB₂ le_rfl) eA₁ eB₁ eA₂ eB₂ nAB₁ nAB₂ hU₁ hU₂ he hne with
        ⟨h1 | h1, -⟩ | ⟨h1 | h1, -⟩
      · left; rw [h1, fA₁]
      · right; rw [h1, fB₁]
      · left; rw [h1, fA₂]
      · right; rw [h1, fB₂]
    have ha1 : G.Adj sv (E 1) := by have := hE.adj 0; rwa [zero_add, E0] at this
    have ha2 : G.Adj sv (E (-1)) := by
      have := (hE.adj (-1)).symm; rwa [neg_add_cancel, E0] at this
    have h12 : E 1 ≠ E (-1) := by
      intro e; have := hE.inj e
      exact two_ne_zero_zmod hn2 (by linear_combination this)
    obtain ⟨u', hu', hu'1, hu'2⟩ := third_neighbor h ha1 ha2 h12
    exact free_dir h hE E0 hsat hu' hu'1 hu'2
  · -- the cycles separate right after `sv`: Lemma 4
    have hF₁ := (hC₁.shift 1).reflect
    have hF₂ := (hC₂.shift 1).reflect
    refine lemma4core h hF₁ hF₂ (u := x) (s := sv) ?_ ?_ ?_ ?_ ?_ (j := 2) le_rfl (by omega) ?_
    · simp [C₁1]
    · simp [C₂1']
    · rw [show (1 : ZMod (2 * D)) + -1 = 0 by ring, C₁0]
    · rw [show (1 : ZMod (2 * D)) + -1 = 0 by ring, C₂0]
    · rw [show (1 : ZMod (2 * D)) + -(1 + 1) = -1 by ring, C₁m1, C₂m1]
      exact hpq'
    · rw [show (1 : ZMod (2 * D)) + -(1 - ((2 : ℕ) : ZMod (2 * D))) = 1 + 1 by push_cast; ring, C₁2, C₂2]
      exact hsame2

/-- Walks in a repeat pair have length exactly `D`. -/
theorem mem_nbw_D_of_pair (x : V) {W W' : List V} (hW : W ∈ nbwLE G x D) (hW' : W' ∈ nbwLE G x D)
    (he : W.headD x = W'.headD x) (hne : W ≠ W') : W ∈ nbw G x D ∧ W' ∈ nbw G x D := by
  obtain ⟨L, hL, hWL⟩ := mem_biUnion.mp hW
  obtain ⟨L', hL', hWL'⟩ := mem_biUnion.mp hW'
  rw [mem_range] at hL hL'
  obtain ⟨e1, e2⟩ := pair_lengths h x hWL hWL' (by omega) (by omega) he hne
  rw [e1] at hWL; rw [e2] at hWL'
  exact ⟨hWL, hWL'⟩

/-- **Jørgensen (1992).** There is no `Def2` graph: no cubic graph of diameter at most `D ≥ 4`
has `M(3, D) - 2` vertices. -/
theorem def2_false : False := by
  classical
  have hD := h.four_le
  have hn2 : 3 ≤ 2 * D := by omega
  obtain ⟨x⟩ := h.conn.nonempty
  -- a repeat at `x`
  have hb := h.budget_eq x
  obtain ⟨w, hw⟩ : ∃ w, 2 ≤ mult (G := G) x D w := by
    by_contra hc
    push Not at hc
    have : ∑ w, ((mult (G := G) x D w : ℤ) - 1) ≤ 0 :=
      sum_nonpos fun w _ => by have := hc w; omega
    omega
  have fib : ∀ v, 2 ≤ mult (G := G) x D v → ∃ W W', W ∈ nbw G x D ∧ W' ∈ nbw G x D ∧
      W.headD x = v ∧ W'.headD x = v ∧ W ≠ W' := by
    intro v hv
    obtain ⟨W, hW, W', hW', hne⟩ := one_lt_card.mp (show 1 < mult (G := G) x D v by omega)
    rw [mem_filter] at hW hW'
    obtain ⟨h1, h2⟩ := mem_nbw_D_of_pair h x hW.1 hW'.1 (by rw [hW.2, hW'.2]) hne
    exact ⟨W, W', h1, h2, hW.2, hW'.2, hne⟩
  obtain ⟨W₁, W₂, h₁, h₂, e₁, e₂, n₁₂⟩ := fib w hw
  have fsne : ∀ {U U' : List V}, U ∈ nbw G x D → U' ∈ nbw G x D → U.headD x = U'.headD x →
      U ≠ U' → firstStep U ≠ firstStep U' :=
    fun hU hU' he hne => h.firstStep_ne x hU hU' le_rfl le_rfl he hne
  by_cases h3 : 3 ≤ mult (G := G) x D w
  · -- Θ: a third walk to `w`
    obtain ⟨W₃, hW₃, hne⟩ : ∃ W₃ ∈ (nbwLE G x D).filter (fun l => l.headD x = w), W₃ ≠ W₁ ∧ W₃ ≠ W₂ := by
      by_contra hc
      push Not at hc
      have hsub : (nbwLE G x D).filter (fun l => l.headD x = w) ⊆ {W₁, W₂} := by
        intro l hl
        by_cases e : l = W₁
        · simp [e]
        · simp [hc l hl e]
      have := card_le_card hsub
      rw [card_pair n₁₂] at this
      unfold mult at h3
      omega
    rw [mem_filter] at hW₃
    obtain ⟨h₃, -⟩ := mem_nbw_D_of_pair h x hW₃.1 (mem_nbwLE h₁ le_rfl) (by rw [hW₃.2, e₁]) hne.1
    exact share_one h x h₁ h₂ h₁ h₃ (by rw [e₁, e₂]) (by rw [e₁, hW₃.2]) n₁₂ (Ne.symm hne.1) rfl
      (fsne h₂ h₃ (by rw [e₂, hW₃.2]) (Ne.symm hne.2))
  -- a second repeat `w₂`
  obtain ⟨w₂, hw₂, hww⟩ : ∃ w₂, 2 ≤ mult (G := G) x D w₂ ∧ w₂ ≠ w := by
    by_contra hc
    push Not at hc
    have : ∑ v, ((mult (G := G) x D v : ℤ) - 1) ≤ 1 := by
      rw [← add_sum_erase _ _ (mem_univ w)]
      have : ∑ v ∈ univ.erase w, ((mult (G := G) x D v : ℤ) - 1) ≤ 0 :=
        sum_nonpos fun v hv => by
          have := hc v
          by_cases e : 2 ≤ mult (G := G) x D v
          · exact absurd (this e) (mem_erase.mp hv).1
          · omega
      omega
    omega
  obtain ⟨W₃, W₄, h₃, h₄, e₃, e₄, n₃₄⟩ := fib w₂ hw₂
  have f12 := fsne h₁ h₂ (by rw [e₁, e₂]) n₁₂
  have f34 := fsne h₃ h₄ (by rw [e₃, e₄]) n₃₄
  -- the same two directions at `x`: a free direction
  have same : firstStep W₁ = firstStep W₃ ∧ firstStep W₂ = firstStep W₄ ∨
      firstStep W₁ = firstStep W₄ ∧ firstStep W₂ = firstStep W₃ → False := by
    intro hsame
    obtain ⟨C, hC, hCa, hCb⟩ := h.cycle_of_repeat x h₁ h₂ le_rfl le_rfl (by rw [e₁, e₂]) n₁₂ (2 * D)
      (by omega)
    have C0 : C 0 = x := by have := hCa 0 (by omega); rw [Nat.cast_zero, pos_zero h₁] at this; exact this
    have C1 : C 1 = pos x W₁ 1 := by have := hCa 1 (by omega); rwa [Nat.cast_one] at this
    have Cm1 : C (-1) = pos x W₂ 1 := by have := hCb 1 (by omega); rwa [Nat.cast_one] at this
    have fs₁ := firstStep_pos_one h₁ (by omega)
    have fs₂ := firstStep_pos_one h₂ (by omega)
    have hsat : ∀ U₁ U₂, U₁ ∈ nbwLE G (C 0) D → U₂ ∈ nbwLE G (C 0) D → U₁.headD (C 0) = U₂.headD (C 0) →
        U₁ ≠ U₂ → firstStep U₁ = some (C 1) ∨ firstStep U₁ = some (C (-1)) := by
      intro U₁ U₂ hU₁ hU₂ he hne
      rw [C0] at hU₁ hU₂ he
      rw [C1, Cm1, ← fs₁, ← fs₂]
      rcases sat_two h x (Ne.symm hww) (mem_nbwLE h₁ le_rfl) (mem_nbwLE h₂ le_rfl)
        (mem_nbwLE h₃ le_rfl) (mem_nbwLE h₄ le_rfl) e₁ e₂ e₃ e₄ n₁₂ n₃₄ hU₁ hU₂ he hne with
        ⟨h1 | h1, -⟩ | ⟨h1 | h1, -⟩ <;> rw [h1]
      · left; rfl
      · right; rfl
      · rcases hsame with ⟨a, -⟩ | ⟨-, b⟩
        · left; exact a.symm
        · right; exact b.symm
      · rcases hsame with ⟨-, b⟩ | ⟨a, -⟩
        · right; exact b.symm
        · left; exact a.symm
    have ha1 : G.Adj (C 0) (C 1) := by have := hC.adj 0; rwa [zero_add] at this
    have ha2 : G.Adj (C 0) (C (-1)) := by have := (hC.adj (-1)).symm; rwa [neg_add_cancel] at this
    have h12 : C 1 ≠ C (-1) := by
      intro e; have := hC.inj e
      exact two_ne_zero_zmod hn2 (by linear_combination this)
    obtain ⟨u', hu', hu'1, hu'2⟩ := third_neighbor h ha1 ha2 h12
    exact free_dir h hC rfl hsat hu' hu'1 hu'2
  by_cases a13 : firstStep W₁ = firstStep W₃
  · by_cases a24 : firstStep W₂ = firstStep W₄
    · exact same (Or.inl ⟨a13, a24⟩)
    · exact share_one h x h₁ h₂ h₃ h₄ (by rw [e₁, e₂]) (by rw [e₃, e₄]) n₁₂ n₃₄ a13 a24
  by_cases a14 : firstStep W₁ = firstStep W₄
  · by_cases a23 : firstStep W₂ = firstStep W₃
    · exact same (Or.inr ⟨a14, a23⟩)
    · exact share_one h x h₁ h₂ h₄ h₃ (by rw [e₁, e₂]) (by rw [e₄, e₃]) n₁₂ (Ne.symm n₃₄) a14 a23
  by_cases a23 : firstStep W₂ = firstStep W₃
  · exact share_one h x h₂ h₁ h₃ h₄ (by rw [e₂, e₁]) (by rw [e₃, e₄]) (Ne.symm n₁₂) n₃₄ a23 a14
  by_cases a24 : firstStep W₂ = firstStep W₄
  · exact share_one h x h₂ h₁ h₄ h₃ (by rw [e₂, e₁]) (by rw [e₄, e₃]) (Ne.symm n₁₂) (Ne.symm n₃₄) a24 a13
  -- four different neighbours of `x`
  obtain ⟨s₁, hs₁, hx₁⟩ := firstStep_adj (show W₁ ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega])
  obtain ⟨s₂, hs₂, hx₂⟩ := firstStep_adj (show W₂ ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega])
  obtain ⟨s₃, hs₃, hx₃⟩ := firstStep_adj (show W₃ ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega])
  obtain ⟨s₄, hs₄, hx₄⟩ := firstStep_adj (show W₄ ∈ nbw G x (D - 1 + 1) by rwa [show D - 1 + 1 = D by omega])
  rw [hs₁, hs₂] at f12
  rw [hs₃, hs₄] at f34
  rw [hs₁, hs₃] at a13
  rw [hs₁, hs₄] at a14
  rw [hs₂, hs₃] at a23
  rw [hs₂, hs₄] at a24
  rcases h.eq_of_adj_of_three hx₁ hx₂ hx₃ (fun e => f12 (by rw [e]))
    (fun e => a13 (by rw [e])) (fun e => a23 (by rw [e])) hx₄ with e | e | e
  · exact a14 (by rw [e])
  · exact a24 (by rw [e])
  · exact f34 (by rw [e])

end Def2

end LeapsInBounds.Proofs.CubicJorgensen
