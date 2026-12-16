module

public import LeapsInBounds.Proofs.CubicCycles
import Mathlib.Tactic

/-!
# Cubic graphs of defect 2: the setting

`Def2 G D`: `G` is connected and cubic, every two vertices are within distance `D ≥ 4`, and `G`
has `M(3, D) - 2 = 3 · 2^D - 4` vertices. Jørgensen (1992) shows there is no such graph; this file
collects the two facts every step uses: each vertex has at most `2` repeats (`budget`), and walks
of length at most `D - 1` are determined by their ends (`unique`, girth at least `2D - 1`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectTwo

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cubic graph of diameter at most `D ≥ 4` with `M(3, D) - 2` vertices. -/
structure Def2 (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Prop where
  conn : G.Connected
  cubic : IsCubic G
  diam : ∀ x w, G.dist x w ≤ D
  card : (Fintype.card V : ℤ) = 3 * 2 ^ D - 4
  four_le : 4 ≤ D

namespace Def2

variable {D : ℕ} (h : Def2 G D)
include h

/-- Each vertex has at most two repeats, counted with multiplicity. -/
theorem budget (x : V) (W : Finset V) : ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) ≤ 2 := by
  have := sum_mult_sub_one_le h.conn h.cubic x D (h.diam x) W
  rw [h.card] at this
  linarith

/-- The losses `g j` vanish for `1 ≤ j ≤ D - 2`. -/
theorem g_eq_zero (x : V) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 2 ≤ D) : g (G := G) x j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 3 := ⟨D - 3, by have := h.four_le; omega⟩
  have hdiam := h.diam x
  obtain ⟨hS1, hF2, -⟩ := defect_two_cases h.conn h.cubic x m hdiam h.card
  obtain ⟨-, hF⟩ := top_identity h.conn h.cubic x m hdiam (by rw [h.card]; linarith)
  obtain ⟨-, hside⟩ := tree_of_defect_le_four h.conn h.cubic x (m + 3) hdiam
    (by rw [h.card]; linarith)
  have hSj : S (G := G) x j = 0 := by
    rcases (show j ≤ m ∨ j = m + 1 by omega) with hj' | rfl
    · unfold S
      refine sum_eq_zero fun w hw => ?_
      rw [mem_layer] at hw
      rw [hside w (by omega)]; rfl
    · exact hS1
  have hFj := hF j hj1 (by omega)
  have hFj1 : F (G := G) x (j + 1) = 0 := by
    rcases (show j + 1 ≤ m + 1 ∨ j + 1 = m + 2 by omega) with hj' | hj'
    · exact hF (j + 1) (by omega) hj'
    · rw [hj']; exact hF2
  unfold g; rw [hFj, hSj, hFj1]; ring

/-- **Girth.** Walks of length at most `D - 1` from `x` with the same end are equal. -/
theorem unique (x : V) {l₁ l₂ : List V} (h₁ : l₁ ∈ nbwLE G x (D - 1)) (h₂ : l₂ ∈ nbwLE G x (D - 1))
    (he : l₁.headD x = l₂.headD x) : l₁ = l₂ :=
  eq_of_headD_eq h.conn h.cubic x (D - 1) (fun j hj1 hj => h.g_eq_zero x hj1 (by omega)) h₁ h₂ he

/-- With two repeats `w₁ ≠ w₂`, no other vertex is a repeat. -/
theorem mult_le_one_of_two_repeats (x : V) {w₁ w₂ w : V} (hw₁ : 2 ≤ mult (G := G) x D w₁)
    (hw₂ : 2 ≤ mult (G := G) x D w₂) (h12 : w₁ ≠ w₂) (h1 : w ≠ w₁) (h2 : w ≠ w₂) :
    mult (G := G) x D w ≤ 1 := by
  have hb := h.budget x {w₁, w₂, w}
  rw [sum_insert (by simp [h12, Ne.symm h1]), sum_insert (by simp [Ne.symm h2]), sum_singleton] at hb
  have : (2 : ℤ) ≤ mult (G := G) x D w₁ := by exact_mod_cast hw₁
  have : (2 : ℤ) ≤ mult (G := G) x D w₂ := by exact_mod_cast hw₂
  have : (mult (G := G) x D w : ℤ) ≤ 1 := by linarith
  exact_mod_cast this

/-- With two repeats `w₁ ≠ w₂`, each has exactly two walks. -/
theorem mult_le_two_of_two_repeats (x : V) {w₁ w₂ : V} (hw₁ : 2 ≤ mult (G := G) x D w₁)
    (hw₂ : 2 ≤ mult (G := G) x D w₂) (h12 : w₁ ≠ w₂) : mult (G := G) x D w₁ ≤ 2 := by
  have hb := h.budget x {w₁, w₂}
  rw [sum_pair h12] at hb
  have : (2 : ℤ) ≤ mult (G := G) x D w₂ := by exact_mod_cast hw₂
  have : (mult (G := G) x D w₁ : ℤ) ≤ 2 := by linarith
  exact_mod_cast this

/-- The budget is used up exactly: `∑_w (mult w - 1) = 2`. -/
theorem budget_eq (x : V) : ∑ w, ((mult (G := G) x D w : ℤ) - 1) = 2 := by
  have hT : (#(nbwLE G x D) : ℤ) = 3 * 2 ^ D - 2 := by
    rw [card_nbwLE h.cubic]
    have : 2 ≤ 3 * 2 ^ D := by have := Nat.one_le_two_pow (n := D); omega
    push_cast [this]; ring
  have hfib : (#(nbwLE G x D) : ℤ) = ∑ w : V, (mult (G := G) x D w : ℤ) := by
    rw [card_eq_sum_card_fiberwise (f := fun l => l.headD x) (t := univ) (fun _ _ => mem_univ _)]
    push_cast; rfl
  rw [sum_sub_distrib, ← hfib, hT, sum_const, card_univ, nsmul_eq_mul, mul_one, h.card]
  ring

/-- Two different walks of length at most `D` to the same vertex leave `x` in different
directions. -/
theorem firstStep_ne (x : V) {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (hj₁ : j₁ ≤ D) (hj₂ : j₂ ≤ D) (he : l₁.headD x = l₂.headD x)
    (hne : l₁ ≠ l₂) : firstStep l₁ ≠ firstStep l₂ := by
  intro hf
  rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
  · exact hne (by rw [mem_nbw_zero.mp h₁, mem_nbw_zero.mp h₂])
  · obtain ⟨s, hs, hadj⟩ := firstStep_adj h₂
    rw [mem_nbw_zero.mp h₁, hs] at hf
    simp [firstStep] at hf
    exact hadj.ne hf
  · obtain ⟨s, hs, hadj⟩ := firstStep_adj h₁
    rw [mem_nbw_zero.mp h₂, hs] at hf
    simp [firstStep] at hf
    exact hadj.ne hf.symm
  · obtain ⟨s₁, hs₁, hd₁, hhd₁⟩ := dropLast_mem_nbw h₁
    obtain ⟨s₂, hs₂, hd₂, hhd₂⟩ := dropLast_mem_nbw h₂
    rw [hs₁, hs₂, Option.some.injEq] at hf
    subst hf
    have := h.unique s₁ (mem_nbwLE hd₁ (by omega)) (mem_nbwLE hd₂ (by omega))
      (by rw [hhd₁, hhd₂, he])
    exact hne (eq_of_dropLast_eq h₁ h₂ this)

/-- Two different walks of length at most `D` to the same vertex arrive from different
vertices. -/
theorem pred_ne (x : V) {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (hj₁ : j₁ ≤ D) (hj₂ : j₂ ≤ D) (he : l₁.headD x = l₂.headD x)
    (hne : l₁ ≠ l₂) : l₁.tail.head? ≠ l₂.tail.head? := by
  intro hp
  rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
  · exact hne (by rw [mem_nbw_zero.mp h₁, mem_nbw_zero.mp h₂])
  · obtain ⟨s, hs, -⟩ := adj_second_of_mem_nbw h₂
    rw [mem_nbw_zero.mp h₁] at hp; rw [hs] at hp; simp at hp
  · obtain ⟨s, hs, -⟩ := adj_second_of_mem_nbw h₁
    rw [mem_nbw_zero.mp h₂] at hp; rw [hs] at hp; simp at hp
  · obtain ⟨u₁, l₁', rfl, hl₁, -, -⟩ := mem_nbw_succ.mp h₁
    obtain ⟨u₂, l₂', rfl, hl₂, -, -⟩ := mem_nbw_succ.mp h₂
    simp only [List.headD_cons] at he
    subst he
    simp only [List.tail_cons] at hp
    have hh : l₁'.headD x = l₂'.headD x := by
      rcases l₁' with _ | ⟨a, r⟩
      · exact absurd rfl (ne_nil_of_mem_nbw hl₁)
      · rcases l₂' with _ | ⟨b, r'⟩
        · exact absurd rfl (ne_nil_of_mem_nbw hl₂)
        · simpa using hp
    have := h.unique x (mem_nbwLE hl₁ (by omega)) (mem_nbwLE hl₂ (by omega)) hh
    exact hne (by rw [this])

/-- Positions up to `D - 1` along a walk are distances. -/
theorem dist_pos (x : V) {j k : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hk : k ≤ j) (hkD : k + 1 ≤ D) :
    G.dist x (pos x l k) = k := by
  obtain ⟨hp, hph⟩ := prefix_mem_nbw hl hk
  obtain ⟨q, hq, hqh, -⟩ := exists_nbw_of_dist h.conn x (G.dist x (pos x l k)) _ rfl
  have hd := dist_head_le h.conn hp
  rw [hph] at hd
  have := h.unique x (mem_nbwLE hp (by omega)) (mem_nbwLE hq (by omega)) (by rw [hph, hqh])
  have e1 := length_of_mem_nbw hp
  have e2 := length_of_mem_nbw hq
  rw [this] at e1
  omega

/-- There is no closed walk of length between `1` and `D`. -/
theorem no_closed (x : V) {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hj1 : 1 ≤ j) (hjD : j ≤ D)
    (hx : l.headD x = x) : False := by
  have hadj := adj_pos hl (show j - 1 < j by omega)
  rw [show j - 1 + 1 = j by omega, pos_length hl, hx] at hadj
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
  · rw [pos_zero hl] at hadj; exact hadj.ne rfl
  · obtain ⟨u, l', rfl, hl', -, hnb⟩ := mem_nbw_succ.mp hl
    obtain ⟨a, l'', rfl, hl'', -, -⟩ := mem_nbw_succ.mp hl'
    rw [mem_nbw_zero.mp hl''] at hnb
    simp only [List.headD_cons] at hx
    simp [hx] at hnb
  · have hd := h.dist_pos x hl (show j - 1 ≤ j by omega) (by omega)
    rw [dist_eq_one_iff_adj.mpr hadj.symm] at hd
    omega

/-- Positions along a walk of length at most `D` are distinct. -/
theorem pos_inj (x : V) {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hjD : j ≤ D) {a b : ℕ}
    (ha : a ≤ j) (hb : b ≤ j) (he : pos x l a = pos x l b) : a = b := by
  wlog hab : a < b generalizing a b
  · rcases Nat.lt_or_ge b a with h' | h'
    · exact (this hb ha he.symm h').symm
    · omega
  rcases Nat.lt_or_ge b D with hbD | hbD
  · have := h.dist_pos x hl ha (by omega)
    rw [he, h.dist_pos x hl hb (by omega)] at this
    exact this.symm
  · -- `b = j = D`: two prefixes end at the same vertex
    have hbj : b = j := by omega
    subst hbj
    obtain ⟨hpa, hpah⟩ := prefix_mem_nbw hl ha
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · rw [pos_zero hl, pos_length hl] at he
      exact (h.no_closed x hl (by omega) hjD he.symm).elim
    · have hne : l.drop (b - a) ≠ l := by
        intro heq
        have := length_of_mem_nbw hpa
        rw [heq, length_of_mem_nbw hl] at this
        omega
      have hfs := h.firstStep_ne x hpa hl (by omega) hjD (by rw [hpah, he, pos_length hl]) hne
      exact (hfs (firstStep_prefix hl ha1 ha)).elim

/-- The two walks of a repeat have length at least `1` and total length at least `2D - 1`. -/
theorem repeat_lengths (x : V) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (hL₁ : L₁ ≤ D) (hL₂ : L₂ ≤ D) (he : W₁.headD x = W₂.headD x)
    (hne : W₁ ≠ W₂) : 1 ≤ L₁ ∧ 1 ≤ L₂ ∧ 2 * D - 1 ≤ L₁ + L₂ := by
  have one_le : ∀ {L L' : ℕ} {U U' : List V}, U ∈ nbw G x L → U' ∈ nbw G x L' → L' ≤ D →
      U.headD x = U'.headD x → U ≠ U' → 1 ≤ L := by
    intro L L' U U' hU hU' hL' heU hneU
    by_contra h0
    have : L = 0 := by omega
    subst this
    rw [mem_nbw_zero.mp hU] at heU hneU
    rcases Nat.eq_zero_or_pos L' with rfl | hL'1
    · exact hneU (mem_nbw_zero.mp hU').symm
    · exact h.no_closed x hU' hL'1 hL' (by simpa using heU.symm)
  have hl1 := one_le h₁ h₂ hL₂ he hne
  have hl2 := one_le h₂ h₁ hL₁ he.symm (Ne.symm hne)
  refine ⟨hl1, hl2, ?_⟩
  by_contra hlt
  push Not at hlt
  have hjunc := h.pred_ne x h₁ h₂ hL₁ hL₂ he hne
  have hfirst := h.firstStep_ne x h₁ h₂ hL₁ hL₂ he hne
  rcases le_total L₂ L₁ with hle | hle
  · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, -, -, hUne⟩ :=
      rebalance (R := D - 1) h₁ h₂ he hjunc hfirst (by omega) hle hl2
    exact hUne (h.unique x hU₁ hU₂ hUe)
  · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, -, -, hUne⟩ :=
      rebalance (R := D - 1) h₂ h₁ he.symm (Ne.symm hjunc) (Ne.symm hfirst) (by omega) hle hl1
    exact hUne (h.unique x hU₁ hU₂ hUe)

/-- Two walks of a repeat do not meet before their common end. -/
theorem repeat_cross (x : V) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (hL₁ : L₁ ≤ D) (hL₂ : L₂ ≤ D) (he : W₁.headD x = W₂.headD x)
    (hne : W₁ ≠ W₂) {a b : ℕ} (ha : a ≤ L₁) (hb1 : 1 ≤ b) (hb : b + 1 ≤ L₂) :
    pos x W₁ a ≠ pos x W₂ b := by
  intro heq
  rcases Nat.lt_or_ge a D with haD | haD
  · have da := h.dist_pos x h₁ ha (by omega)
    have db := h.dist_pos x h₂ (show b ≤ L₂ by omega) (by omega)
    rw [heq, db] at da
    rw [← da] at ha heq
    obtain ⟨p₁, hp₁⟩ := prefix_mem_nbw h₁ ha
    obtain ⟨p₂, hp₂⟩ := prefix_mem_nbw h₂ (show b ≤ L₂ by omega)
    have := h.unique x (mem_nbwLE p₁ (by omega)) (mem_nbwLE p₂ (by omega)) (by rw [hp₁, hp₂, heq])
    have hf := congrArg firstStep this
    rw [firstStep_prefix h₁ hb1 ha, firstStep_prefix h₂ hb1 (by omega)] at hf
    exact h.firstStep_ne x h₁ h₂ hL₁ hL₂ he hne hf
  · have haL : a = L₁ := by omega
    rw [haL, pos_length h₁, he, ← pos_length h₂] at heq
    have := h.pos_inj x h₂ hL₂ le_rfl (show b ≤ L₂ by omega) heq
    omega

/-- **Repeat ⇒ cycle.** The two walks of a repeat at `x` form a cycle of length `L₁ + L₂`
through `x`: `c k` is `k` steps along `W₁`, and `c (-k)` is `k` steps along `W₂`. -/
theorem cycle_of_repeat (x : V) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (hL₁ : L₁ ≤ D) (hL₂ : L₂ ≤ D) (he : W₁.headD x = W₂.headD x)
    (hne : W₁ ≠ W₂) (N : ℕ) (hN : L₁ + L₂ = N) :
    ∃ c : ZMod N → V, IsCycleMap G N c ∧
      (∀ k, k ≤ L₁ → c k = pos x W₁ k) ∧ (∀ k, k ≤ L₂ → c (-(k : ZMod N)) = pos x W₂ k) := by
  subst hN
  obtain ⟨hl1, hl2, hsum⟩ := h.repeat_lengths x h₁ h₂ hL₁ hL₂ he hne
  have hD := h.four_le
  set n := L₁ + L₂ with hn
  have : NeZero n := ⟨by omega⟩
  have hheads : pos x W₁ L₁ = pos x W₂ L₂ := by rw [pos_length h₁, pos_length h₂, he]
  have hx : pos x W₁ 0 = pos x W₂ 0 := by rw [pos_zero h₁, pos_zero h₂]
  let c : ZMod n → V := fun i => if i.val ≤ L₁ then pos x W₁ i.val else pos x W₂ (n - i.val)
  have hc_lo : ∀ v, v ≤ L₁ → c (v : ZMod n) = pos x W₁ v := by
    intro v hv
    simp only [c, ZMod.val_natCast_of_lt (show v < n by omega), if_pos hv]
  have hc_hi : ∀ v, L₁ < v → v < n → c (v : ZMod n) = pos x W₂ (n - v) := by
    intro v hv1 hv2
    simp only [c, ZMod.val_natCast_of_lt hv2, if_neg (show ¬ v ≤ L₁ by omega)]
  have hcast : ∀ i : ZMod n, i = (i.val : ZMod n) := fun i => (ZMod.natCast_zmod_val i).symm
  refine ⟨c, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- adjacency
    intro i
    obtain ⟨v, hv, rfl⟩ : ∃ v, v < n ∧ i = (v : ZMod n) := ⟨i.val, ZMod.val_lt i, hcast i⟩
    rcases Nat.lt_or_ge v L₁ with h1 | h1
    · rw [show ((v : ZMod n) + 1) = ((v + 1 : ℕ) : ZMod n) by push_cast; ring,
        hc_lo v h1.le, hc_lo (v + 1) h1]
      exact adj_pos h₁ h1
    · rcases Nat.lt_or_ge (v + 1) n with h2 | h2
      · rw [show ((v : ZMod n) + 1) = ((v + 1 : ℕ) : ZMod n) by push_cast; ring,
          hc_hi (v + 1) (by omega) h2]
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · subst h3
          rw [hc_lo _ le_rfl, hheads, show n - (L₁ + 1) = L₂ - 1 by omega]
          have := adj_pos h₂ (show L₂ - 1 < L₂ by omega)
          rw [show L₂ - 1 + 1 = L₂ by omega] at this
          exact this.symm
        · rw [hc_hi v h3 hv]
          have := adj_pos h₂ (show n - (v + 1) < L₂ by omega)
          rw [show n - (v + 1) + 1 = n - v by omega] at this
          exact this.symm
      · have hvn : v = n - 1 := by omega
        rw [show ((v : ZMod n) + 1) = ((0 : ℕ) : ZMod n) by
          rw [hvn, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, Nat.cast_zero]; ring]
        rw [hc_lo 0 (by omega), hx, hc_hi v (by omega) hv, show n - v = 1 by omega]
        exact (adj_pos h₂ (show 0 < L₂ by omega)).symm
  · -- injectivity
    intro i i' heq
    apply ZMod.val_injective
    have hv := ZMod.val_lt i
    have hv' := ZMod.val_lt i'
    rw [hcast i, hcast i'] at heq
    rcases Nat.lt_or_ge L₁ i.val with a1 | a1 <;> rcases Nat.lt_or_ge L₁ i'.val with a2 | a2
    · rw [hc_hi _ a1 hv, hc_hi _ a2 hv'] at heq
      have := h.pos_inj x h₂ hL₂ (show n - i.val ≤ L₂ by omega) (show n - i'.val ≤ L₂ by omega) heq
      omega
    · rw [hc_hi _ a1 hv, hc_lo _ a2] at heq
      exact absurd heq.symm (h.repeat_cross x h₁ h₂ hL₁ hL₂ he hne a2 (by omega) (by omega))
    · rw [hc_lo _ a1, hc_hi _ a2 hv'] at heq
      exact absurd heq (h.repeat_cross x h₁ h₂ hL₁ hL₂ he hne a1 (by omega) (by omega))
    · rw [hc_lo _ a1, hc_lo _ a2] at heq
      exact h.pos_inj x h₁ hL₁ a1 a2 heq
  · exact hc_lo
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.cast_zero, neg_zero]
      rw [show (0 : ZMod n) = ((0 : ℕ) : ZMod n) by simp, hc_lo 0 (by omega), hx]
    · have hneg : -(k : ZMod n) = ((n - k : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hneg]
      rcases Nat.eq_or_lt_of_le hk with hk2 | hk2
      · rw [hk2, show n - L₂ = L₁ by omega, hc_lo _ le_rfl, hheads]
      · rw [hc_hi _ (by omega) (by omega), show n - (n - k) = k by omega]

/-- A vertex has no neighbours besides three known distinct ones. -/
theorem eq_of_adj_of_three {v a b c w : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hw : G.Adj v w) : w = a ∨ w = b ∨ w = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simpa
  have hcard : #(G.neighborFinset v) ≤ #({a, b, c} : Finset V) := by
    rw [card_neighborFinset_eq_degree, h.cubic v, card_insert_of_notMem (by simp [hab, hac]),
      card_pair hbc]
  have := eq_of_subset_of_card_le hsub hcard
  have hw' : w ∈ G.neighborFinset v := by simpa
  rw [← this] at hw'
  simpa using hw'

end Def2

end LeapsInBounds.Proofs.CubicDefectTwo
