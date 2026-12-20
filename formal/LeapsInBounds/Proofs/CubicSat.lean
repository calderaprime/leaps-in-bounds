module

public import LeapsInBounds.Proofs.CubicDefectFour
import Mathlib.Tactic

/-!
# Saturation tools for defect 4

With girth at least `2D - 1` (`Def4.gir`), every vertex has exactly `4` repeats. When the repeats
of `x` are known (as walks), every pair of different walks from `x` with a common end is one of
the known pairs (`sat2222`, `sat322`). Also: small list facts about reversed walks, and the
absence of triangles and quadrilaterals.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Walk facts -/

/-- The first step of a reversed walk is the vertex before the end. -/
lemma firstStep_reverse {l : List V} (hl : 2 ≤ l.length) : firstStep l.reverse = l.tail.head? := by
  unfold firstStep
  rw [List.length_reverse, List.getElem?_reverse (by omega),
    show l.length - 1 - (l.length - 2) = 1 by omega]
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp_all

/-- Positions along a reversed walk. -/
lemma pos_reverse {x : V} {j k : ℕ} {l : List V} (h : l ∈ nbw G x j) (hk : k ≤ j) :
    pos (l.headD x) l.reverse k = pos x l (j - k) := by
  have hlen := length_of_mem_nbw h
  unfold pos
  rw [List.length_reverse, hlen, headD_drop_eq _ _ _ (by rw [List.length_reverse]; omega),
    headD_drop_eq _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  congr 1; omega

/-- A walk does not turn back at its start: its second step is not the start. -/
lemma firstStep_dropLast_ne {x : V} {j : ℕ} {l : List V} (h : l ∈ nbw G x (j + 2)) :
    firstStep l.dropLast ≠ some x := by
  have hlen := length_of_mem_nbw h
  obtain ⟨hr, -⟩ := reverse_mem_nbw h
  obtain ⟨u, L', hL, -, -, hnb⟩ := mem_nbw_succ.mp hr
  have hu : u = x := by
    have h1 : l.reverse.head? = some u := by rw [hL]; rfl
    rw [List.head?_reverse, getLast?_of_mem_nbw h] at h1
    exact (Option.some.inj h1).symm
  have hL' : L' = l.dropLast.reverse := by
    have := congrArg List.tail hL
    rw [List.tail_cons, List.tail_reverse] at this
    exact this.symm
  subst hu
  rw [hL'] at hnb
  have : l.dropLast = l.dropLast.reverse.reverse := (List.reverse_reverse _).symm
  rw [this, firstStep_reverse (by rw [List.length_reverse, List.length_dropLast]; omega)]
  exact fun e => hnb e.symm

/-- The one-step walk. -/
lemma step1 {a b : V} (hab : G.Adj b a) : [a, b] ∈ nbw G b 1 :=
  mem_nbw_succ.mpr ⟨a, [b], rfl, mem_nbw_zero.mpr rfl, by simpa using hab, by simp⟩

/-- Extending a walk by one step. -/
lemma step_cons {x u : V} {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hadj : G.Adj (l.headD x) u)
    (hnb : ∀ v ∈ l.tail.head?, u ≠ v) : u :: l ∈ nbw G x (j + 1) :=
  mem_nbw_succ.mpr ⟨u, l, rfl, hl, hadj, fun e => hnb u (by rw [← e]; rfl) rfl⟩

/-- The first step is unchanged by extending a walk of positive length. -/
lemma firstStep_cons {x u : V} {j : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hj : 1 ≤ j) :
    firstStep (u :: l) = firstStep l := by
  rw [show u :: l = [u] ++ l from rfl, firstStep_append (by rw [length_of_mem_nbw hl]; omega)]

end LeapsInBounds.Proofs.CubicDefectFour

namespace LeapsInBounds.Proofs.CubicGirth.Gir

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.CubicDefectFour

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} (h : Gir G D)
include h

/-- Walks of length at most `D` with the same end and the same first step are equal. -/
theorem eq_of_firstStep_eq (x : V) {j₁ j₂ : ℕ} {l₁ l₂ : List V} (h₁ : l₁ ∈ nbw G x j₁)
    (h₂ : l₂ ∈ nbw G x j₂) (hj₁ : j₁ ≤ D) (hj₂ : j₂ ≤ D) (he : l₁.headD x = l₂.headD x)
    (hf : firstStep l₁ = firstStep l₂) : l₁ = l₂ := by
  by_contra hne
  exact h.firstStep_ne x h₁ h₂ hj₁ hj₂ he hne hf

/-- No triangles. -/
theorem no_tri {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have hD := h.four_le
  have w1 := step1 hab
  have w2 : [b, c, a] ∈ nbw G a 2 :=
    step_cons (step1 hca.symm) (by simpa using hbc.symm) (by simpa using hab.ne.symm)
  have := h.unique a (mem_nbwLE (D := D - 1) w1 (by omega)) (mem_nbwLE (D := D - 1) w2 (by omega)) rfl
  simp at this

/-- No quadrilaterals. -/
theorem no_quad {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hD := h.four_le
  have w1 : [c, b, a] ∈ nbw G a 2 :=
    step_cons (step1 hab) (by simpa using hbc) (by simpa using hac.symm)
  have w2 : [c, d, a] ∈ nbw G a 2 :=
    step_cons (step1 hda.symm) (by simpa using hcd.symm) (by simpa using hac.symm)
  have := h.unique a (mem_nbwLE (D := D - 1) w1 (by omega)) (mem_nbwLE (D := D - 1) w2 (by omega)) rfl
  simp at this
  exact hbd this

end LeapsInBounds.Proofs.CubicGirth.Gir

namespace LeapsInBounds.Proofs.CubicDefectFour

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth LeapsInBounds.Proofs.CubicJorgensen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Def4

variable {D : ℕ} (h : Def4 G D)
include h

/-- If known lower bounds `m` on the multiplicities over `W` already use the whole budget, they
are exact and every other vertex is reached at most once. -/
theorem mult_exact (x : V) (W : Finset V) (m : V → ℕ) (hm : ∀ w ∈ W, m w ≤ mult (G := G) x D w)
    (hsum : ∑ w ∈ W, ((m w : ℤ) - 1) = 4) :
    (∀ w ∈ W, mult (G := G) x D w = m w) ∧ (∀ v ∉ W, mult (G := G) x D v ≤ 1) := by
  have hb := h.budget x W
  have hle : ∀ w ∈ W, ((m w : ℤ) - 1) ≤ ((mult (G := G) x D w : ℤ) - 1) := by
    intro w hw; have := hm w hw; omega
  have heq : ∑ w ∈ W, ((m w : ℤ) - 1) = ∑ w ∈ W, ((mult (G := G) x D w : ℤ) - 1) := by
    have := sum_le_sum hle; linarith
  refine ⟨fun w hw => ?_, fun v hv => ?_⟩
  · have := (sum_eq_sum_iff_of_le hle).mp heq w hw
    omega
  · have hb' := h.budget x (insert v W)
    rw [sum_insert hv] at hb'
    have := sum_le_sum hle
    omega

/-- A vertex with four known repeats `e₁, …, e₄`, each reached by two known walks: every pair of
different walks with a common end is one of these. -/
theorem sat2222 (x : V) {e₁ e₂ e₃ e₄ : V} (d12 : e₁ ≠ e₂) (d13 : e₁ ≠ e₃) (d14 : e₁ ≠ e₄)
    (d23 : e₂ ≠ e₃) (d24 : e₂ ≠ e₄) (d34 : e₃ ≠ e₄)
    {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : List V}
    (hA₁ : A₁ ∈ nbwLE G x D) (hB₁ : B₁ ∈ nbwLE G x D) (eA₁ : A₁.headD x = e₁) (eB₁ : B₁.headD x = e₁)
    (n₁ : A₁ ≠ B₁)
    (hA₂ : A₂ ∈ nbwLE G x D) (hB₂ : B₂ ∈ nbwLE G x D) (eA₂ : A₂.headD x = e₂) (eB₂ : B₂.headD x = e₂)
    (n₂ : A₂ ≠ B₂)
    (hA₃ : A₃ ∈ nbwLE G x D) (hB₃ : B₃ ∈ nbwLE G x D) (eA₃ : A₃.headD x = e₃) (eB₃ : B₃.headD x = e₃)
    (n₃ : A₃ ≠ B₃)
    (hA₄ : A₄ ∈ nbwLE G x D) (hB₄ : B₄ ∈ nbwLE G x D) (eA₄ : A₄.headD x = e₄) (eB₄ : B₄.headD x = e₄)
    (n₄ : A₄ ≠ B₄)
    {U U' : List V} (hU : U ∈ nbwLE G x D) (hU' : U' ∈ nbwLE G x D) (he : U.headD x = U'.headD x)
    (hne : U ≠ U') :
    (U.headD x = e₁ ∧ (U = A₁ ∨ U = B₁)) ∨ (U.headD x = e₂ ∧ (U = A₂ ∨ U = B₂)) ∨
      (U.headD x = e₃ ∧ (U = A₃ ∨ U = B₃)) ∨ (U.headD x = e₄ ∧ (U = A₄ ∨ U = B₄)) := by
  have m₁ := two_le_mult hA₁ hB₁ n₁ eA₁ eB₁
  have m₂ := two_le_mult hA₂ hB₂ n₂ eA₂ eB₂
  have m₃ := two_le_mult hA₃ hB₃ n₃ eA₃ eB₃
  have m₄ := two_le_mult hA₄ hB₄ n₄ eA₄ eB₄
  have nm1 : e₁ ∉ ({e₂, e₃, e₄} : Finset V) := by simp [d12, d13, d14]
  have nm2 : e₂ ∉ ({e₃, e₄} : Finset V) := by simp [d23, d24]
  have nm3 : e₃ ∉ ({e₄} : Finset V) := by simp [d34]
  obtain ⟨hex, hout⟩ := h.mult_exact x {e₁, e₂, e₃, e₄} (fun _ => 2)
    (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption)
    (by rw [sum_insert nm1, sum_insert nm2, sum_insert nm3, sum_singleton]; norm_num)
  have mw := two_le_mult hU hU' hne rfl he.symm
  set w := U.headD x
  by_cases h1 : w = e₁
  · left; refine ⟨h1, eq_or_eq_of_mult_le_two (by rw [hex w (by simp [h1])]) hA₁ hB₁ hU
      (by rw [eA₁]; exact h1.symm) (by rw [eB₁]; exact h1.symm) rfl n₁⟩
  by_cases h2 : w = e₂
  · right; left; refine ⟨h2, eq_or_eq_of_mult_le_two (by rw [hex w (by simp [h2])]) hA₂ hB₂ hU
      (by rw [eA₂]; exact h2.symm) (by rw [eB₂]; exact h2.symm) rfl n₂⟩
  by_cases h3 : w = e₃
  · right; right; left; refine ⟨h3, eq_or_eq_of_mult_le_two (by rw [hex w (by simp [h3])]) hA₃ hB₃ hU
      (by rw [eA₃]; exact h3.symm) (by rw [eB₃]; exact h3.symm) rfl n₃⟩
  by_cases h4 : w = e₄
  · right; right; right; refine ⟨h4, eq_or_eq_of_mult_le_two (by rw [hex w (by simp [h4])]) hA₄ hB₄ hU
      (by rw [eA₄]; exact h4.symm) (by rw [eB₄]; exact h4.symm) rfl n₄⟩
  have := hout w (by simp [h1, h2, h3, h4])
  omega

/-- A vertex whose repeats are `e₁` (reached three times) and `e₂, e₃` (each reached twice by
known walks): every pair of different walks with a common end ends at `e₁` or is a known pair. -/
theorem sat322 (x : V) {e₁ e₂ e₃ : V} (d12 : e₁ ≠ e₂) (d13 : e₁ ≠ e₃) (d23 : e₂ ≠ e₃)
    {A₁ B₁ C₁ A₂ B₂ A₃ B₃ : List V}
    (hA₁ : A₁ ∈ nbwLE G x D) (hB₁ : B₁ ∈ nbwLE G x D) (hC₁ : C₁ ∈ nbwLE G x D)
    (eA₁ : A₁.headD x = e₁) (eB₁ : B₁.headD x = e₁) (eC₁ : C₁.headD x = e₁)
    (nAB : A₁ ≠ B₁) (nAC : A₁ ≠ C₁) (nBC : B₁ ≠ C₁)
    (hA₂ : A₂ ∈ nbwLE G x D) (hB₂ : B₂ ∈ nbwLE G x D) (eA₂ : A₂.headD x = e₂) (eB₂ : B₂.headD x = e₂)
    (n₂ : A₂ ≠ B₂)
    (hA₃ : A₃ ∈ nbwLE G x D) (hB₃ : B₃ ∈ nbwLE G x D) (eA₃ : A₃.headD x = e₃) (eB₃ : B₃.headD x = e₃)
    (n₃ : A₃ ≠ B₃)
    {U U' : List V} (hU : U ∈ nbwLE G x D) (hU' : U' ∈ nbwLE G x D) (he : U.headD x = U'.headD x)
    (hne : U ≠ U') :
    U.headD x = e₁ ∨ (U.headD x = e₂ ∧ (U = A₂ ∨ U = B₂)) ∨ (U.headD x = e₃ ∧ (U = A₃ ∨ U = B₃)) := by
  have m₁ : 3 ≤ mult (G := G) x D e₁ := by
    unfold mult
    have hsub : ({A₁, B₁, C₁} : Finset (List V)) ⊆ (nbwLE G x D).filter fun l => l.headD x = e₁ := by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hA₁, eA₁⟩
      · exact mem_filter.mpr ⟨hB₁, eB₁⟩
      · exact mem_filter.mpr ⟨hC₁, eC₁⟩
    have := card_le_card hsub
    rwa [card_insert_of_notMem (by simp [nAB, nAC]), card_pair nBC] at this
  have m₂ := two_le_mult hA₂ hB₂ n₂ eA₂ eB₂
  have m₃ := two_le_mult hA₃ hB₃ n₃ eA₃ eB₃
  have nm1 : e₁ ∉ ({e₂, e₃} : Finset V) := by simp [d12, d13]
  have nm2 : e₂ ∉ ({e₃} : Finset V) := by simp [d23]
  obtain ⟨hex, hout⟩ := h.mult_exact x {e₁, e₂, e₃} (fun v => if v = e₁ then 3 else 2)
    (by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · simpa using m₁
      · simpa [Ne.symm d12] using m₂
      · simpa [Ne.symm d13] using m₃)
    (by rw [sum_insert nm1, sum_insert nm2, sum_singleton]; simp [Ne.symm d12, Ne.symm d13])
  have mw := two_le_mult hU hU' hne rfl he.symm
  set w := U.headD x
  by_cases h1 : w = e₁
  · left; exact h1
  by_cases h2 : w = e₂
  · right; left
    have := hex w (by simp [h2])
    simp only [h1, ite_false] at this
    exact ⟨h2, eq_or_eq_of_mult_le_two this.le hA₂ hB₂ hU (by rw [eA₂]; exact h2.symm) (by rw [eB₂]; exact h2.symm) rfl n₂⟩
  by_cases h3 : w = e₃
  · right; right
    have := hex w (by simp [h3])
    simp only [h1, ite_false] at this
    exact ⟨h3, eq_or_eq_of_mult_le_two this.le hA₃ hB₃ hU (by rw [eA₃]; exact h3.symm) (by rw [eB₃]; exact h3.symm) rfl n₃⟩
  have := hout w (by simp [h1, h2, h3])
  omega

end Def4

end LeapsInBounds.Proofs.CubicDefectFour
