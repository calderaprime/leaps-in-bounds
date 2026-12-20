module

public import LeapsInBounds.Proofs.CubicIntersection
import Mathlib.Tactic

/-!
# Meeting walks give pairs

With girth at least `2D - 1` (`Gir G D`): there is no closed non-backtracking walk of length
`1, …, 2D - 2` (`no_closed_long`), and two walks from `x` with different first steps and a common
end, of total length at most `2D`, give a pair at `x` (two walks of length at most `D` with a
common end) leaving `x` in the same two directions (`pair_of_meet`). This is how "the vertex `x`
would lie on a further short cycle" is used: combined with `sat2222`/`sat322`, the two
directions must be those of a known pair.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicGirth.Gir

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.CubicDefectFour

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A non-backtracking walk does not turn back: the vertices before and after a position differ. -/
lemma pos_pred_ne_succ {x : V} {j i : ℕ} {l : List V} (hl : l ∈ nbw G x j) (hi : 1 ≤ i)
    (hij : i + 1 ≤ j) : pos x l (i - 1) ≠ pos x l (i + 1) := by
  obtain ⟨hp, ep⟩ := prefix_mem_nbw hl hij
  obtain ⟨u, l', hpl, hl', -, hnb⟩ := mem_nbw_succ.mp hp
  have hu : u = pos x l (i + 1) := by rw [← ep, hpl]; rfl
  have hl'1 : l' ∈ nbw G x (i - 1 + 1) := by rwa [show i - 1 + 1 = i by omega]
  have pl' := pred_end hl'1
  have htail : (l.drop (j - (i + 1))).tail = l.drop (j - i) := by
    rw [List.tail_drop]; congr 1; omega
  rw [hpl, List.tail_cons] at htail
  rw [htail] at pl' hl'1
  rw [pos_prefix hl (show i ≤ j by omega) (show i - 1 ≤ i by omega)] at pl'
  rw [htail] at hnb
  intro e
  apply hnb
  rw [pl', hu, e]

variable {D : ℕ} (h : Gir G D)
include h

/-- No closed non-backtracking walk of length `1, …, 2D - 2`. -/
theorem no_closed_long (x : V) {m : ℕ} {C : List V} (hC : C ∈ nbw G x m) (hm1 : 1 ≤ m)
    (hm : m ≤ 2 * D - 2) (hx : C.headD x = x) : False := by
  have hD := h.four_le
  rcases Nat.lt_or_ge D m with hlt | hle
  swap
  · exact h.no_closed x hC hm1 hle hx
  -- split at `D - 1`
  obtain ⟨hP, eP⟩ := prefix_mem_nbw hC (show D - 1 ≤ m by omega)
  obtain ⟨hCr, -⟩ := reverse_mem_nbw hC
  rw [hx] at hCr
  obtain ⟨hR, eR⟩ := prefix_mem_nbw hCr (show m - (D - 1) ≤ m by omega)
  have eR' : (C.reverse.drop (m - (m - (D - 1)))).headD x = pos x C (D - 1) := by
    rw [eR]
    have := pos_reverse hC (show m - (D - 1) ≤ m by omega)
    rw [hx, show m - (m - (D - 1)) = D - 1 by omega] at this
    exact this
  have := h.unique x (mem_nbwLE hP le_rfl) (mem_nbwLE hR (by omega)) (by rw [eP, eR'])
  have hlen := congrArg List.length this
  rw [length_of_mem_nbw hP, length_of_mem_nbw hR] at hlen
  have hm2 : m = 2 * (D - 1) := by omega
  -- the two halves agree, so the walk turns back at position `D - 1`
  have e1 : pos x (C.drop (m - (D - 1))) (D - 2) = pos x (C.reverse.drop (m - (m - (D - 1)))) (D - 2) := by
    rw [this]
  rw [pos_prefix hC (by omega) (by omega), pos_prefix hCr (by omega) (by omega)] at e1
  have := pos_reverse hC (show D - 2 ≤ m by omega)
  rw [hx] at this
  rw [this, show m - (D - 2) = D - 1 + 1 by omega] at e1
  exact pos_pred_ne_succ hC (show 1 ≤ D - 1 by omega) (by omega)
    (by rw [show D - 1 - 1 = D - 2 by omega]; exact e1)

/-- **Meeting walks give a pair.** Two walks from `x` of lengths `L₁, L₂ ≥ 1` with a common end
and different first steps, `L₁ + L₂ ≤ 2D`, give two walks of length at most `D` with a common end
leaving `x` along the same first steps. -/
theorem pair_of_meet (x : V) : ∀ (n L₁ L₂ : ℕ) (W₁ W₂ : List V), L₁ + L₂ ≤ n →
    W₁ ∈ nbw G x L₁ → W₂ ∈ nbw G x L₂ → 1 ≤ L₁ → 1 ≤ L₂ → L₁ + L₂ ≤ 2 * D →
    W₁.headD x = W₂.headD x → firstStep W₁ ≠ firstStep W₂ →
    ∃ U₁ U₂, U₁ ∈ nbwLE G x D ∧ U₂ ∈ nbwLE G x D ∧ U₁.headD x = U₂.headD x ∧
      firstStep U₁ = firstStep W₁ ∧ firstStep U₂ = firstStep W₂ := by
  intro n
  induction n with
  | zero => intro L₁ L₂ W₁ W₂ hn _ _ h1 _ _ _ _; omega
  | succ n ih =>
    intro L₁ L₂ W₁ W₂ hn h₁ h₂ h1 h2 hsum he hf
    by_cases hp : W₁.tail.head? = W₂.tail.head?
    · -- the walks arrive from the same vertex: drop the last step of both
      obtain ⟨u₁, W₁', rfl, hW₁', -, -⟩ := mem_nbw_succ.mp (show W₁ ∈ nbw G x (L₁ - 1 + 1) by
        rwa [show L₁ - 1 + 1 = L₁ by omega])
      obtain ⟨u₂, W₂', rfl, hW₂', -, -⟩ := mem_nbw_succ.mp (show W₂ ∈ nbw G x (L₂ - 1 + 1) by
        rwa [show L₂ - 1 + 1 = L₂ by omega])
      simp only [List.tail_cons] at hp
      have he' : W₁'.headD x = W₂'.headD x := by
        rw [head?_of_mem_nbw hW₁', head?_of_mem_nbw hW₂'] at hp
        exact Option.some.inj hp
      simp only [List.headD_cons] at he
      subst he
      rcases Nat.eq_or_lt_of_le h1 with e1 | e1 <;> rcases Nat.eq_or_lt_of_le h2 with e2 | e2
      · -- both of length `1`
        rw [← e1, show 1 - 1 = 0 by rfl, mem_nbw_zero] at hW₁'
        rw [← e2, show 1 - 1 = 0 by rfl, mem_nbw_zero] at hW₂'
        exact absurd (by rw [hW₁', hW₂']) hf
      · rw [← e1, show 1 - 1 = 0 by rfl, mem_nbw_zero] at hW₁'
        rw [hW₁'] at he'
        exact (h.no_closed_long x hW₂' (by omega) (by omega) he'.symm).elim
      · rw [← e2, show 1 - 1 = 0 by rfl, mem_nbw_zero] at hW₂'
        rw [hW₂'] at he'
        exact (h.no_closed_long x hW₁' (by omega) (by omega) he').elim
      · rw [firstStep_cons hW₁' (by omega), firstStep_cons hW₂' (by omega)] at hf ⊢
        exact ih _ _ W₁' W₂' (by omega) hW₁' hW₂' (by omega) (by omega) (by omega) he' hf
    · -- different predecessors: rebalance
      rcases le_total L₂ L₁ with hle | hle
      · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, fU₁, fU₂, -⟩ :=
          rebalance (R := D) h₁ h₂ he hp hf (by omega) hle h2
        exact ⟨U₁, U₂, hU₁, hU₂, hUe, fU₁, fU₂⟩
      · obtain ⟨U₂, U₁, hU₂, hU₁, hUe, fU₂, fU₁, -⟩ :=
          rebalance (R := D) h₂ h₁ he.symm (Ne.symm hp) (Ne.symm hf) (by omega) hle h1
        exact ⟨U₁, U₂, hU₁, hU₂, hUe.symm, fU₁, fU₂⟩

/-- Two walks from `x` with a common end arriving from different vertices have total length at
least `2D - 1`. -/
theorem meet_lengths (x : V) {L₁ L₂ : ℕ} {W₁ W₂ : List V} (h₁ : W₁ ∈ nbw G x L₁)
    (h₂ : W₂ ∈ nbw G x L₂) (he : W₁.headD x = W₂.headD x) (hp : W₁.tail.head? ≠ W₂.tail.head?)
    (h1 : 1 ≤ L₁ + L₂) : 2 * D - 1 ≤ L₁ + L₂ := by
  obtain ⟨hr, er⟩ := reverse_mem_nbw h₂
  rw [← he] at hr er
  obtain ⟨hC, eC, -⟩ := append_mem_nbw h₁ hr (by
    intro t ht
    rw [getLast?_dropLast_reverse] at ht
    intro e; exact hp (by rw [← e, Option.mem_def.mp ht]))
  rw [er] at eC
  by_contra hlt
  exact h.no_closed_long x hC h1 (by omega) eC

/-- **Meeting walks give a pair**, keeping track of positions: the new walks agree with the old
ones on their first `k₁`, `k₂` positions (up to `D`), where `k₁ + k₂ ≥ 2D - 1`. -/
theorem pair_of_meet' (x : V) : ∀ (n L₁ L₂ : ℕ) (W₁ W₂ : List V), L₁ + L₂ ≤ n →
    W₁ ∈ nbw G x L₁ → W₂ ∈ nbw G x L₂ → 1 ≤ L₁ → 1 ≤ L₂ → L₁ + L₂ ≤ 2 * D →
    W₁.headD x = W₂.headD x → firstStep W₁ ≠ firstStep W₂ →
    ∃ U₁ U₂ k₁ k₂, U₁ ∈ nbwLE G x D ∧ U₂ ∈ nbwLE G x D ∧ U₁.headD x = U₂.headD x ∧
      firstStep U₁ = firstStep W₁ ∧ firstStep U₂ = firstStep W₂ ∧ k₁ ≤ L₁ ∧ k₂ ≤ L₂ ∧
      2 * D - 1 ≤ k₁ + k₂ ∧ (∀ i, i ≤ k₁ → i ≤ D → pos x U₁ i = pos x W₁ i) ∧
      (∀ i, i ≤ k₂ → i ≤ D → pos x U₂ i = pos x W₂ i) := by
  intro n
  induction n with
  | zero => intro L₁ L₂ W₁ W₂ hn _ _ h1 _ _ _ _; omega
  | succ n ih =>
    intro L₁ L₂ W₁ W₂ hn h₁ h₂ h1 h2 hsum he hf
    by_cases hp : W₁.tail.head? = W₂.tail.head?
    · -- the walks arrive from the same vertex: drop the last step of both
      have h₁' : W₁ ∈ nbw G x (L₁ - 1 + 1) := by rwa [show L₁ - 1 + 1 = L₁ by omega]
      have h₂' : W₂ ∈ nbw G x (L₂ - 1 + 1) := by rwa [show L₂ - 1 + 1 = L₂ by omega]
      obtain ⟨P₁, hP₁, eP₁, hd₁⟩ : ∃ P₁, P₁ ∈ nbw G x (L₁ - 1) ∧ P₁.headD x = pos x W₁ (L₁ - 1) ∧
          P₁ = W₁.drop (L₁ - (L₁ - 1)) :=
        ⟨_, (prefix_mem_nbw h₁ (show L₁ - 1 ≤ L₁ by omega)).1,
          (prefix_mem_nbw h₁ (show L₁ - 1 ≤ L₁ by omega)).2, rfl⟩
      obtain ⟨P₂, hP₂, eP₂, hd₂⟩ : ∃ P₂, P₂ ∈ nbw G x (L₂ - 1) ∧ P₂.headD x = pos x W₂ (L₂ - 1) ∧
          P₂ = W₂.drop (L₂ - (L₂ - 1)) :=
        ⟨_, (prefix_mem_nbw h₂ (show L₂ - 1 ≤ L₂ by omega)).1,
          (prefix_mem_nbw h₂ (show L₂ - 1 ≤ L₂ by omega)).2, rfl⟩
      have he' : P₁.headD x = P₂.headD x := by
        rw [eP₁, eP₂, ← Option.some.injEq, ← pred_end h₁', ← pred_end h₂', hp]
      rcases Nat.eq_or_lt_of_le h1 with e1 | e1 <;> rcases Nat.eq_or_lt_of_le h2 with e2 | e2
      · exfalso
        apply hf
        have l1 := length_of_mem_nbw h₁
        have l2 := length_of_mem_nbw h₂
        rw [← e1] at l1; rw [← e2] at l2
        have g1 := getLast?_of_mem_nbw h₁
        have g2 := getLast?_of_mem_nbw h₂
        rcases W₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp at l1
        rcases W₂ with _ | ⟨a', _ | ⟨b', _ | ⟨c', r'⟩⟩⟩ <;> simp at l2
        simp only [List.headD_cons] at he
        simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hp
        simp [firstStep, he]
      · exfalso
        have : P₁ = [x] := mem_nbw_zero.mp (by rwa [show L₁ - 1 = 0 by omega] at hP₁)
        rw [this] at he'
        exact h.no_closed_long x hP₂ (by omega) (by omega) he'.symm
      · exfalso
        have : P₂ = [x] := mem_nbw_zero.mp (by rwa [show L₂ - 1 = 0 by omega] at hP₂)
        rw [this] at he'
        exact h.no_closed_long x hP₁ (by omega) (by omega) he'
      · have f₁ := firstStep_prefix h₁ (show 1 ≤ L₁ - 1 by omega) (show L₁ - 1 ≤ L₁ by omega)
        have f₂ := firstStep_prefix h₂ (show 1 ≤ L₂ - 1 by omega) (show L₂ - 1 ≤ L₂ by omega)
        obtain ⟨U₁, U₂, k₁, k₂, hU₁, hU₂, hUe, fU₁, fU₂, hk₁, hk₂, hk, a₁, a₂⟩ :=
          ih _ _ _ _ (by omega) hP₁ hP₂ (by omega) (by omega) (by omega) he'
            (by rw [hd₁, hd₂, f₁, f₂]; exact hf)
        refine ⟨U₁, U₂, k₁, k₂, hU₁, hU₂, hUe, by rw [fU₁, hd₁, f₁], by rw [fU₂, hd₂, f₂], by omega,
          by omega, hk, fun i hi hiD => ?_, fun i hi hiD => ?_⟩
        · rw [a₁ i hi hiD, hd₁, pos_prefix h₁ (by omega) (by omega)]
        · rw [a₂ i hi hiD, hd₂, pos_prefix h₂ (by omega) (by omega)]
    · -- different predecessors: rebalance
      have hk := h.meet_lengths x h₁ h₂ he hp (by omega)
      rcases le_total L₂ L₁ with hle | hle
      · obtain ⟨U₁, U₂, hU₁, hU₂, hUe, fU₁, fU₂, -, a₁, a₂⟩ :=
          rebalance' (R := D) h₁ h₂ he hp hf (by omega) hle h2
        exact ⟨U₁, U₂, L₁, L₂, hU₁, hU₂, hUe, fU₁, fU₂, le_rfl, le_rfl, hk,
          fun i hi hiD => a₁ i hi hiD, fun i hi _ => a₂ i hi⟩
      · obtain ⟨U₂, U₁, hU₂, hU₁, hUe, fU₂, fU₁, -, a₂, a₁⟩ :=
          rebalance' (R := D) h₂ h₁ he.symm (Ne.symm hp) (Ne.symm hf) (by omega) hle h1
        exact ⟨U₁, U₂, L₁, L₂, hU₁, hU₂, hUe.symm, fU₁, fU₂, le_rfl, le_rfl, hk,
          fun i hi _ => a₁ i hi, fun i hi hiD => a₂ i hi hiD⟩

end LeapsInBounds.Proofs.CubicGirth.Gir
