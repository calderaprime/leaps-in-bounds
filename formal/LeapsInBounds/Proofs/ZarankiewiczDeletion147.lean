/-
Deletion lemma for Zarankiewicz upper bounds.
Found and proved with AI assistance (Muse, ChatGPT, Gemini, Claude).
Given UpperBound 14 4 129, deleting a lightest row and then a lightest
column gives UpperBound 15 4 147, and iterating the same generic step
gives 16/166 (improving the previous 167).
-/
import LeapsInBounds.Statements.Zarankiewicz
import LeapsInBounds.Proofs.Z14129
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset



namespace LeapsInBounds.Proofs.ZarankiewiczDeletion147

open LeapsInBounds.Zarankiewicz Finset

/-- Rectangular weight as a sum of indicators. -/
def onesR {a b : ℕ} (M : Fin a → Fin b → Bool) : ℕ :=
  ∑ i, ∑ j, (if M i j then 1 else 0)

def rowW {a b : ℕ} (M : Fin a → Fin b → Bool) (i : Fin a) : ℕ :=
  ∑ j, (if M i j then 1 else 0)

def colW {a b : ℕ} (M : Fin a → Fin b → Bool) (j : Fin b) : ℕ :=
  ∑ i, (if M i j then 1 else 0)

def HasR {a b : ℕ} (t : ℕ) (M : Fin a → Fin b → Bool) : Prop :=
  ∃ rows : Finset (Fin a), ∃ cols : Finset (Fin b),
    rows.card = t ∧ cols.card = t ∧
    ∀ r ∈ rows, ∀ c ∈ cols, M r c = true

def delRow {a b : ℕ} (M : Fin (a + 1) → Fin b → Bool) (i : Fin (a + 1)) :
    Fin a → Fin b → Bool :=
  fun x y => M (i.succAbove x) y

def delCol {a b : ℕ} (M : Fin a → Fin (b + 1) → Bool) (j : Fin (b + 1)) :
    Fin a → Fin b → Bool :=
  fun x y => M x (j.succAbove y)

theorem ones_eq_onesR {n : ℕ} (M : Fin n → Fin n → Bool) :
    ones M = onesR M := by
  unfold ones onesR
  rw [Finset.card_filter, Fintype.sum_prod_type]

theorem hasR_of_has {n t : ℕ} {M : Fin n → Fin n → Bool}
    (h : HasAllOnes t M) : HasR t M := h

theorem has_of_hasR {n t : ℕ} {M : Fin n → Fin n → Bool}
    (h : HasR t M) : HasAllOnes t M := h

/-- Deleting a row splits the weight. -/
theorem onesR_delRow {a b : ℕ} (M : Fin (a + 1) → Fin b → Bool)
    (i : Fin (a + 1)) :
    onesR M = rowW M i + onesR (delRow M i) := by
  unfold onesR rowW delRow
  rw [Fin.sum_univ_succAbove (fun x => ∑ j, (if M x j then 1 else 0)) i]

/-- Deleting a column splits the weight. -/
theorem onesR_delCol {a b : ℕ} (M : Fin a → Fin (b + 1) → Bool)
    (j : Fin (b + 1)) :
    onesR M = colW M j + onesR (delCol M j) := by
  unfold onesR colW delCol
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_succAbove (fun y => ∑ i, (if M i y then 1 else 0)) j]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin a)))
    (t := (Finset.univ : Finset (Fin b)))]

theorem onesR_eq_sum_colW {a b : ℕ} (M : Fin a → Fin b → Bool) :
    onesR M = ∑ j, colW M j := by
  unfold onesR colW
  rw [Finset.sum_comm]

/-- A lightest row: `a * onesR M ≤ (a+1) * onesR (delRow M i)`. -/
theorem exists_light_row {a b : ℕ} (M : Fin (a + 1) → Fin b → Bool) :
    ∃ i : Fin (a + 1), a * onesR M ≤ (a + 1) * onesR (delRow M i) := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_min_image Finset.univ (rowW M) ⟨0, Finset.mem_univ 0⟩
  refine ⟨i, ?_⟩
  have hsum : (a + 1) * rowW M i ≤ onesR M := by
    unfold onesR
    calc (a + 1) * rowW M i = ∑ _x : Fin (a + 1), rowW M i := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp [smul_eq_mul]
      _ ≤ ∑ x, rowW M x :=
            Finset.sum_le_sum fun x _ => hi x (Finset.mem_univ x)
      _ = ∑ x, ∑ j, (if M x j then 1 else 0) := rfl
  have hsplit := onesR_delRow M i
  have h1 : a * rowW M i ≤ onesR (delRow M i) := by
    have : (a + 1) * rowW M i = a * rowW M i + rowW M i := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  calc a * onesR M = a * rowW M i + a * onesR (delRow M i) := by
          rw [hsplit, Nat.mul_add]
    _ ≤ onesR (delRow M i) + a * onesR (delRow M i) := by
          exact Nat.add_le_add_right h1 _
    _ = (a + 1) * onesR (delRow M i) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- A lightest column: `b * onesR M ≤ (b+1) * onesR (delCol M j)`. -/
theorem exists_light_col {a b : ℕ} (M : Fin a → Fin (b + 1) → Bool) :
    ∃ j : Fin (b + 1), b * onesR M ≤ (b + 1) * onesR (delCol M j) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_min_image Finset.univ (colW M) ⟨0, Finset.mem_univ 0⟩
  refine ⟨j, ?_⟩
  have hsum : (b + 1) * colW M j ≤ onesR M := by
    rw [onesR_eq_sum_colW]
    calc (b + 1) * colW M j = ∑ _y : Fin (b + 1), colW M j := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp [smul_eq_mul]
      _ ≤ ∑ y, colW M y :=
            Finset.sum_le_sum fun y _ => hj y (Finset.mem_univ y)
  have hsplit := onesR_delCol M j
  have h1 : b * colW M j ≤ onesR (delCol M j) := by
    have : (b + 1) * colW M j = b * colW M j + colW M j := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  calc b * onesR M = b * colW M j + b * onesR (delCol M j) := by
          rw [hsplit, Nat.mul_add]
    _ ≤ onesR (delCol M j) + b * onesR (delCol M j) := by
          exact Nat.add_le_add_right h1 _
    _ = (b + 1) * onesR (delCol M j) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem hasR_delRow {a b t : ℕ} {M : Fin (a + 1) → Fin b → Bool}
    {i : Fin (a + 1)} (h : HasR t (delRow M i)) : HasR t M := by
  obtain ⟨rows, cols, hr, hc, hall⟩ := h
  refine ⟨rows.map i.succAboveEmb, cols, ?_, hc, ?_⟩
  · rw [Finset.card_map]; exact hr
  · intro r hr' c hc'
    rw [Finset.mem_map] at hr'
    obtain ⟨x, hx, rfl⟩ := hr'
    exact hall x hx c hc'

theorem hasR_delCol {a b t : ℕ} {M : Fin a → Fin (b + 1) → Bool}
    {j : Fin (b + 1)} (h : HasR t (delCol M j)) : HasR t M := by
  obtain ⟨rows, cols, hr, hc, hall⟩ := h
  refine ⟨rows, cols.map j.succAboveEmb, hr, ?_, ?_⟩
  · rw [Finset.card_map]; exact hc
  · intro r hr' c hc'
    rw [Finset.mem_map] at hc'
    obtain ⟨y, hy, rfl⟩ := hc'
    exact hall r hr' y hy

/-- Generic square-to-square deletion step.
If every `n × n` matrix with no all-one `t × t` submatrix has weight
at most `k`, and the arithmetic `n * w ≤ (n+1) * k'`-style condition
below holds in the form needed, then the `(n+1) × (n+1)` bound is `k'`.
The hypothesis `hnum` is checked by `omega`/`decide` at each use:
it says the two averaging steps cannot both hold above `k'`. -/
theorem upperBound_succ {n t k k' : ℕ}
    (h : UpperBound n t k)
    (hnum : ∀ w r s : ℕ, n * w ≤ (n + 1) * r → n * r ≤ (n + 1) * s →
      s ≤ k → w ≤ k') :
    UpperBound (n + 1) t k' := by
  intro M hM
  obtain ⟨i, hi⟩ := exists_light_row M
  obtain ⟨j, hj⟩ := exists_light_col (delRow M i)
  have hfree : ¬ HasAllOnes t (delCol (delRow M i) j) := by
    intro hbad
    apply hM
    apply has_of_hasR
    exact hasR_delRow (hasR_delCol (hasR_of_has hbad))
  have hs : ones (delCol (delRow M i) j) ≤ k := h _ hfree
  rw [ones_eq_onesR] at hs ⊢
  exact hnum _ _ _ hi hj hs

theorem upper_15_4_147 : UpperBound 15 4 147 :=
  upperBound_succ LeapsInBounds.Proofs.Z14129.upper_14_4_129
    (by intro w r s h1 h2 h3; omega)

theorem upper_16_4_166 : UpperBound 16 4 166 :=
  upperBound_succ upper_15_4_147 (by intro w r s h1 h2 h3; omega)

-- Note: iterating once more gives UpperBound 17 4 187, but that is
-- dominated by the existing Lean certificate UpperBound 17 4 185,
-- so it is not claimed as a new bound.

#print axioms upper_15_4_147
#print axioms upper_16_4_166

end LeapsInBounds.Proofs.ZarankiewiczDeletion147
