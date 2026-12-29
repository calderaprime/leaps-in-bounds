import LeapsInBounds.Proofs.RamseyPointsMain
import Mathlib.Tactic.FinCases

/-!
# Two colors: known bounds as a table
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

lemma swap2 {s t n : ℕ} (h : Bound ![s, t] n) : Bound ![t, s] n := by
  refine perm (Equiv.swap 0 1) ?_
  have e : (![t, s] : Fin 2 → ℕ) ∘ Equiv.swap (0 : Fin 2) 1 = ![s, t] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h

/-- The neighborhood recursion for two colors. -/
theorem rec2 {s t m1 m2 n : ℕ} (h1 : Bound ![s, t + 1] (m1 + 1)) (h2 : Bound ![s + 1, t] (m2 + 1))
    (hn : m1 + m2 + 2 ≤ n ∨ m1 + m2 + 1 = n ∧ n % 2 = 1 ∧ (m1 % 2 = 1 ∨ m2 % 2 = 1)) :
    Bound ![s + 1, t + 1] n := by
  refine step (D := ![m1, m2]) (fun c => ?_) (fun c => ?_) ?_
  · fin_cases c <;> simp
  · have e0 : Function.update ![s + 1, t + 1] 0 (s + 1 - 1) = ![s, t + 1] := by
      funext i
      fin_cases i <;> simp
    have e1 : Function.update ![s + 1, t + 1] 1 (t + 1 - 1) = ![s + 1, t] := by
      funext i
      fin_cases i <;> simp
    fin_cases c
    · exact e0 ▸ h1
    · exact e1 ▸ h2
  · rcases hn with h | ⟨h, h', h''⟩
    · exact .inl (by simpa using h)
    · refine .inr ⟨by simpa using h, h', ?_⟩
      rcases h'' with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩

lemma two_left : ∀ b : ℕ, Bound ![2, b + 1] (b + 1)
  | 0 => RamseyCounting.one 1 (by simp)
  | b + 1 => rec2 (s := 1) (t := b + 1) (m1 := 0) (m2 := b) (RamseyCounting.one 0 (by simp)) (two_left b)
      (.inl (by omega))

/-- An entry `(a, b, n)` says `R(a, b) ≤ n`. -/
def Good2 (e : ℕ × ℕ × ℕ) : Prop := Bound ![e.1, e.2.1] e.2.2

def find2 (a b : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: l => if (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a) then e.2.2 else find2 a b l

/-- The bound a table gives; `0` stands for none. -/
def bound2 (env : List (ℕ × ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else if a = 1 ∨ b = 1 then 1 else if a = 2 then b else if b = 2 then a
  else find2 a b env

def U2 (env : List (ℕ × ℕ × ℕ)) (k : Fin 2 → ℕ) : ℕ := bound2 env (k 0) (k 1)

lemma find2_good {a b : ℕ} : ∀ {env : List (ℕ × ℕ × ℕ)}, (∀ e ∈ env, Good2 e) →
    find2 a b env ≠ 0 → Bound ![a, b] (find2 a b env)
  | [], _, h => absurd rfl h
  | e :: l, h, h0 => by
    rw [find2] at h0 ⊢
    split_ifs at h0 ⊢ with c
    · have he := h e List.mem_cons_self
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he
      · exact swap2 he
    · exact find2_good (fun e he => h e (List.mem_cons_of_mem _ he)) h0

lemma bound2_good {env : List (ℕ × ℕ × ℕ)} (h : ∀ e ∈ env, Good2 e) {a b : ℕ}
    (h0 : bound2 env a b ≠ 0) : Bound ![a, b] (bound2 env a b) := by
  unfold bound2 at h0 ⊢
  split_ifs at h0 ⊢ with h1 h2 h3 h4
  · exact absurd rfl h0
  · rcases h2 with rfl | rfl
    · exact RamseyCounting.one 0 (by simp)
    · exact RamseyCounting.one 1 (by simp)
  · subst h3
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact two_left b
  · subst h4
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact swap2 (two_left a)
  · exact find2_good h h0

lemma U2_good {env : List (ℕ × ℕ × ℕ)} (h : ∀ e ∈ env, Good2 e) (k : Fin 2 → ℕ)
    (h0 : U2 env k ≠ 0) : Bound k (U2 env k) := by
  have e : k = ![k 0, k 1] := by
    funext i
    fin_cases i <;> rfl
  have := bound2_good h h0
  rwa [← e] at this

/-- The recursion as a check on entries. -/
def recOk (env : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ) : Bool :=
  let x := bound2 env (e.1 - 1) e.2.1
  let y := bound2 env e.1 (e.2.1 - 1)
  decide (1 ≤ e.1 ∧ 1 ≤ e.2.1 ∧ x ≠ 0 ∧ y ≠ 0 ∧
    (x + y ≤ e.2.2 ∨ x + y = e.2.2 + 1 ∧ x % 2 = 0 ∧ y % 2 = 0))

lemma recOk_good {env : List (ℕ × ℕ × ℕ)} (h : ∀ e ∈ env, Good2 e) {e : ℕ × ℕ × ℕ}
    (he : recOk env e = true) : Good2 e := by
  obtain ⟨a, b, n⟩ := e
  simp only [recOk, decide_eq_true_eq] at he
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have g1 := bound2_good h h3
  have g2 := bound2_good h h4
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at g1 g2 h3 h4 h5
  change Bound ![s + 1, t + 1] n
  refine rec2 (m1 := bound2 env s (t + 1) - 1) (m2 := bound2 env (s + 1) t - 1) ?_ ?_ ?_
  · rwa [Nat.sub_add_cancel (by omega)]
  · rwa [Nat.sub_add_cancel (by omega)]
  · omega

lemma good_cons {env : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ} (h : ∀ e ∈ env, Good2 e) (he : Good2 e) :
    ∀ e' ∈ e :: env, Good2 e' := fun e' h' => by
  rcases List.mem_cons.1 h' with rfl | h'
  · exact he
  · exact h e' h'

end LeapsInBounds.Proofs.RamseyPoints
