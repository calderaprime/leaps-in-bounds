import LeapsInBounds.Proofs.RamseyTwoTable
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Three colors: known bounds as a table
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

lemma rot3 {a b c n : ℕ} (h : Bound ![a, b, c] n) : Bound ![c, a, b] n := by
  refine perm (finRotate 3) ?_
  have e : (![c, a, b] : Fin 3 → ℕ) ∘ finRotate 3 = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h

lemma swap3 {a b c n : ℕ} (h : Bound ![a, b, c] n) : Bound ![b, a, c] n := by
  refine perm (Equiv.swap 0 1) ?_
  have e : (![b, a, c] : Fin 3 → ℕ) ∘ Equiv.swap (0 : Fin 3) 1 = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h

/-- The neighborhood recursion for three colors. -/
theorem rec3 {s t u m1 m2 m3 n : ℕ} (h1 : Bound ![s, t + 1, u + 1] (m1 + 1))
    (h2 : Bound ![s + 1, t, u + 1] (m2 + 1)) (h3 : Bound ![s + 1, t + 1, u] (m3 + 1))
    (hn : m1 + m2 + m3 + 2 ≤ n ∨
      m1 + m2 + m3 + 1 = n ∧ n % 2 = 1 ∧ (m1 % 2 = 1 ∨ m2 % 2 = 1 ∨ m3 % 2 = 1)) :
    Bound ![s + 1, t + 1, u + 1] n := by
  refine step (D := ![m1, m2, m3]) (fun c => ?_) (fun c => ?_) ?_
  · fin_cases c <;> simp
  · have e0 : Function.update ![s + 1, t + 1, u + 1] 0 (s + 1 - 1) = ![s, t + 1, u + 1] := by
      funext i
      fin_cases i <;> simp
    have e1 : Function.update ![s + 1, t + 1, u + 1] 1 (t + 1 - 1) = ![s + 1, t, u + 1] := by
      funext i
      fin_cases i <;> simp
    have e2 : Function.update ![s + 1, t + 1, u + 1] 2 (u + 1 - 1) = ![s + 1, t + 1, u] := by
      funext i
      fin_cases i <;> simp
    fin_cases c
    · exact e0 ▸ h1
    · exact e1 ▸ h2
    · exact e2 ▸ h3
  · rw [Fin.sum_univ_three]
    rcases hn with h | ⟨h, h', h''⟩
    · exact .inl h
    · refine .inr ⟨h, h', ?_⟩
      rcases h'' with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩

/-- An entry `(a, b, c, n)` says `R(a, b, c) ≤ n`. -/
def Good3 (e : ℕ × ℕ × ℕ × ℕ) : Prop := Bound ![e.1, e.2.1, e.2.2.1] e.2.2.2

/-- Two colors for the last two places, in either order. -/
def same (e : ℕ × ℕ × ℕ × ℕ) (a b c : ℕ) : Bool :=
  (e.1 == a && ((e.2.1 == b && e.2.2.1 == c) || (e.2.1 == c && e.2.2.1 == b)))

def find3 (a b c : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: l => if same e a b c || same e b c a || same e c a b then e.2.2.2 else find3 a b c l

/-- The bound the tables give; `0` stands for none. -/
def bound3 (two : List (ℕ × ℕ × ℕ)) (env : List (ℕ × ℕ × ℕ × ℕ)) (a b c : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 ∨ c = 0 then 0 else if a = 1 ∨ b = 1 ∨ c = 1 then 1 else
  if a = 2 then bound2 two b c else if b = 2 then bound2 two c a else if c = 2 then bound2 two a b
  else find3 a b c env

def U3 (two : List (ℕ × ℕ × ℕ)) (env : List (ℕ × ℕ × ℕ × ℕ)) (k : Fin 3 → ℕ) : ℕ :=
  bound3 two env (k 0) (k 1) (k 2)

lemma same_good {e : ℕ × ℕ × ℕ × ℕ} {a b c : ℕ} (h : Good3 e) (s : same e a b c = true) :
    Bound ![a, b, c] e.2.2.2 := by
  obtain ⟨x, y, z, n⟩ := e
  simp only [same, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at s
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := s
  · exact h
  · exact rot3 (rot3 (swap3 h))

lemma find3_good {a b c : ℕ} : ∀ {env : List (ℕ × ℕ × ℕ × ℕ)}, (∀ e ∈ env, Good3 e) →
    find3 a b c env ≠ 0 → Bound ![a, b, c] (find3 a b c env)
  | [], _, h => absurd rfl h
  | e :: l, h, h0 => by
    rw [find3] at h0 ⊢
    split_ifs at h0 ⊢ with s
    · have he := h e List.mem_cons_self
      rw [Bool.or_eq_true, Bool.or_eq_true] at s
      rcases s with (s | s) | s
      · exact same_good he s
      · exact rot3 (same_good he s)
      · exact rot3 (rot3 (same_good he s))
    · exact find3_good (fun e he => h e (List.mem_cons_of_mem _ he)) h0

lemma bound3_good {two : List (ℕ × ℕ × ℕ)} (h2 : ∀ e ∈ two, Good2 e)
    {env : List (ℕ × ℕ × ℕ × ℕ)} (h : ∀ e ∈ env, Good3 e) {a b c : ℕ}
    (h0 : bound3 two env a b c ≠ 0) : Bound ![a, b, c] (bound3 two env a b c) := by
  unfold bound3 at h0 ⊢
  split_ifs at h0 ⊢ with c1 c2 c3 c4 c5
  · exact absurd rfl h0
  · rcases c2 with rfl | rfl | rfl
    · exact RamseyCounting.one 0 (by simp)
    · exact RamseyCounting.one 1 (by simp)
    · exact RamseyCounting.one 2 (by simp)
  · subst c3
    exact drop2 (bound2_good h2 h0)
  · subst c4
    exact rot3 (rot3 (rot3 (rot3 (drop2 (bound2_good h2 h0)))))
  · subst c5
    exact rot3 (rot3 (drop2 (bound2_good h2 h0)))
  · exact find3_good h h0

lemma U3_good {two : List (ℕ × ℕ × ℕ)} (h2 : ∀ e ∈ two, Good2 e)
    {env : List (ℕ × ℕ × ℕ × ℕ)} (h : ∀ e ∈ env, Good3 e) (k : Fin 3 → ℕ)
    (h0 : U3 two env k ≠ 0) : Bound k (U3 two env k) := by
  have e : k = ![k 0, k 1, k 2] := by
    funext i
    fin_cases i <;> rfl
  have := bound3_good h2 h h0
  rwa [← e] at this

/-- The recursion as a check on entries. -/
def recOk3 (two : List (ℕ × ℕ × ℕ)) (env : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let x := bound3 two env (e.1 - 1) e.2.1 e.2.2.1
  let y := bound3 two env e.1 (e.2.1 - 1) e.2.2.1
  let z := bound3 two env e.1 e.2.1 (e.2.2.1 - 1)
  decide (1 ≤ e.1 ∧ 1 ≤ e.2.1 ∧ 1 ≤ e.2.2.1 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    (x + y + z ≤ e.2.2.2 + 1 ∨
      x + y + z = e.2.2.2 + 2 ∧ e.2.2.2 % 2 = 1 ∧ (x % 2 = 0 ∨ y % 2 = 0 ∨ z % 2 = 0)))

lemma recOk3_good {two : List (ℕ × ℕ × ℕ)} (h2 : ∀ e ∈ two, Good2 e)
    {env : List (ℕ × ℕ × ℕ × ℕ)} (h : ∀ e ∈ env, Good3 e) {e : ℕ × ℕ × ℕ × ℕ}
    (he : recOk3 two env e = true) : Good3 e := by
  obtain ⟨a, b, c, n⟩ := e
  simp only [recOk3, decide_eq_true_eq] at he
  obtain ⟨ha, hb, hc, h3, h4, h5, h6⟩ := he
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  have g1 := bound3_good h2 h h3
  have g2 := bound3_good h2 h h4
  have g3 := bound3_good h2 h h5
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at g1 g2 g3 h3 h4 h5 h6
  change Bound ![s + 1, t + 1, u + 1] n
  refine rec3 (m1 := bound3 two env s (t + 1) (u + 1) - 1)
    (m2 := bound3 two env (s + 1) t (u + 1) - 1) (m3 := bound3 two env (s + 1) (t + 1) u - 1) ?_ ?_ ?_ ?_
  · rwa [Nat.sub_add_cancel (by omega)]
  · rwa [Nat.sub_add_cancel (by omega)]
  · rwa [Nat.sub_add_cancel (by omega)]
  · omega

lemma good_cons3 {env : List (ℕ × ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ × ℕ} (h : ∀ e ∈ env, Good3 e)
    (he : Good3 e) : ∀ e' ∈ e :: env, Good3 e' := fun e' h' => by
  rcases List.mem_cons.1 h' with rfl | h'
  · exact he
  · exact h e' h'

end LeapsInBounds.Proofs.RamseyPoints
