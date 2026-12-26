module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Codes of small coloured graphs. Vertex `i` of an ordered `u`-tuple owns the
bits `tri i + j`: adjacency to the earlier vertex `j < i`, and at `j = i` the
bit "not a red neighbour of the root". -/

namespace LeapsInBounds.Proofs.BookRamseyRooted

def tri (i : ℕ) : ℕ := i * (i + 1) / 2

theorem tri_succ (i : ℕ) : tri (i + 1) = tri i + (i + 1) := by
  unfold tri
  rw [show (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  unfold tri
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

def pos (a b : ℕ) : ℕ := if a < b then tri b + a else tri a + b

theorem pos_comm (a b : ℕ) : pos a b = pos b a := by
  unfold pos
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [if_pos h, if_neg (by omega)]
  · subst h; rfl
  · rw [if_neg (by omega), if_pos h]

def fromBits : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * fromBits l

theorem fromBits_lt (l : List Bool) : fromBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [fromBits]
  | cons b l ih =>
    have : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [fromBits, List.length_cons, pow_succ]
    omega

theorem testBit_fromBits (l : List Bool) (i : ℕ) : (fromBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [fromBits]
  | cons b l ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases b <;> simp [fromBits, Bool.toNat]
    | succ i =>
      rw [Nat.testBit_succ]
      have : (fromBits (b :: l)) / 2 = fromBits l := by
        have : b.toNat ≤ 1 := Bool.toNat_le b
        simp only [fromBits]
        omega
      rw [this, ih]
      simp

/-- The bits of one vertex `w` over the earlier vertices `ψ`. -/
def blk {V : Type*} (c : V → Bool) (adj : V → V → Bool) {t : ℕ} (ψ : Fin t → V) (w : V) : ℕ :=
  fromBits (List.ofFn (fun j => adj w (ψ j)) ++ [!c w])

theorem blk_lt {V : Type*} (c : V → Bool) (adj : V → V → Bool) {t : ℕ} (ψ : Fin t → V) (w : V) :
    blk c adj ψ w < 2 ^ (t + 1) := by
  refine lt_of_lt_of_eq (fromBits_lt _) ?_
  simp

theorem testBit_blk {V : Type*} (c : V → Bool) (adj : V → V → Bool) {t : ℕ} (ψ : Fin t → V) (w : V)
    (j : Fin t) : (blk c adj ψ w).testBit j = adj w (ψ j) := by
  rw [blk, testBit_fromBits, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp)]
  simp [j.isLt]

theorem testBit_blk_self {V : Type*} (c : V → Bool) (adj : V → V → Bool) {t : ℕ} (ψ : Fin t → V)
    (w : V) : (blk c adj ψ w).testBit t = !c w := by
  rw [blk, testBit_fromBits, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

def code {V : Type*} (c : V → Bool) (adj : V → V → Bool) : (u : ℕ) → (Fin u → V) → ℕ
  | 0, _ => 0
  | u + 1, f => code c adj u (Fin.init f) + 2 ^ tri u * blk c adj (Fin.init f) (f (Fin.last u))

section
variable {V : Type*} (c : V → Bool) (adj : V → V → Bool)

theorem code_lt (u : ℕ) (f : Fin u → V) : code c adj u f < 2 ^ tri u := by
  induction u with
  | zero => simp [code, tri]
  | succ u ih =>
    have h1 := ih (Fin.init f)
    have h2 := blk_lt c adj (Fin.init f) (f (Fin.last u))
    rw [code, tri_succ, pow_add]
    calc _ < 2 ^ tri u + 2 ^ tri u * blk c adj (Fin.init f) (f (Fin.last u)) := by omega
      _ = 2 ^ tri u * (blk c adj (Fin.init f) (f (Fin.last u)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem code_snoc (u : ℕ) (f : Fin u → V) (w : V) :
    code c adj (u + 1) (Fin.snoc f w) = code c adj u f + 2 ^ tri u * blk c adj f w := by
  simp only [code, Fin.init_snoc, Fin.snoc_last]

theorem testBit_code (hsym : ∀ x y, adj x y = adj y x) (u : ℕ) (f : Fin u → V) (a b : Fin u) :
    (code c adj u f).testBit (pos a b) = if a = b then !c (f a) else adj (f a) (f b) := by
  induction u with
  | zero => exact a.elim0
  | succ u ih =>
    have low : ∀ a b : Fin (u + 1), (a : ℕ) ≤ b →
        (code c adj (u + 1) f).testBit (pos a b) = if a = b then !c (f a) else adj (f a) (f b) := by
      intro a b hab
      have e : code c adj (u + 1) f =
          2 ^ tri u * blk c adj (Fin.init f) (f (Fin.last u)) + code c adj u (Fin.init f) := by
        rw [code]; ring
      have hp : pos (a : ℕ) b = tri (b : ℕ) + a := by
        rw [pos_comm]
        unfold pos
        rw [if_neg (by omega)]
      rw [e, Nat.testBit_two_pow_mul_add _ (code_lt c adj u _), hp]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp b.isLt) with hb | hb
      · have ha : (a : ℕ) < u := by omega
        have lt : tri (b : ℕ) + a < tri u := by
          have := tri_mono (show (b : ℕ) + 1 ≤ u by omega)
          rw [tri_succ] at this
          omega
        rw [if_pos lt, ← hp]
        have := ih (Fin.init f) ⟨a, ha⟩ ⟨b, hb⟩
        simpa [Fin.init, Fin.ext_iff] using this
      · have nlt : ¬ tri (b : ℕ) + a < tri u := by rw [hb]; omega
        rw [if_neg nlt, hb, Nat.add_sub_cancel_left]
        have bl : b = Fin.last u := Fin.ext hb
        rcases lt_or_eq_of_le hab with h | h
        · have ha : (a : ℕ) < u := by omega
          have ne : a ≠ b := fun e => by rw [e] at h; omega
          rw [if_neg ne, testBit_blk c adj _ _ ⟨a, ha⟩, hsym (f a), bl]
          rfl
        · have ab : a = b := Fin.ext h
          rw [if_pos ab, h, hb, testBit_blk_self, ab, bl]
    rcases le_total (a : ℕ) b with h | h
    · exact low a b h
    · rw [pos_comm, low b a h]
      by_cases e : a = b
      · subst e; rfl
      · rw [if_neg e, if_neg (Ne.symm e), hsym]

/-- The code of the tuple picked out by `π`, computed from the code of the whole tuple. -/
def sub {k : ℕ} : (u : ℕ) → (Fin u → Fin k) → ℕ → ℕ
  | 0, _, _ => 0
  | u + 1, π, H => sub u (Fin.init π) H + 2 ^ tri u *
      fromBits (List.ofFn (fun j : Fin u => H.testBit (pos (π (Fin.last u)) (π j.castSucc))) ++
        [H.testBit (pos (π (Fin.last u)) (π (Fin.last u)))])

theorem sub_code (hsym : ∀ x y, adj x y = adj y x) {k : ℕ} (f : Fin k → V) :
    ∀ (u : ℕ) (π : Fin u → Fin k), Function.Injective π →
      sub u π (code c adj k f) = code c adj u (f ∘ π) := by
  intro u
  induction u with
  | zero => intro π _; rfl
  | succ u ih =>
    intro π hπ
    have inj : Function.Injective (Fin.init π) := fun a b h =>
      Fin.castSucc_injective _ (hπ h)
    have ne : ∀ j : Fin u, π (Fin.last u) ≠ π j.castSucc := fun j h =>
      (Fin.castSucc_lt_last j).ne (hπ h).symm
    have he : (fun j : Fin u => (code c adj k f).testBit (pos (π (Fin.last u)) (π j.castSucc)))
        = fun j => adj ((f ∘ π) (Fin.last u)) (Fin.init (f ∘ π) j) := by
      funext j
      rw [testBit_code c adj hsym k f, if_neg (ne j)]
      rfl
    have hs : (code c adj k f).testBit (pos (π (Fin.last u)) (π (Fin.last u)))
        = !c ((f ∘ π) (Fin.last u)) := by
      rw [testBit_code c adj hsym k f, if_pos rfl]
      rfl
    rw [sub, code, ih (Fin.init π) inj, he, hs]
    rfl

end

end LeapsInBounds.Proofs.BookRamseyRooted
