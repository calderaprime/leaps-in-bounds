module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Shell sums and integer programming over local counts, for covering codes over any alphabet

For a code `C ⊆ (Fin n → Fin q)` and a word `u`, let `A_u(i)` be the number of codewords at Hamming
distance `i` from `u` (`sphereCount C u i`). A *local inequality* `(l, r)` states
`r ≤ ∑ i, l[i] * A_u(i)` for every word `u` (`Valid C l r`). Three rules produce local inequalities:

* `valid_cover`: a covering of radius `R` gives `1 ≤ A_u(0) + ⋯ + A_u(R)`;
* `valid_shell` / `valid_shellT`: summing a local inequality over the sphere of radius `k` around
  `u` gives a local inequality at `u`, by the intersection numbers of the Hamming scheme
  (`card_sphere_inter`), which `valid_shellT` takes as a table checked against the recursion `tp`;
* `valid_tree`: an inequality that holds for all vectors of natural numbers `a` with `a 0 ≤ 1`
  satisfying finitely many local inequalities is a local inequality; the implication is checked by a
  branch-and-bound certificate (`BTree`) whose leaves are nonnegative integer combinations of the
  hypotheses and of the bounds on the path, followed by rounding.

Averaging a local inequality over all words gives `r * q ^ n ≤ |C| * ∑ i, l[i] * |S_i|`
(`lowerBound_of_valid`).

The first part (sphere sizes, the two-point counts `twoPtVol`, `card_sphere_inter`, the shell sum
and the averaging step) generalizes `LeapsInBounds.Proofs.TernaryCoveringShellCG` (by
ramuza0113-sketch, `q = 3`) to every alphabet size `q`; the proofs follow that module line by line.
The rules `valid_shell` (for lists) and `valid_tree` are new here: they replace the two rounds of
Chvátal–Gomory rounding of that module by any number of rounds of exact integer programming.
The method is the method of linear inequalities for covering codes (van Wee 1988; Zhang 1991).
-/

@[expose] public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.QaryCoveringShellLP

open LeapsInBounds.CoveringCode Finset

lemma hammingDist_eq_tail {q n : ℕ} (x c : Fin (n + 1) → Fin q) :
    hammingDist x c = (if x 0 = c 0 then 0 else 1) + hammingDist (Fin.tail x) (Fin.tail c) := by
  conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail c]
  unfold hammingDist
  rw [Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ, ne_eq]
  split_ifs <;> simp

abbrev Word (q n : ℕ) := Fin n → Fin q

/-- Cardinality `C(n, i) * (q - 1)^i` of a Hamming sphere of radius `i` in `Fin n → Fin q`. -/
def sphereVol (q n i : ℕ) : ℕ :=
  n.choose i * (q - 1) ^ i

/-- Ternary Hamming sphere `{x | hammingDist x c = i}`. -/
def sphere {q n : ℕ} (c : Word q n) (i : ℕ) : Finset (Word q n) :=
  univ.filter fun x => hammingDist x c = i

lemma mem_sphere {q n : ℕ} (x c : Word q n) (i : ℕ) :
    x ∈ sphere c i ↔ hammingDist x c = i := by
  simp [sphere]

/-- Number of codewords of `C` at exact Hamming distance `i` from `u`. -/
def sphereCount {q n : ℕ} (C : Finset (Word q n)) (u : Word q n) (i : ℕ) : ℕ :=
  (C.filter fun c => hammingDist u c = i).card

private lemma card_ne {q : ℕ} (a : Fin q) :
    (univ.filter fun v : Fin q => v ≠ a).card = q - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

theorem card_sphere {q n : ℕ} (c : Word q n) (i : ℕ) :
    (sphere c i).card = sphereVol q n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero =>
      have h1 : sphere c 0 = {c} := by
        ext x; simp [mem_sphere, hammingDist_eq_zero]
      rw [h1, card_singleton, sphereVol]
      simp
    | succ i =>
      have h0 : sphere c (i + 1) = ∅ := by
        ext x
        simp only [mem_sphere, notMem_empty, iff_false]
        rw [Subsingleton.elim x c, hammingDist_self]
        omega
      rw [h0, card_empty, sphereVol, Nat.choose_zero_succ, zero_mul]
  | succ n ih =>
    cases i with
    | zero =>
      have h1 : sphere c 0 = {c} := by
        ext x; simp [mem_sphere, hammingDist_eq_zero]
      rw [h1, card_singleton, sphereVol]
      simp
    | succ i =>
      rw [← Finset.card_filter_add_card_filter_not (s := sphere c (i + 1)) (fun x => x 0 = c 0)]
      have h_eq : ((sphere c (i + 1)).filter fun x => x 0 = c 0).card =
          (sphere (Fin.tail c) (i + 1)).card := by
        refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_sphere] at hx ⊢
          have h := hx.1
          rw [hammingDist_eq_tail, ite_eq_left hx.2, zero_add] at h
          exact h
        · intro x₁ hx₁ x₂ hx₂ h
          simp only [mem_filter] at hx₁ hx₂
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, hx₁.2, hx₂.2, h]
        · intro y hy
          refine ⟨Fin.cons (c 0) y, ?_, Fin.tail_cons _ _⟩
          simp only [mem_filter, mem_sphere, Fin.cons_zero, and_true]
          rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]
          simpa [mem_sphere] using hy
      have h_ne : ((sphere c (i + 1)).filter fun x => ¬x 0 = c 0).card =
          ((univ.filter fun v : Fin q => v ≠ c 0) ×ˢ sphere (Fin.tail c) i).card := by
        refine Finset.card_bij (fun x _ => (x 0, Fin.tail x)) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_sphere] at hx
          simp only [mem_product, mem_filter, mem_univ, true_and, mem_sphere]
          refine ⟨hx.2, ?_⟩
          have h := hx.1
          rw [hammingDist_eq_tail, ite_eq_right hx.2] at h
          omega
        · intro x₁ _ x₂ _ h
          simp only [Prod.mk.injEq] at h
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h.1, h.2]
        · rintro ⟨v, y⟩ hvy
          simp only [mem_product, mem_filter, mem_univ, true_and, mem_sphere] at hvy
          refine ⟨Fin.cons v y, ?_, by simp⟩
          simp only [mem_filter, Fin.cons_zero, mem_sphere]
          refine ⟨?_, hvy.1⟩
          rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right hvy.1, Fin.tail_cons, hvy.2]
          omega
      rw [h_eq, h_ne, card_product, card_ne, ih, ih]
      simp only [sphereVol, Nat.choose_succ_succ, pow_succ]
      ring

theorem sum_sphereCount_eq {q n : ℕ} (C : Finset (Word q n)) (i : ℕ) :
    (∑ u : Word q n, sphereCount C u i) = C.card * sphereVol q n i := by
  have h1 : (∑ u : Word q n, sphereCount C u i) =
      ∑ u : Word q n, ∑ c ∈ C, (if hammingDist u c = i then 1 else 0) := by
    refine sum_congr rfl fun u _ => ?_
    unfold sphereCount
    rw [card_filter]
  rw [h1, sum_comm]
  have h2 : (∑ c ∈ C, ∑ u : Word q n, (if hammingDist u c = i then 1 else 0)) =
      ∑ c ∈ C, (sphere c i).card := by
    refine sum_congr rfl fun c _ => ?_
    unfold sphere
    rw [card_filter]
  rw [h2]
  simp_rw [card_sphere]
  rw [sum_const, smul_eq_mul]

theorem card_mul_ge_of_linear_ineq {q n : ℕ} (C : Finset (Word q n)) (lam : ℕ → ℕ) (beta : ℕ)
    (hvalid : ∀ u : Word q n, beta ≤ ∑ i ∈ range (n + 1), lam i * sphereCount C u i) :
    beta * q ^ n ≤ C.card * ∑ i ∈ range (n + 1), lam i * sphereVol q n i := by
  have huniv : (univ : Finset (Word q n)).card = q ^ n := by simp
  calc beta * q ^ n
      = ∑ _u : Word q n, beta := by rw [sum_const, huniv, smul_eq_mul, mul_comm]
    _ ≤ ∑ u : Word q n, ∑ i ∈ range (n + 1), lam i * sphereCount C u i :=
        sum_le_sum fun u _ => hvalid u
    _ = ∑ i ∈ range (n + 1), ∑ u : Word q n, lam i * sphereCount C u i := sum_comm
    _ = ∑ i ∈ range (n + 1), lam i * (∑ u : Word q n, sphereCount C u i) := by
        refine sum_congr rfl fun i _ => (mul_sum univ (fun u => sphereCount C u i) (lam i)).symm
    _ = ∑ i ∈ range (n + 1), lam i * (C.card * sphereVol q n i) := by
        refine sum_congr rfl fun i _ => by rw [sum_sphereCount_eq]
    _ = C.card * ∑ i ∈ range (n + 1), lam i * sphereVol q n i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => by ring

def sameVol (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, ks, js => if ks = 0 ∧ js = 0 then 1 else 0
  | s + 1, ks, js =>
      sameVol q s ks js +
      (if 0 < ks ∧ 0 < js then (q - 1) * sameVol q s (ks - 1) (js - 1) else 0)

def diffVol (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, kd, jd => if kd = 0 ∧ jd = 0 then 1 else 0
  | d + 1, kd, jd =>
      (if 0 < jd then diffVol q d kd (jd - 1) else 0) +
      (if 0 < kd then diffVol q d (kd - 1) jd else 0) +
      (if 0 < kd ∧ 0 < jd then (q - 2) * diffVol q d (kd - 1) (jd - 1) else 0)

def twoPtVol (q s d k j : ℕ) : ℕ :=
  ∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
    sameVol q s ks js * diffVol q d (k - ks) (j - js)

def shellInterVol (q n i k j : ℕ) : ℕ :=
  twoPtVol q (n - i) i k j

private lemma twoPtVol_succ_same (q s d k j : ℕ) :
    twoPtVol q (s + 1) d k j =
      twoPtVol q s d k j +
      (if 0 < k ∧ 0 < j then (q - 1) * twoPtVol q s d (k - 1) (j - 1) else 0) := by
  unfold twoPtVol
  have hsplit : (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
      sameVol q (s + 1) ks js * diffVol q d (k - ks) (j - js)) =
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        sameVol q s ks js * diffVol q d (k - ks) (j - js)) +
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        (if 0 < ks ∧ 0 < js then (q - 1) * sameVol q s (ks - 1) (js - 1) else 0) *
          diffVol q d (k - ks) (j - js)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun ks _ => sum_congr rfl fun js _ => ?_
    simp [sameVol, add_mul]
  rw [hsplit]
  congr 1
  cases k with
  | zero => simp
  | succ k =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.zero_lt_succ, and_self, ↓reduceIte, Nat.add_sub_cancel]
      rw [sum_range_succ' _ (k + 1)]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_mul, sum_const_zero, add_zero]
      rw [mul_sum]
      refine sum_congr rfl fun ks _ => ?_
      rw [sum_range_succ' _ (j + 1)]
      simp only [Nat.zero_lt_succ, lt_self_iff_false, and_false, ↓reduceIte, zero_mul, add_zero,
        and_self, Nat.add_sub_cancel, mul_sum]
      refine sum_congr rfl fun js _ => ?_
      have hsubk : k + 1 - (ks + 1) = k - ks := by omega
      have hsubj : j + 1 - (js + 1) = j - js := by omega
      rw [hsubk, hsubj]
      ring

private lemma twoPtVol_succ_diff (q s d k j : ℕ) :
    twoPtVol q s (d + 1) k j =
      (if 0 < j then twoPtVol q s d k (j - 1) else 0) +
      (if 0 < k then twoPtVol q s d (k - 1) j else 0) +
      (if 0 < k ∧ 0 < j then (q - 2) * twoPtVol q s d (k - 1) (j - 1) else 0) := by
  unfold twoPtVol
  have hsplit : (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
      sameVol q s ks js * diffVol q (d + 1) (k - ks) (j - js)) =
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        sameVol q s ks js * (if 0 < j - js then diffVol q d (k - ks) (j - js - 1) else 0)) +
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        sameVol q s ks js * (if 0 < k - ks then diffVol q d (k - ks - 1) (j - js) else 0)) +
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        sameVol q s ks js * (if 0 < k - ks ∧ 0 < j - js then (q - 2) * diffVol q d (k - ks - 1) (j - js - 1) else 0)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun ks _ => sum_congr rfl fun js _ => ?_
    simp [diffVol, mul_add]
  rw [hsplit]
  congr 1
  · congr 1
    · cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
        refine sum_congr rfl fun ks _ => ?_
        rw [sum_range_succ _ (j + 1)]
        simp only [Nat.sub_self, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
        refine sum_congr rfl fun js hjs => ?_
        rw [mem_range] at hjs
        have hp : 0 < j + 1 - js := by omega
        have he : j + 1 - js - 1 = j - js := by omega
        rw [ite_eq_left hp, he]
    · cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
        rw [sum_range_succ _ (k + 1)]
        have hzero : (∑ js ∈ range (j + 1),
            sameVol q s (k + 1) js *
              (if 0 < k + 1 - (k + 1) then diffVol q d (k + 1 - (k + 1) - 1) (j - js) else 0)) = 0 := by
          simp
        rw [hzero, add_zero]
        refine sum_congr rfl fun ks hks => sum_congr rfl fun js _ => ?_
        rw [mem_range] at hks
        have hp : 0 < k + 1 - ks := by omega
        have he : k + 1 - ks - 1 = k - ks := by omega
        rw [ite_eq_left hp, he]
  · cases k with
    | zero => simp
    | succ k =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.zero_lt_succ, and_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [sum_range_succ _ (k + 1)]
        have hz : (∑ js ∈ range (j + 2),
            sameVol q s (k + 1) js *
              (if 0 < k + 1 - (k + 1) ∧ 0 < j + 1 - js then
                (q - 2) * diffVol q d (k + 1 - (k + 1) - 1) (j + 1 - js - 1) else 0)) = 0 := by
          simp
        rw [hz, add_zero, mul_sum]
        refine sum_congr rfl fun ks hks => ?_
        rw [mem_range] at hks
        rw [sum_range_succ _ (j + 1)]
        simp only [Nat.sub_self, lt_self_iff_false, and_false, ↓reduceIte, mul_zero, add_zero]
        rw [mul_sum]
        refine sum_congr rfl fun js hjs => ?_
        rw [mem_range] at hjs
        have hpk : 0 < k + 1 - ks := by omega
        have hpj : 0 < j + 1 - js := by omega
        have hek : k + 1 - ks - 1 = k - ks := by omega
        have hej : j + 1 - js - 1 = j - js := by omega
        rw [ite_eq_left ⟨hpk, hpj⟩, hek, hej]
        ring

private lemma card_ne_two {q : ℕ} {a b : Fin q} (hab : a ≠ b) :
    (univ.filter fun v : Fin q => v ≠ a ∧ v ≠ b).card = q - 2 := by
  have hsub : (univ.filter fun v : Fin q => v ≠ a ∧ v ≠ b) = (univ.erase a).erase b := by
    ext v; simp [and_comm]
  rw [hsub, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
    card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  omega

theorem card_sphere_inter {q n : ℕ} (u c : Word q n) (k j : ℕ) :
    (sphere u k ∩ sphere c j).card = shellInterVol q n (hammingDist u c) k j := by
  unfold shellInterVol
  induction n generalizing k j with
  | zero =>
    have huc : hammingDist u c = 0 := by
      rw [Subsingleton.elim u c, hammingDist_self]
    rw [huc]
    simp only [Nat.sub_zero, twoPtVol]
    cases k with
    | zero =>
      cases j with
      | zero =>
        have h1 : sphere u 0 ∩ sphere c 0 = {u} := by
          ext v
          simp only [mem_inter, mem_sphere, mem_singleton]
          constructor
          · intro _; exact Subsingleton.elim v u
          · intro hv; rw [hv]
            exact ⟨hammingDist_self u, by rw [Subsingleton.elim u c, hammingDist_self]⟩
        rw [h1, card_singleton]
        simp only [sameVol, diffVol]
        rfl
      | succ j =>
        have h0 : sphere u 0 ∩ sphere c (j + 1) = ∅ := by
          ext v
          simp only [mem_inter, mem_sphere, notMem_empty, iff_false, not_and]
          intro _ hj
          rw [Subsingleton.elim v c, hammingDist_self] at hj
          omega
        rw [h0, card_empty]
        symm
        apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
        simp only [sameVol, diffVol]; split_ifs <;> omega
    | succ k =>
      have h0 : sphere u (k + 1) ∩ sphere c j = ∅ := by
        ext v
        simp only [mem_inter, mem_sphere, notMem_empty, iff_false, not_and]
        intro hk _
        rw [Subsingleton.elim v u, hammingDist_self] at hk
        omega
      rw [h0, card_empty]
      symm
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      simp only [sameVol, diffVol]; split_ifs <;> omega
  | succ n ih =>
    set S := sphere u k ∩ sphere c j
    by_cases h0 : u 0 = c 0
    · have hd_eq : hammingDist u c = hammingDist (Fin.tail u) (Fin.tail c) := by
        rw [hammingDist_eq_tail, ite_eq_left h0, zero_add]
      have hle_tail : hammingDist (Fin.tail u) (Fin.tail c) ≤ n := by
        simpa using hammingDist_le_card_fintype (x := Fin.tail u) (y := Fin.tail c)
      rw [hd_eq, show n + 1 - hammingDist (Fin.tail u) (Fin.tail c) =
          (n - hammingDist (Fin.tail u) (Fin.tail c)) + 1 by omega, twoPtVol_succ_same]
      rw [← card_filter_add_card_filter_not (s := S) (fun v => v 0 = u 0)]
      congr 1
      · rw [← ih (Fin.tail u) (Fin.tail c) k j]
        refine card_bij (fun v _ => Fin.tail v) ?_ ?_ ?_
        · intro v hv
          simp only [mem_filter, S, mem_inter, mem_sphere] at hv ⊢
          have hk' := hv.1.1; have hj' := hv.1.2
          rw [hammingDist_eq_tail, ite_eq_left hv.2, zero_add] at hk'
          rw [hammingDist_eq_tail, ite_eq_left (hv.2.trans h0), zero_add] at hj'
          exact ⟨hk', hj'⟩
        · intro v₁ hv₁ v₂ hv₂ ht
          simp only [mem_filter] at hv₁ hv₂
          rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hv₁.2, hv₂.2, ht]
        · intro w hw
          simp only [mem_inter, mem_sphere] at hw
          refine ⟨Fin.cons (u 0) w, ?_, Fin.tail_cons _ _⟩
          simp only [mem_filter, S, mem_inter, mem_sphere, Fin.cons_zero, and_true]
          constructor
          · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]; exact hw.1
          · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left h0, zero_add, Fin.tail_cons]; exact hw.2
      · by_cases hkj : 0 < k ∧ 0 < j
        · rw [ite_eq_left hkj, ← ih (Fin.tail u) (Fin.tail c) (k - 1) (j - 1)]
          have hbij : (S.filter fun v => ¬v 0 = u 0).card =
              ((univ.filter fun a : Fin q => a ≠ u 0) ×ˢ
                (sphere (Fin.tail u) (k - 1) ∩ sphere (Fin.tail c) (j - 1))).card := by
            refine card_bij (fun v _ => (v 0, Fin.tail v)) ?_ ?_ ?_
            · intro v hv
              simp only [mem_filter, S, mem_inter, mem_sphere] at hv
              simp only [mem_product, mem_filter, mem_univ, true_and, mem_inter, mem_sphere]
              have hk' := hv.1.1; have hj' := hv.1.2
              have hvc0 : v 0 ≠ c 0 := by rw [← h0]; exact hv.2
              rw [hammingDist_eq_tail, ite_eq_right hv.2] at hk'
              rw [hammingDist_eq_tail, ite_eq_right hvc0] at hj'
              exact ⟨hv.2, by omega, by omega⟩
            · intro v₁ _ v₂ _ hp
              simp only [Prod.mk.injEq] at hp
              rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hp.1, hp.2]
            · rintro ⟨a, w⟩ haw
              simp only [mem_product, mem_filter, mem_univ, true_and, mem_inter, mem_sphere] at haw
              refine ⟨Fin.cons a w, ?_, by simp⟩
              simp only [mem_filter, S, mem_inter, mem_sphere, Fin.cons_zero]
              have hac0 : a ≠ c 0 := by rw [← h0]; exact haw.1
              refine ⟨⟨?_, ?_⟩, haw.1⟩
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right haw.1, Fin.tail_cons]; have := haw.2.1; omega
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right hac0, Fin.tail_cons]; have := haw.2.2; omega
          rw [hbij, card_product, card_ne]
        · rw [ite_eq_right hkj]
          apply card_eq_zero.mpr; ext v
          simp only [mem_filter, S, mem_inter, mem_sphere, notMem_empty, iff_false, not_and]
          intro hS hne
          have hvc0 : v 0 ≠ c 0 := by rw [← h0]; exact hne
          have hk' := hS.1; have hj' := hS.2
          rw [hammingDist_eq_tail, ite_eq_right hne] at hk'
          rw [hammingDist_eq_tail, ite_eq_right hvc0] at hj'
          omega
    · have hd_eq : hammingDist u c = hammingDist (Fin.tail u) (Fin.tail c) + 1 := by
        rw [hammingDist_eq_tail, ite_eq_right h0]; omega
      have hle_tail : hammingDist (Fin.tail u) (Fin.tail c) ≤ n := by
        simpa using hammingDist_le_card_fintype (x := Fin.tail u) (y := Fin.tail c)
      have hsub_eq : n + 1 - hammingDist u c = n - hammingDist (Fin.tail u) (Fin.tail c) := by omega
      rw [hsub_eq, hd_eq, twoPtVol_succ_diff]
      set S₁ := S.filter fun v => v 0 = u 0
      set S₂ := S.filter fun v => v 0 = c 0
      set S₃ := S.filter fun v => v 0 ≠ u 0 ∧ v 0 ≠ c 0
      have hunion : S = (S₁ ∪ S₂) ∪ S₃ := by
        ext v; simp only [S₁, S₂, S₃, mem_union, mem_filter]
        by_cases hvu : v 0 = u 0 <;> by_cases hvc : v 0 = c 0 <;> tauto
      have hdisj12 : Disjoint S₁ S₂ := by
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        simp only [S₁, S₂, mem_filter] at hv1 hv2; exact h0 (hv1.2.symm.trans hv2.2)
      have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
        refine Finset.disjoint_left.mpr fun v hv12 hv3 => ?_
        simp only [S₁, S₂, S₃, mem_union, mem_filter] at hv12 hv3
        rcases hv12 with h1 | h2
        · exact hv3.2.1 h1.2
        · exact hv3.2.2 h2.2
      have hcard_split : S.card = S₁.card + S₂.card + S₃.card := by
        conv_lhs => rw [hunion]
        rw [card_union_of_disjoint hdisj12_3, card_union_of_disjoint hdisj12]
      rw [hcard_split]
      congr 1
      · congr 1
        · by_cases hj0 : 0 < j
          · rw [ite_eq_left hj0, ← ih (Fin.tail u) (Fin.tail c) k (j - 1)]
            refine card_bij (fun v _ => Fin.tail v) ?_ ?_ ?_
            · intro v hv
              simp only [S₁, S, mem_filter, mem_inter, mem_sphere] at hv ⊢
              have hk' := hv.1.1; have hj' := hv.1.2
              have hvc : v 0 ≠ c 0 := by rw [hv.2]; exact h0
              rw [hammingDist_eq_tail, ite_eq_left hv.2, zero_add] at hk'
              rw [hammingDist_eq_tail, ite_eq_right hvc] at hj'
              exact ⟨hk', by omega⟩
            · intro v₁ hv₁ v₂ hv₂ ht
              simp only [S₁, mem_filter] at hv₁ hv₂
              rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hv₁.2, hv₂.2, ht]
            · intro w hw
              simp only [mem_inter, mem_sphere] at hw
              refine ⟨Fin.cons (u 0) w, ?_, Fin.tail_cons _ _⟩
              simp only [S₁, S, mem_filter, mem_inter, mem_sphere, Fin.cons_zero, and_true]
              refine ⟨?_, ?_⟩
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]; exact hw.1
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right h0, Fin.tail_cons]; have := hw.2; omega
          · rw [ite_eq_right hj0]
            apply card_eq_zero.mpr; ext v
            simp only [S₁, S, mem_filter, mem_inter, mem_sphere, notMem_empty, iff_false, not_and]
            intro hS hvu
            have hvc : v 0 ≠ c 0 := by rw [hvu]; exact h0
            have hj' := hS.2; rw [hammingDist_eq_tail, ite_eq_right hvc] at hj'; omega
        · by_cases hk0 : 0 < k
          · rw [ite_eq_left hk0, ← ih (Fin.tail u) (Fin.tail c) (k - 1) j]
            refine card_bij (fun v _ => Fin.tail v) ?_ ?_ ?_
            · intro v hv
              simp only [S₂, S, mem_filter, mem_inter, mem_sphere] at hv ⊢
              have hk' := hv.1.1; have hj' := hv.1.2
              have hvu : v 0 ≠ u 0 := by rw [hv.2]; exact Ne.symm h0
              rw [hammingDist_eq_tail, ite_eq_right hvu] at hk'
              rw [hammingDist_eq_tail, ite_eq_left hv.2, zero_add] at hj'
              exact ⟨by omega, hj'⟩
            · intro v₁ hv₁ v₂ hv₂ ht
              simp only [S₂, mem_filter] at hv₁ hv₂
              rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hv₁.2, hv₂.2, ht]
            · intro w hw
              simp only [mem_inter, mem_sphere] at hw
              refine ⟨Fin.cons (c 0) w, ?_, Fin.tail_cons _ _⟩
              simp only [S₂, S, mem_filter, mem_inter, mem_sphere, Fin.cons_zero, and_true]
              refine ⟨?_, ?_⟩
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right (Ne.symm h0), Fin.tail_cons]; have := hw.1; omega
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]; exact hw.2
          · rw [ite_eq_right hk0]
            apply card_eq_zero.mpr; ext v
            simp only [S₂, S, mem_filter, mem_inter, mem_sphere, notMem_empty, iff_false, not_and]
            intro hS hvc
            have hvu : v 0 ≠ u 0 := by rw [hvc]; exact Ne.symm h0
            have hk' := hS.1; rw [hammingDist_eq_tail, ite_eq_right hvu] at hk'; omega
      · by_cases hkj : 0 < k ∧ 0 < j
        · rw [ite_eq_left hkj, ← ih (Fin.tail u) (Fin.tail c) (k - 1) (j - 1)]
          have hbij : S₃.card =
              ((univ.filter fun a : Fin q => a ≠ u 0 ∧ a ≠ c 0) ×ˢ
                (sphere (Fin.tail u) (k - 1) ∩ sphere (Fin.tail c) (j - 1))).card := by
            refine card_bij (fun v _ => (v 0, Fin.tail v)) ?_ ?_ ?_
            · intro v hv
              simp only [S₃, S, mem_filter, mem_inter, mem_sphere] at hv
              simp only [mem_product, mem_filter, mem_univ, true_and, mem_inter, mem_sphere]
              have hk' := hv.1.1; have hj' := hv.1.2
              rw [hammingDist_eq_tail, ite_eq_right hv.2.1] at hk'
              rw [hammingDist_eq_tail, ite_eq_right hv.2.2] at hj'
              exact ⟨hv.2, by omega, by omega⟩
            · intro v₁ _ v₂ _ hp
              simp only [Prod.mk.injEq] at hp
              rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hp.1, hp.2]
            · rintro ⟨a, w⟩ haw
              simp only [mem_product, mem_filter, mem_univ, true_and, mem_inter, mem_sphere] at haw
              refine ⟨Fin.cons a w, ?_, by simp⟩
              simp only [S₃, S, mem_filter, mem_inter, mem_sphere, Fin.cons_zero]
              refine ⟨⟨?_, ?_⟩, haw.1⟩
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right haw.1.1, Fin.tail_cons]; have := haw.2.1; omega
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right haw.1.2, Fin.tail_cons]; have := haw.2.2; omega
          rw [hbij, card_product, card_ne_two h0]
        · rw [ite_eq_right hkj]
          apply card_eq_zero.mpr; ext v
          simp only [S₃, S, mem_filter, mem_inter, mem_sphere, notMem_empty, iff_false]
          rintro ⟨hS, hvu, hvc⟩
          have hk' := hS.1; have hj' := hS.2
          rw [hammingDist_eq_tail, ite_eq_right hvu] at hk'
          rw [hammingDist_eq_tail, ite_eq_right hvc] at hj'
          omega


/-- A sum over the code of a function of the distance to `u`, grouped by distance. -/
theorem sum_by_dist {q n : ℕ} (C : Finset (Word q n)) (u : Word q n) (f : ℕ → ℕ) :
    (∑ c ∈ C, f (hammingDist u c)) = ∑ i ∈ range (n + 1), f i * sphereCount C u i := by
  have hbi : C = (range (n + 1)).biUnion fun i => C.filter fun c => hammingDist u c = i := by
    ext c; simp only [mem_biUnion, mem_range, mem_filter]
    constructor
    · intro hc; refine ⟨hammingDist u c, ?_, hc, rfl⟩
      have hle : hammingDist u c ≤ n := by
        simpa using hammingDist_le_card_fintype (x := u) (y := c)
      omega
    · rintro ⟨_, _, hc, _⟩; exact hc
  conv_lhs => rw [hbi]
  rw [sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    have hconst : ∀ c ∈ C.filter (fun c => hammingDist u c = i),
        f (hammingDist u c) = f i := by
      intro c hc; rw [(mem_filter.mp hc).2]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]; rfl
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun c hc1 hc2 =>
      hne ((mem_filter.mp hc1).2.symm.trans (mem_filter.mp hc2).2)

/-- Summing a local inequality over the sphere of radius `k` around `u`. -/
theorem shell_sum {q n : ℕ} (C : Finset (Word q n)) (lam : ℕ → ℕ) (β k : ℕ)
    (hvalid : ∀ v : Word q n, β ≤ ∑ j ∈ range (n + 1), lam j * sphereCount C v j)
    (u : Word q n) :
    β * sphereVol q n k ≤
      ∑ i ∈ range (n + 1),
        (∑ j ∈ range (n + 1), lam j * shellInterVol q n i k j) * sphereCount C u i := by
  have h1 : β * sphereVol q n k ≤
      ∑ v ∈ sphere u k, ∑ j ∈ range (n + 1), lam j * sphereCount C v j := by
    calc β * sphereVol q n k
        = (sphere u k).card * β := by rw [card_sphere u k, mul_comm]
      _ = ∑ _v ∈ sphere u k, β := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ sphere u k, ∑ j ∈ range (n + 1), lam j * sphereCount C v j :=
            sum_le_sum fun v _ => hvalid v
  have h2 : (∑ v ∈ sphere u k, ∑ j ∈ range (n + 1), lam j * sphereCount C v j) =
      ∑ c ∈ C, ∑ j ∈ range (n + 1), lam j * shellInterVol q n (hammingDist u c) k j := by
    rw [sum_comm]
    calc (∑ j ∈ range (n + 1), ∑ v ∈ sphere u k, lam j * sphereCount C v j)
        = ∑ j ∈ range (n + 1), lam j * (∑ v ∈ sphere u k, sphereCount C v j) := by
            refine sum_congr rfl fun j _ => by rw [mul_sum]
      _ = ∑ j ∈ range (n + 1), lam j * (∑ c ∈ C, shellInterVol q n (hammingDist u c) k j) := by
            refine sum_congr rfl fun j _ => congrArg (lam j * ·) ?_
            unfold sphereCount; simp_rw [card_filter]; rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            rw [← card_filter]
            have hf : (sphere u k).filter (fun v => hammingDist v c = j) =
                sphere u k ∩ sphere c j := by
              ext v; simp [mem_sphere]
            rw [hf, card_sphere_inter u c k j]
      _ = ∑ c ∈ C, ∑ j ∈ range (n + 1), lam j * shellInterVol q n (hammingDist u c) k j := by
            simp_rw [mul_sum]; rw [sum_comm]
  rw [h2, sum_by_dist C u (fun i => ∑ j ∈ range (n + 1), lam j * shellInterVol q n i k j)] at h1
  exact h1

/-- The local inequality `r ≤ ∑ i ≤ n, l[i] * A_u(i)` holds at every word `u`. -/
def Valid {q n : ℕ} (C : Finset (Word q n)) (l : List ℕ) (r : ℕ) : Prop :=
  ∀ u : Word q n, r ≤ ∑ i ∈ range (n + 1), l.getD i 0 * sphereCount C u i

/-- A covering of radius `R` has a codeword within distance `R` of every word. -/
theorem valid_cover {q n R : ℕ} {C : Finset (Word q n)} (hC : IsCovering R C) (l : List ℕ)
    (hl : ∀ j ∈ range (R + 1), 1 ≤ l.getD j 0) : Valid C l 1 := by
  intro v
  obtain ⟨c, hc, hd⟩ := hC v
  have hle_n : hammingDist v c ≤ n := by
    simpa using hammingDist_le_card_fintype (x := v) (y := c)
  have hs : 1 ≤ sphereCount C v (hammingDist v c) := by
    unfold sphereCount; exact card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, rfl⟩⟩
  have hl' : 1 ≤ l.getD (hammingDist v c) 0 := hl _ (mem_range.mpr (by omega))
  have hpos : 1 ≤ l.getD (hammingDist v c) 0 * sphereCount C v (hammingDist v c) :=
    Nat.mul_pos hl' hs
  exact hpos.trans
    (single_le_sum (f := fun j => l.getD j 0 * sphereCount C v j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))

/-- Summing a local inequality over the sphere of radius `k` around each word gives a local
inequality; `P` bounds the intersection numbers from above. -/
theorem valid_shell {q n : ℕ} {C : Finset (Word q n)} {l : List ℕ} {r : ℕ} (k : ℕ)
    (P : ℕ → ℕ → ℕ)
    (hP : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1), shellInterVol q n i k j ≤ P i j)
    (h : Valid C l r) (l' : List ℕ) (r' : ℕ) (hr : r' ≤ r * sphereVol q n k)
    (hcheck : ∀ i ∈ range (n + 1), (∑ j ∈ range (n + 1), l.getD j 0 * P i j) ≤ l'.getD i 0) :
    Valid C l' r' := by
  intro u
  refine hr.trans ((shell_sum C (fun j => l.getD j 0) r k h u).trans ?_)
  refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
  exact le_trans (sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hP i hi j hj)) (hcheck i hi)

/-- The two-point counts `twoPtVol q s d k j`, by a recursion on `s` that the kernel evaluates
quickly (used for the tables of intersection numbers). -/
def tp (q d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, j => diffVol q d k j
  | s + 1, k, j =>
      tp q d s k j + (if 0 < k ∧ 0 < j then (q - 1) * tp q d s (k - 1) (j - 1) else 0)

private lemma twoPtVol_zero_same (q d k j : ℕ) : twoPtVol q 0 d k j = diffVol q d k j := by
  unfold twoPtVol
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [sameVol]
    · intro js _ hjs
      simp [sameVol, hjs]
    · intro h; exact absurd (mem_range.mpr (Nat.succ_pos _)) h
  · intro ks _ hks
    refine Finset.sum_eq_zero fun js _ => ?_
    simp [sameVol, hks]
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos _)) h

theorem tp_eq (q d : ℕ) : ∀ s k j, tp q d s k j = twoPtVol q s d k j
  | 0, k, j => (twoPtVol_zero_same q d k j).symm
  | s + 1, k, j => by
      have h1 := tp_eq q d s k j
      have h2 := tp_eq q d s (k - 1) (j - 1)
      simp only [tp, twoPtVol_succ_same, h1, h2]

/-- `valid_shell` with the intersection numbers given as a table `T` (rows `i`, columns `j`). -/
theorem valid_shellT {q n : ℕ} {C : Finset (Word q n)} {l : List ℕ} {r : ℕ} (k : ℕ)
    (T : List (List ℕ))
    (hT : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1),
      tp q i (n - i) k j ≤ (T.getD i []).getD j 0)
    (h : Valid C l r) (l' : List ℕ) (r' : ℕ) (hr : r' ≤ r * sphereVol q n k)
    (hcheck : ∀ i ∈ range (n + 1),
      (∑ j ∈ range (n + 1), l.getD j 0 * (T.getD i []).getD j 0) ≤ l'.getD i 0) :
    Valid C l' r' :=
  valid_shell k (fun i j => (T.getD i []).getD j 0)
    (fun i hi j hj => by
      have h := hT i hi j hj
      rw [tp_eq] at h
      exact h) h l' r' hr hcheck

/-- Averaging a local inequality over all words. -/
theorem lowerBound_of_valid {q n R k : ℕ} (l : List ℕ) (r : ℕ)
    (h : ∀ C : Finset (Word q n), IsCovering R C → Valid C l r)
    (hk : (k - 1) * (∑ i ∈ range (n + 1), l.getD i 0 * sphereVol q n i) < r * q ^ n) :
    LowerBound q n R k := by
  intro C hC
  have hmain := card_mul_ge_of_linear_ineq C (fun i => l.getD i 0) r (h C hC)
  by_contra hlt
  have hle : C.card * (∑ i ∈ range (n + 1), l.getD i 0 * sphereVol q n i) ≤
      (k - 1) * (∑ i ∈ range (n + 1), l.getD i 0 * sphereVol q n i) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### Integer programming over the counts at one word -/

/-- The inequality `c = (row, rhs)` at the count vector `a`: `rhs ≤ ∑ i < m, row[i] * a i`. -/
def Holds (m : ℕ) (a : ℕ → ℕ) (c : List ℕ × ℕ) : Prop :=
  c.2 ≤ ∑ i ∈ range m, c.1.getD i 0 * a i

/-- All inequalities of a list hold at `a`. -/
def AllHold (m : ℕ) (a : ℕ → ℕ) : List (List ℕ × ℕ) → Prop
  | [] => True
  | c :: cs => Holds m a c ∧ AllHold m a cs

/-- Coefficient at `i` of the combination `∑ y_c * row_c`. -/
def combA : List (List ℕ × ℕ) → List ℕ → ℕ → ℕ
  | c :: cs, y :: ys, i => y * c.1.getD i 0 + combA cs ys i
  | _, _, _ => 0

/-- Right side of the combination `∑ y_c * rhs_c`. -/
def combB : List (List ℕ × ℕ) → List ℕ → ℕ
  | c :: cs, y :: ys => y * c.2 + combB cs ys
  | _, _ => 0

theorem comb_le (m : ℕ) (a : ℕ → ℕ) :
    ∀ (cs : List (List ℕ × ℕ)) (ys : List ℕ), AllHold m a cs →
      combB cs ys ≤ ∑ i ∈ range m, combA cs ys i * a i
  | [], ys, _ => by simp [combB]
  | c :: cs, [], _ => by simp [combB]
  | c :: cs, y :: ys, h => by
      have h' : Holds m a c ∧ AllHold m a cs := h
      have ih := comb_le m a cs ys h'.2
      have hc : c.2 ≤ ∑ i ∈ range m, c.1.getD i 0 * a i := h'.1
      calc combB (c :: cs) (y :: ys) = y * c.2 + combB cs ys := rfl
        _ ≤ y * (∑ i ∈ range m, c.1.getD i 0 * a i) + ∑ i ∈ range m, combA cs ys i * a i :=
            Nat.add_le_add (Nat.mul_le_mul_left y hc) ih
        _ = ∑ i ∈ range m, combA (c :: cs) (y :: ys) i * a i := by
            rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            simp only [combA]
            ring

/-- Coefficient at `i` of a combination of bounds `(index, value)` on single counts. -/
def bndA : List (ℕ × ℕ) → List ℕ → ℕ → ℕ
  | p :: ps, z :: zs, i => (if p.1 = i then z else 0) + bndA ps zs i
  | _, _, _ => 0

/-- Right side of a combination of bounds on single counts. -/
def bndB : List (ℕ × ℕ) → List ℕ → ℕ
  | p :: ps, z :: zs => z * p.2 + bndB ps zs
  | _, _ => 0

theorem bnd_lower (m : ℕ) (a : ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (zs : List ℕ), (∀ p ∈ ps, p.1 < m ∧ p.2 ≤ a p.1) →
      bndB ps zs ≤ ∑ i ∈ range m, bndA ps zs i * a i
  | [], zs, _ => by simp [bndB]
  | p :: ps, [], _ => by simp [bndB]
  | p :: ps, z :: zs, h => by
      have hp := h p (by simp)
      have ih := bnd_lower m a ps zs (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
      have hsum : (∑ i ∈ range m, (if p.1 = i then z else 0) * a i) = z * a p.1 := by
        simp [ite_mul, Finset.sum_ite_eq, hp.1]
      calc bndB (p :: ps) (z :: zs) = z * p.2 + bndB ps zs := rfl
        _ ≤ z * a p.1 + ∑ i ∈ range m, bndA ps zs i * a i :=
            Nat.add_le_add (Nat.mul_le_mul_left z hp.2) ih
        _ = ∑ i ∈ range m, bndA (p :: ps) (z :: zs) i * a i := by
            rw [← hsum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            simp only [bndA]
            ring

theorem bnd_upper (m : ℕ) (a : ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (zs : List ℕ), (∀ p ∈ ps, a p.1 ≤ p.2) →
      ∑ i ∈ range m, bndA ps zs i * a i ≤ bndB ps zs
  | [], zs, _ => by simp [bndA]
  | p :: ps, [], _ => by simp [bndA]
  | p :: ps, z :: zs, h => by
      have hp := h p (by simp)
      have ih := bnd_upper m a ps zs (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
      have hsum : (∑ i ∈ range m, (if p.1 = i then z else 0) * a i) ≤ z * a p.1 := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq]
        split_ifs
        · exact le_refl _
        · exact Nat.zero_le _
      calc (∑ i ∈ range m, bndA (p :: ps) (z :: zs) i * a i)
          = (∑ i ∈ range m, (if p.1 = i then z else 0) * a i) +
              ∑ i ∈ range m, bndA ps zs i * a i := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            simp only [bndA]
            ring
        _ ≤ z * a p.1 + bndB ps zs := Nat.add_le_add hsum ih
        _ ≤ z * p.2 + bndB ps zs := Nat.add_le_add_right (Nat.mul_le_mul_left z hp) _
        _ = bndB (p :: ps) (z :: zs) := rfl

/-- A branch-and-bound certificate. A leaf holds a divisor `D` and nonnegative multipliers for the
hypotheses (`ys`), the lower bounds on the path (`zl`) and the upper bounds on the path (`zh`);
`split i t` distinguishes `a i ≤ t` (first subtree) from `t + 1 ≤ a i` (second subtree). -/
inductive BTree where
  | leaf (D : ℕ) (ys zl zh : List ℕ) : BTree
  | split (i t : ℕ) (lo hi : BTree) : BTree

/-- Checks that the tree proves `β ≤ ∑ i < m, mu[i] * a i` from the hypotheses `cs`, the lower
bounds `los` and the upper bounds `his`. -/
def BTree.check (m : ℕ) (cs : List (List ℕ × ℕ)) (mu : List ℕ) (β : ℕ) :
    BTree → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | .leaf D ys zl zh, los, his =>
      (List.range m).all (fun i =>
        decide (combA cs ys i + bndA los zl i ≤ D * mu.getD i 0 + bndA his zh i)) &&
      decide (D * β + bndB his zh < D + combB cs ys + bndB los zl)
  | .split i t lo hi, los, his =>
      decide (i < m) && lo.check m cs mu β los ((i, t) :: his) &&
        hi.check m cs mu β ((i, t + 1) :: los) his

theorem BTree.sound (m : ℕ) (cs : List (List ℕ × ℕ)) (mu : List ℕ) (β : ℕ) (a : ℕ → ℕ)
    (hcs : AllHold m a cs) :
    ∀ (T : BTree) (los his : List (ℕ × ℕ)), T.check m cs mu β los his = true →
      (∀ p ∈ los, p.1 < m ∧ p.2 ≤ a p.1) → (∀ p ∈ his, a p.1 ≤ p.2) →
      β ≤ ∑ i ∈ range m, mu.getD i 0 * a i
  | .leaf D ys zl zh, los, his, hT, hlo, hhi => by
      simp only [BTree.check, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hT
      obtain ⟨h1, h2⟩ := hT
      have hA := comb_le m a cs ys hcs
      have hL := bnd_lower m a los zl hlo
      have hH := bnd_upper m a his zh hhi
      have hsum : (∑ i ∈ range m, combA cs ys i * a i) + (∑ i ∈ range m, bndA los zl i * a i) ≤
          D * (∑ i ∈ range m, mu.getD i 0 * a i) + ∑ i ∈ range m, bndA his zh i * a i := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have hi' := Nat.mul_le_mul_right (a i) (h1 i (mem_range.mp hi))
        calc combA cs ys i * a i + bndA los zl i * a i
            = (combA cs ys i + bndA los zl i) * a i := by ring
          _ ≤ (D * mu.getD i 0 + bndA his zh i) * a i := hi'
          _ = D * (mu.getD i 0 * a i) + bndA his zh i * a i := by ring
      have hlt : D * β < D * ((∑ i ∈ range m, mu.getD i 0 * a i) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hlt' := Nat.lt_of_mul_lt_mul_left hlt
      omega
  | .split i t lo hi, los, his, hT, hlo, hhi => by
      simp only [BTree.check, Bool.and_eq_true, decide_eq_true_eq] at hT
      obtain ⟨⟨him, h1⟩, h2⟩ := hT
      rcases Nat.lt_or_ge t (a i) with hlt | hge
      · refine BTree.sound m cs mu β a hcs hi ((i, t + 1) :: los) his h2 ?_ hhi
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨him, hlt⟩
        · exact hlo p hp'
      · refine BTree.sound m cs mu β a hcs lo los ((i, t) :: his) h1 hlo ?_
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hge
        · exact hhi p hp'

theorem sphereCount_le_sphereVol {q n : ℕ} (C : Finset (Word q n)) (u : Word q n) (i : ℕ) :
    sphereCount C u i ≤ sphereVol q n i := by
  rw [← card_sphere u i]
  unfold sphereCount
  refine Finset.card_le_card fun c hc => ?_
  rw [mem_sphere, hammingDist_comm]
  exact (mem_filter.mp hc).2

/-- An inequality that follows, for natural numbers `a i` bounded by the sphere sizes, from local
inequalities is a local inequality. `his` lists upper bounds `(i, t)` with `|S_i| ≤ t`. -/
theorem valid_tree {q n : ℕ} {C : Finset (Word q n)} (his : List (ℕ × ℕ))
    (hhis : ∀ p ∈ his, sphereVol q n p.1 ≤ p.2) (cs : List (List ℕ × ℕ))
    (hcs : ∀ u : Word q n, AllHold (n + 1) (sphereCount C u) cs) (mu : List ℕ) (β : ℕ)
    (T : BTree) (hT : T.check (n + 1) cs mu β [] his = true) : Valid C mu β := by
  intro u
  refine BTree.sound (n + 1) cs mu β (sphereCount C u) (hcs u) T [] his hT ?_ ?_
  · intro p hp; simp at hp
  · intro p hp
    exact (sphereCount_le_sphereVol C u p.1).trans (hhis p hp)

end LeapsInBounds.Proofs.QaryCoveringShellLP
