module

public import LeapsInBounds.Statements.CoveringCode
import LeapsInBounds.Proofs.QaryCoveringLengthThree
import Mathlib.Tactic

/-!
# Large covering radius over `q` symbols: a greedy transversal and concatenation

**Radius `n - 2`.** A word `x` is at distance at least `n - 1` from a codeword
when they agree in at most one coordinate. Choose `x` column by column: let `U`
be the codewords that already agree with `x` once. In the next column the
symbols used by `U` are forbidden, so at least `q - |U|` symbols remain, and
the least used of them is used by at most `⌊(M - |U|) / (q - |U|)⌋` codewords
(`M` = number of codewords). Taking it, `U` grows by at most that much. If the
resulting sequence `u₀ = 0`, `u_{d+1} = u_d + ⌊(M - u_d)/(q - u_d)⌋` stays below `q`
for the first `n` columns, then `x` exists and `K_q(n, n - 2) > M`
(`lowerBound_greedy`). This is a greedy version of the partition-matrix
transversals of W. Haas, I. Halupczok and J.-C. Schlage-Puchta (*Lower bounds
for q-ary codes with large covering radius*, Electron. J. Combin. 16 (2009)
#R133, Theorem 2), in the spirit of Rodemich's bound `K_q(n, n - 2) ≥ q²/(n - 1)`;
for `n = 3` it reproduces `K₄(3, 1) ≥ 8` and `K₅(3, 1) ≥ 13`.

**Concatenation.** If `K_q(n₁, R₁) ≥ k` and `K_q(n₂, R₂) ≥ k`, a code with fewer
than `k` words leaves, on each block of coordinates, a word farther than `Rᵢ`
from every projected codeword; the concatenation is farther than
`R₁ + R₂ + 1`, so `K_q(n₁ + n₂, R₁ + R₂ + 1) ≥ k` (`lowerBound_append`).

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGreedy

open LeapsInBounds.CoveringCode Finset

/-! ## Weakening and concatenation -/

public theorem lb_mono {q n R k k' : ℕ} (h : LowerBound q n R k) (hk : k' ≤ k) :
    LowerBound q n R k' := fun C hC => hk.trans (h C hC)

/-- The Hamming distance splits over a block decomposition of the coordinates. -/
public theorem hammingDist_split {α : Type*} [DecidableEq α] {n₁ n₂ : ℕ}
    (x c : Fin (n₁ + n₂) → α) :
    hammingDist x c = hammingDist (fun i => x (Fin.castAdd n₂ i)) (fun i => c (Fin.castAdd n₂ i)) +
      hammingDist (fun i => x (Fin.natAdd n₁ i)) (fun i => c (Fin.natAdd n₁ i)) := by
  unfold hammingDist
  rw [card_filter, card_filter, card_filter, Fin.sum_univ_add]

/-- Concatenation: `K_q(n₁ + n₂, R₁ + R₂ + 1) ≥ min (K_q(n₁, R₁), K_q(n₂, R₂))`. -/
public theorem lowerBound_append {q n₁ n₂ R₁ R₂ k : ℕ} (h₁ : LowerBound q n₁ R₁ k)
    (h₂ : LowerBound q n₂ R₂ k) : LowerBound q (n₁ + n₂) (R₁ + R₂ + 1) k := by
  classical
  intro C hC
  by_contra hlt
  have hlt' : C.card < k := Nat.lt_of_not_le hlt
  have hn₁ : ¬ IsCovering R₁ (C.image fun c => fun i : Fin n₁ => c (Fin.castAdd n₂ i)) := fun h => by
    have h1 := h₁ _ h
    have h2 := card_image_le (s := C) (f := fun c => fun i : Fin n₁ => c (Fin.castAdd n₂ i))
    omega
  have hn₂ : ¬ IsCovering R₂ (C.image fun c => fun i : Fin n₂ => c (Fin.natAdd n₁ i)) := fun h => by
    have h1 := h₂ _ h
    have h2 := card_image_le (s := C) (f := fun c => fun i : Fin n₂ => c (Fin.natAdd n₁ i))
    omega
  simp only [IsCovering, not_forall, not_exists, not_and, not_le] at hn₁ hn₂
  obtain ⟨y₁, hy₁⟩ := hn₁
  obtain ⟨y₂, hy₂⟩ := hn₂
  obtain ⟨c, hc, hd⟩ := hC (Fin.append y₁ y₂)
  rw [hammingDist_split] at hd
  simp only [Fin.append_left, Fin.append_right] at hd
  have d₁ : R₁ < hammingDist (fun i => y₁ i) (fun i => c (Fin.castAdd n₂ i)) := hy₁ _ (mem_image_of_mem _ hc)
  have d₂ : R₂ < hammingDist (fun i => y₂ i) (fun i => c (Fin.natAdd n₁ i)) := hy₂ _ (mem_image_of_mem _ hc)
  omega

/-! ## The greedy transversal for radius `n - 2` -/

/-- One greedy step: `u + ⌊(M - u)/(q - u)⌋`. -/
@[expose] public def gstep (q M u : ℕ) : ℕ := u + (M - u) / (q - u)

/-- The greedy bound on the number of codewords already agreeing once. -/
@[expose] public def gseq (q M : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => gstep q M (gseq q M d)

public theorem gstep_mono {q M u v : ℕ} (huv : u ≤ v) (hv : v < q) : gstep q M u ≤ gstep q M v := by
  unfold gstep
  rcases Nat.lt_or_ge M q with hM | hM
  · have h1 : (M - u) / (q - u) = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (M - v) / (q - v) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · have e1 : M - u = (M - q) + (q - u) := by omega
    have e2 : M - v = (M - q) + (q - v) := by omega
    rw [e1, e2, Nat.add_div_right _ (by omega : 0 < q - u), Nat.add_div_right _ (by omega : 0 < q - v)]
    have := Nat.div_le_div_left (a := M - q) (by omega : q - v ≤ q - u) (by omega : 0 < q - v)
    omega

/-- Agreements of `x` with `c` among the first `d` coordinates. -/
@[expose] public def agr {q n : ℕ} (x c : Fin n → Fin q) (d : ℕ) : ℕ :=
  (univ.filter fun i : Fin n => i.val < d ∧ x i = c i).card

public theorem agr_zero {q n : ℕ} (x c : Fin n → Fin q) : agr x c 0 = 0 := by
  simp [agr]

public theorem agr_succ {q n d : ℕ} (hd : d < n) (x c : Fin n → Fin q) (a : Fin q) :
    agr (Function.update x ⟨d, hd⟩ a) c (d + 1) = agr x c d + (if a = c ⟨d, hd⟩ then 1 else 0) := by
  classical
  unfold agr
  set j : Fin n := ⟨d, hd⟩
  have hS : (univ.filter fun i : Fin n => i.val < d + 1 ∧ Function.update x j a i = c i) =
      (univ.filter fun i : Fin n => i.val < d ∧ x i = c i) ∪
        (if a = c j then {j} else ∅) := by
    ext i
    by_cases hij : i = j
    · subst hij
      by_cases hac : a = c j <;> simp [j, hac]
    · have hv : i.val ≠ d := fun h => hij (Fin.ext h)
      have hx : Function.update x j a i = x i := Function.update_of_ne hij _ _
      split_ifs <;> simp [hij] <;> omega
  rw [hS]
  split_ifs with hac
  · rw [card_union_of_disjoint]
    · simp
    · rw [disjoint_singleton_right]
      simp [j]
  · simp

/-- The greedy invariant after `d` columns. -/
public theorem greedy_step {q n M : ℕ} (C : Finset (Fin n → Fin q)) (hM : C.card ≤ M)
    (h : ∀ d < n, gseq q M d < q) :
    ∀ d ≤ n, ∃ x : Fin n → Fin q, (∀ c ∈ C, agr x c d ≤ 1) ∧
      (C.filter fun c => 1 ≤ agr x c d).card ≤ gseq q M d := by
  classical
  intro d
  induction d with
  | zero =>
    intro hn
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨Fin.elim0, fun c _ => by simp [agr_zero], by simp [agr_zero, gseq]⟩
    · have hq : 0 < q := by have := h 0 (by omega); simpa [gseq] using this
      exact ⟨fun _ => ⟨0, hq⟩, fun c _ => by simp [agr_zero], by simp [agr_zero, gseq]⟩
  | succ d ih =>
    intro hdn
    obtain ⟨x, hx1, hxU⟩ := ih (by omega)
    have hd : d < n := by omega
    set j : Fin n := ⟨d, hd⟩ with hj
    set U := C.filter fun c => 1 ≤ agr x c d with hU
    have hUq : U.card < q := lt_of_le_of_lt hxU (h d hd)
    set A := (univ : Finset (Fin q)).filter fun a => ∀ c ∈ U, c j ≠ a with hA
    have hAcard : q - U.card ≤ A.card := by
      have hsub : (univ : Finset (Fin q)) \ A ⊆ U.image fun c => c j := by
        intro a ha
        simp only [mem_sdiff, mem_univ, true_and, hA, mem_filter, not_forall, not_not] at ha
        obtain ⟨c, hc, hca⟩ := ha
        exact mem_image.mpr ⟨c, hc, hca⟩
      have h1 := (card_le_card hsub).trans card_image_le
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin] at h1
      omega
    have hAne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, haA, hamin⟩ := exists_min_image A (fun a => (C.filter fun c => c j = a).card) hAne
    -- codewords whose symbol at `j` is allowed are not in `U`
    have hfib : ∑ b ∈ A, (C.filter fun c => c j = b).card ≤ C.card - U.card := by
      have hsum : (C.filter fun c => c j ∈ A).card = ∑ b ∈ A, (C.filter fun c => c j = b).card := by
        rw [card_eq_sum_card_fiberwise (f := fun c => c j) (s := C.filter fun c => c j ∈ A) (t := A)
          (by intro c hc; simp only [coe_filter, Set.mem_ofPred_eq, mem_coe] at hc ⊢; exact hc.2)]
        refine sum_congr rfl fun b hb => ?_
        rw [filter_filter]
        congr 1
        ext c
        simp only [mem_filter]
        constructor
        · rintro ⟨hc, -, hcb⟩
          exact ⟨hc, hcb⟩
        · rintro ⟨hc, hcb⟩
          exact ⟨hc, hcb ▸ hb, hcb⟩
      rw [← hsum]
      have hsub : (C.filter fun c => c j ∈ A) ⊆ C \ U := by
        intro c hc
        simp only [mem_filter] at hc
        refine mem_sdiff.mpr ⟨hc.1, fun hcU => ?_⟩
        exact (mem_filter.mp hc.2).2 c hcU rfl
      have := card_le_card hsub
      rwa [card_sdiff_of_subset (filter_subset _ _)] at this
    have hBa : A.card * (C.filter fun c => c j = a).card ≤ C.card - U.card := by
      have := card_nsmul_le_sum A (fun b => (C.filter fun c => c j = b).card) _ hamin
      rw [smul_eq_mul] at this
      exact this.trans hfib
    have hBa' : (C.filter fun c => c j = a).card ≤ (M - U.card) / (q - U.card) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : (q - U.card) * (C.filter fun c => c j = a).card ≤ A.card * (C.filter fun c => c j = a).card :=
        Nat.mul_le_mul_right _ hAcard
      rw [mul_comm]
      omega
    refine ⟨Function.update x j a, fun c hc => ?_, ?_⟩
    · rw [hj, agr_succ hd]
      split_ifs with hac
      · -- `c` agrees with `x` at `j`, so it was not in `U`
        have hcU : c ∉ U := fun hcU => (mem_filter.mp haA).2 c hcU hac.symm
        have : ¬ 1 ≤ agr x c d := fun h1 => hcU (mem_filter.mpr ⟨hc, h1⟩)
        omega
      · simpa using hx1 c hc
    · have hsub : (C.filter fun c => 1 ≤ agr (Function.update x j a) c (d + 1)) ⊆
          U ∪ C.filter fun c => c j = a := by
        intro c hc
        simp only [mem_filter] at hc
        rw [hj, agr_succ hd] at hc
        simp only [mem_union, mem_filter, hU]
        split_ifs at hc with hac
        · exact Or.inr ⟨hc.1, hac.symm⟩
        · exact Or.inl ⟨hc.1, by simpa using hc.2⟩
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : gstep q M U.card ≤ gstep q M (gseq q M d) := gstep_mono hxU (h d hd)
      simp only [gseq]
      unfold gstep at h2 ⊢
      omega

/-- If the greedy bound stays below `q` for `n` columns, `K_q(n, n - 2) ≥ M + 1`. -/
public theorem lowerBound_greedy {q n R M : ℕ} (hR : R + 2 = n) (h : ∀ d < n, gseq q M d < q) :
    LowerBound q n R (M + 1) := by
  classical
  intro C hC
  by_contra hlt
  obtain ⟨x, hx, -⟩ := greedy_step C (by omega) h n le_rfl
  obtain ⟨c, hc, hd⟩ := hC x
  have h1 := hx c hc
  have hagr : agr x c n = (univ.filter fun i : Fin n => x i = c i).card := by
    unfold agr
    congr 1
    ext i
    simp
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = c i)
  rw [card_univ, Fintype.card_fin] at hsum
  have : hammingDist x c = (univ.filter fun i : Fin n => ¬ x i = c i).card := rfl
  omega

/-! ## Instances -/

/-- `K₄(2, 0) ≥ 16` (all words). -/
public theorem lower_4_2_0 : LowerBound 4 2 0 16 := lowerBound_greedy (M := 15) rfl (by decide)
/-- `K₄(3, 1) ≥ 8` (control: Kalbfleisch–Stanton). -/
public theorem lower_4_3_1 : LowerBound 4 3 1 8 := lowerBound_greedy (M := 7) rfl (by decide)
/-- `K₄(4, 2) ≥ 6`. -/
public theorem lower_4_4_2 : LowerBound 4 4 2 6 := lowerBound_greedy (M := 5) rfl (by decide)
/-- `K₅(3, 1) ≥ 11` (the greedy alone; `QaryCoveringLengthThree.lower_5_3_1` gives 13). -/
public theorem greedy_5_3_1 : LowerBound 5 3 1 11 := lowerBound_greedy (M := 10) rfl (by decide)
/-- `K₅(3, 1) ≥ 13` (Kalbfleisch–Stanton, from `QaryCoveringLengthThree`). -/
public theorem lower_5_3_1 : LowerBound 5 3 1 13 := QaryCoveringLengthThree.lower_5_3_1
/-- `K₅(4, 2) ≥ 9`. -/
public theorem lower_5_4_2 : LowerBound 5 4 2 9 := lowerBound_greedy (M := 8) rfl (by decide)
/-- `K₅(5, 3) ≥ 7`. -/
public theorem lower_5_5_3 : LowerBound 5 5 3 7 := lowerBound_greedy (M := 6) rfl (by decide)

/-- `K₄(6, 3) ≥ 8`: `(3, 1) + (3, 1)`. -/
public theorem lower_4_6_3 : LowerBound 4 6 3 8 := lowerBound_append lower_4_3_1 lower_4_3_1
/-- `K₄(7, 4) ≥ 6`: `(3, 1) + (4, 2)`. -/
public theorem lower_4_7_4 : LowerBound 4 7 4 6 :=
  lowerBound_append (lb_mono lower_4_3_1 (by norm_num)) lower_4_4_2
/-- `K₄(8, 5) ≥ 6`: `(4, 2) + (4, 2)`. -/
public theorem lower_4_8_5 : LowerBound 4 8 5 6 := lowerBound_append lower_4_4_2 lower_4_4_2
/-- `K₄(9, 5) ≥ 8`: `(3, 1) + (6, 3)`. -/
public theorem lower_4_9_5 : LowerBound 4 9 5 8 := lowerBound_append lower_4_3_1 lower_4_6_3
/-- `K₄(10, 6) ≥ 6`: `(2, 0) + (8, 5)`. -/
public theorem lower_4_10_6 : LowerBound 4 10 6 6 :=
  lowerBound_append (lb_mono lower_4_2_0 (by norm_num)) lower_4_8_5
/-- `K₄(11, 7) ≥ 6`: `(3, 1) + (8, 5)`. -/
public theorem lower_4_11_7 : LowerBound 4 11 7 6 :=
  lowerBound_append (lb_mono lower_4_3_1 (by norm_num)) lower_4_8_5
/-- `K₅(7, 4) ≥ 9`: `(3, 1) + (4, 2)`. -/
public theorem lower_5_7_4 : LowerBound 5 7 4 9 :=
  lowerBound_append (lb_mono lower_5_3_1 (by norm_num)) lower_5_4_2
/-- `K₅(8, 5) ≥ 9`: `(4, 2) + (4, 2)`. -/
public theorem lower_5_8_5 : LowerBound 5 8 5 9 := lowerBound_append lower_5_4_2 lower_5_4_2
/-- `K₅(9, 6) ≥ 7`: `(4, 2) + (5, 3)`. -/
public theorem lower_5_9_6 : LowerBound 5 9 6 7 :=
  lowerBound_append (lb_mono lower_5_4_2 (by norm_num)) lower_5_5_3

end LeapsInBounds.Proofs.QaryCoveringGreedy
