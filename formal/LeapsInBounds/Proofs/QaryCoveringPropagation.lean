module

public import LeapsInBounds.Proofs.QaryCoveringSphere
import Mathlib.Tactic

/-!
# Moving lower bounds between covering-code constants

Elementary constructions turn a covering of one length, radius or alphabet into a covering of
another, so a lower bound for one constant gives a lower bound for another:

* `lowerBound_succ_length`: deleting the first coordinate of a covering of length `n + 1` gives a
  covering of length `n` with no more words, so `K_q(n + 1, R) ≥ K_q(n, R)`;
* `lowerBound_of_succ_length`: prefixing each of the `q` symbols to every word of a covering of
  length `n` gives a covering of length `n + 1`, so `K_q(n, R) ≥ ⌈K_q(n + 1, R) / q⌉`;
* `lowerBound_of_succ_succ`: prefixing one fixed symbol gives a covering of length `n + 1` and
  radius `R + 1`, so `K_q(n, R) ≥ K_q(n + 1, R + 1)`;
* `lowerBound_of_succ_radius`: a covering of radius `R` has radius at most `R + 1`, so
  `K_q(n, R) ≥ K_q(n, R + 1)`;
* `lowerBound_of_alphabet`: folding the symbols `q - 1, …, q' - 1` onto `q - 1` maps a `q'`-ary
  covering onto a `q`-ary one without increasing distances, so `K_{q'}(n, R) ≥ K_q(n, R)` for
  `q ≤ q'`.

These are the standard elementary inequalities for covering codes (see G. Cohen, I. Honkala,
S. Litsyn and A. Lobstein, *Covering Codes*, 1997, Chapter 3). The coordinate splitting uses
`QaryCoveringSphere.hammingDist_eq_tail` (after the ternary module of daniel-munro and A. Florath's
CoveringCodes library). Written for the Leaps in Bounds registry by AI agents (Claude).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.QaryCoveringPropagation

open LeapsInBounds.CoveringCode Finset LeapsInBounds.Proofs.QaryCoveringSphere

/-- A lower bound implies every smaller one. -/
theorem lowerBound_mono {q n R k k' : ℕ} (h : LowerBound q n R k) (hk : k' ≤ k) :
    LowerBound q n R k' :=
  fun C hC => hk.trans (h C hC)

/-- `K_q(n + 1, R) ≥ K_q(n, R)`: delete the first coordinate. -/
theorem lowerBound_succ_length {q n R k : ℕ} (hq : 0 < q) (h : LowerBound q n R k) :
    LowerBound q (n + 1) R k := by
  intro C hC
  have hC' : IsCovering R (C.image Fin.tail) := by
    intro x
    obtain ⟨c, hc, hd⟩ := hC (Fin.cons ⟨0, hq⟩ x)
    refine ⟨Fin.tail c, mem_image_of_mem _ hc, ?_⟩
    have := hammingDist_eq_tail (Fin.cons (⟨0, hq⟩ : Fin q) x) c
    rw [Fin.tail_cons] at this
    split_ifs at this <;> omega
  exact (h _ hC').trans card_image_le

/-- `K_q(n, R) ≥ ⌈K_q(n + 1, R) / q⌉`: prefix every symbol to every codeword. -/
theorem lowerBound_of_succ_length {q n R k : ℕ} (hq : 0 < q) (h : LowerBound q (n + 1) R k) :
    LowerBound q n R ((k + q - 1) / q) := by
  intro C hC
  have hD : IsCovering R ((univ ×ˢ C).image fun p : Fin q × (Fin n → Fin q) => (Fin.cons p.1 p.2 : Fin (n + 1) → Fin q)) := by
    intro y
    obtain ⟨c, hc, hd⟩ := hC (Fin.tail y)
    refine ⟨Fin.cons (y 0) c, mem_image.mpr ⟨(y 0, c), mem_product.mpr ⟨mem_univ _, hc⟩, rfl⟩, ?_⟩
    have := hammingDist_eq_tail y (Fin.cons (y 0) c)
    rw [Fin.cons_zero, Fin.tail_cons] at this
    simp only [ite_true] at this
    omega
  have h1 := h _ hD
  have h2 : ((univ ×ˢ C).image fun p : Fin q × (Fin n → Fin q) => (Fin.cons p.1 p.2 : Fin (n + 1) → Fin q)).card ≤
      q * C.card := by
    calc _ ≤ (univ ×ˢ C).card := card_image_le
      _ = q * C.card := by rw [card_product, card_univ, Fintype.card_fin]
  have h3 : k ≤ q * C.card := h1.trans h2
  have h4 : (k + q - 1) / q < C.card + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq, add_mul, one_mul, mul_comm]
    omega
  omega

/-- `K_q(n, R) ≥ K_q(n + 1, R + 1)`: prefix one fixed symbol. -/
theorem lowerBound_of_succ_succ {q n R k : ℕ} (hq : 0 < q) (h : LowerBound q (n + 1) (R + 1) k) :
    LowerBound q n R k := by
  intro C hC
  have hD : IsCovering (R + 1) (C.image (Fin.cons (⟨0, hq⟩ : Fin q))) := by
    intro y
    obtain ⟨c, hc, hd⟩ := hC (Fin.tail y)
    refine ⟨Fin.cons ⟨0, hq⟩ c, mem_image_of_mem _ hc, ?_⟩
    have := hammingDist_eq_tail y (Fin.cons (⟨0, hq⟩ : Fin q) c)
    rw [Fin.tail_cons] at this
    split_ifs at this <;> omega
  exact (h _ hD).trans card_image_le

/-- `K_q(n, R) ≥ K_q(n, R + 1)`: a covering of radius `R` has radius at most `R + 1`. -/
theorem lowerBound_of_succ_radius {q n R k : ℕ} (h : LowerBound q n (R + 1) k) :
    LowerBound q n R k := by
  intro C hC
  exact h C fun x => by
    obtain ⟨c, hc, hd⟩ := hC x
    exact ⟨c, hc, by omega⟩

/-- `K_{q'}(n, R) ≥ K_q(n, R)` for `0 < q ≤ q'`: fold the extra symbols onto `q - 1`. -/
theorem lowerBound_of_alphabet {q q' n R k : ℕ} (hq : 0 < q) (hqq : q ≤ q')
    (h : LowerBound q n R k) : LowerBound q' n R k := by
  intro C hC
  let f : Fin q' → Fin q := fun a => ⟨min a.val (q - 1), by omega⟩
  let g : Fin q → Fin q' := fun a => ⟨a.val, by omega⟩
  have hfg : ∀ a, f (g a) = a := fun a => by
    apply Fin.ext
    simp only [f, g]
    omega
  have hD : IsCovering R (C.image fun c => fun i => f (c i)) := by
    intro x
    obtain ⟨c, hc, hd⟩ := hC fun i => g (x i)
    refine ⟨fun i => f (c i), mem_image_of_mem _ hc, ?_⟩
    calc hammingDist x (fun i => f (c i))
        = hammingDist (fun i => f (g (x i))) (fun i => f (c i)) := by simp only [hfg]
      _ ≤ hammingDist (fun i => g (x i)) c :=
          hammingDist_comp_le_hammingDist (fun _ => f) (x := fun i => g (x i)) (y := c)
      _ ≤ R := hd
  exact (h _ hD).trans card_image_le

end LeapsInBounds.Proofs.QaryCoveringPropagation
