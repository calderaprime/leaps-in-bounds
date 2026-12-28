module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Tactic

/-!
# Coverings with fewer than `q²` words: one unit of distance per pair of coordinates

Split the coordinates into consecutive pairs. Fewer than `q²` words leave some
pattern of each pair unused, so the word that takes an unused pattern on every
pair differs from each codeword in at least one coordinate of every pair: it is
at distance at least `⌊n / 2⌋` from the code. Hence a `q`-ary code of length
`n ≥ 2R + 2` and covering radius `R` has at least `q²` words.

For `q = 2` this is `K₂(2R + 2, R) ≥ 4`, the lower half of `K₂(2R + 2, R) = 4`
(G. D. Cohen, A. C. Lobstein and N. J. A. Sloane, *Further results on the
covering radius of codes*, IEEE Trans. Inform. Theory 32 (1986) 680–694; the
upper half is the code `{0ⁿ, 1ⁿ, 0^{R+1}1^{R+1}, 1^{R+1}0^{R+1}}`). The proof
here is the elementary pigeonhole argument above, by induction on `n` in steps
of two. The splitting of the Hamming distance at the first coordinate follows
`TernaryCoveringSphere.hammingDist_eq_tail` (after A. Florath's CoveringCodes
library), written here for any alphabet.

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringPairs

open LeapsInBounds.CoveringCode Finset

/-- The Hamming distance splits off the first coordinate. -/
public theorem hammingDist_cons {α : Type*} [DecidableEq α] {n : ℕ} (a b : α)
    (x y : Fin n → α) :
    hammingDist (Fin.cons a x : Fin (n + 1) → α) (Fin.cons b y) =
      (if a = b then 0 else 1) + hammingDist x y := by
  unfold hammingDist
  rw [Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ, ne_eq]
  split_ifs <;> simp_all

/-- Fewer than `q²` words of length `n` leave a word at distance at least
`⌊n / 2⌋` from each of them. -/
public theorem exists_far (q : ℕ) : ∀ (n : ℕ) (C : Finset (Fin n → Fin q)),
    C.card < q ^ 2 → ∃ x : Fin n → Fin q, ∀ c ∈ C, n / 2 ≤ hammingDist x c
  | 0, _, _ => ⟨Fin.elim0, fun _ _ => by simp⟩
  | 1, C, h => by
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at h
      · exact hq
    exact ⟨fun _ => ⟨0, hq⟩, fun _ _ => by simp⟩
  | n + 2, C, h => by
    classical
    -- the pattern of a word on its first two coordinates
    let f : (Fin (n + 2) → Fin q) → Fin q × Fin q := fun c => (c 0, Fin.tail c 0)
    -- some pattern is unused
    have hmiss : ∃ p : Fin q × Fin q, p ∉ C.image f := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      have huniv : C.image f = univ := eq_univ_of_forall hall
      have h1 := card_image_le (s := C) (f := f)
      rw [huniv, card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      rw [sq] at h
      omega
    obtain ⟨p, hp⟩ := hmiss
    -- the tails of the codewords
    let g : (Fin (n + 2) → Fin q) → (Fin n → Fin q) := fun c => Fin.tail (Fin.tail c)
    have hT : (C.image g).card < q ^ 2 := lt_of_le_of_lt card_image_le h
    obtain ⟨y, hy⟩ := exists_far q n (C.image g) hT
    refine ⟨Fin.cons p.1 (Fin.cons p.2 y), fun c hc => ?_⟩
    have hcy := hy (g c) (mem_image_of_mem g hc)
    have hne : f c ≠ p := fun e => hp (mem_image.mpr ⟨c, hc, e⟩)
    have hsplit : hammingDist (Fin.cons p.1 (Fin.cons p.2 y) : Fin (n + 2) → Fin q) c =
        (if p.1 = c 0 then 0 else 1) + ((if p.2 = Fin.tail c 0 then 0 else 1) +
          hammingDist y (g c)) := by
      conv_lhs => rw [← Fin.cons_self_tail c, ← Fin.cons_self_tail (Fin.tail c)]
      rw [hammingDist_cons, hammingDist_cons]
    rw [hsplit]
    have hpair : ¬ (p.1 = c 0 ∧ p.2 = Fin.tail c 0) := by
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext h1.symm h2.symm)
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hdiv]
    by_cases h1 : p.1 = c 0
    · have h2 : ¬ p.2 = Fin.tail c 0 := fun h2 => hpair ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      split_ifs <;> omega

/-- A `q`-ary code of length `n ≥ 2R + 2` and covering radius `R` has at least
`q²` words. -/
public theorem lowerBound_pairs {q n R : ℕ} (h : 2 * R + 2 ≤ n) : LowerBound q n R (q ^ 2) := by
  intro C hC
  by_contra hlt
  obtain ⟨x, hx⟩ := exists_far q n C (Nat.lt_of_not_le hlt)
  obtain ⟨c, hc, hd⟩ := hC x
  have := hx c hc
  omega

/-- `K₂(4, 1) ≥ 4` (control: already verified, `BinaryCoveringFour`). -/
public theorem lower_4_1 : LowerBound 2 4 1 4 := lowerBound_pairs (by norm_num)

/-- `K₃(4, 1) ≥ 9` (control: already verified, `TernaryCoveringSphere`). -/
public theorem lower3_4_1 : LowerBound 3 4 1 9 := lowerBound_pairs (by norm_num)

/-- `K₂(6, 2) ≥ 4`. -/
public theorem lower_6_2 : LowerBound 2 6 2 4 := lowerBound_pairs (by norm_num)

/-- `K₂(8, 3) ≥ 4`. -/
public theorem lower_8_3 : LowerBound 2 8 3 4 := lowerBound_pairs (by norm_num)

/-- `K₂(10, 4) ≥ 4`. -/
public theorem lower_10_4 : LowerBound 2 10 4 4 := lowerBound_pairs (by norm_num)

/-- `K₂(12, 5) ≥ 4`. -/
public theorem lower_12_5 : LowerBound 2 12 5 4 := lowerBound_pairs (by norm_num)

/-- `K₂(14, 6) ≥ 4`. -/
public theorem lower_14_6 : LowerBound 2 14 6 4 := lowerBound_pairs (by norm_num)

/-- `K₂(16, 7) ≥ 4`. -/
public theorem lower_16_7 : LowerBound 2 16 7 4 := lowerBound_pairs (by norm_num)

/-- `K₂(18, 8) ≥ 4`. -/
public theorem lower_18_8 : LowerBound 2 18 8 4 := lowerBound_pairs (by norm_num)

/-- `K₂(20, 9) ≥ 4`. -/
public theorem lower_20_9 : LowerBound 2 20 9 4 := lowerBound_pairs (by norm_num)

/-- `K₂(22, 10) ≥ 4`. -/
public theorem lower_22_10 : LowerBound 2 22 10 4 := lowerBound_pairs (by norm_num)

end LeapsInBounds.Proofs.QaryCoveringPairs
