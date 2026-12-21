module

public import LeapsInBounds.Statements.CoveringDesign
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Five blocks for pair coverings above the ratio 5/3

A special case of Mills (1979), as credited via Todorov (1985).
Count incidences as in the Schönheim proof in this repository, but give one
block extra weight. If at most four blocks suffice, every block must miss
a point of degree two. Three such points then force a triangle of blocks
in which each pair of blocks covers all points.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoveringDesignFive

open LeapsInBounds.CoveringDesign Finset

variable {v k : ℕ} {B : Finset (Finset (Fin v))}

/-- Extend pair coverage to equal points as well. -/
private theorem together (hB : IsCovering v k 2 B) (hv : 2 ≤ v) (x y : Fin v) :
    ∃ b ∈ B, x ∈ b ∧ y ∈ b := by
  have pair (z : Fin v) (hxz : x ≠ z) : ∃ b ∈ B, x ∈ b ∧ z ∈ b := by
    obtain ⟨b, hb, sub⟩ := hB.2 {x, z} (card_pair_eq_two_iff.mpr hxz)
    exact ⟨b, hb, sub (by simp), sub (by simp)⟩
  by_cases h : x = y
  · obtain ⟨z, _, hz⟩ := exists_mem_ne (s := (univ : Finset (Fin v))) (by simpa using (show 1 < v from hv)) x
    obtain ⟨b, hb, hx, _⟩ := pair z hz.symm
    exact ⟨b, hb, hx, h ▸ hx⟩
  · exact pair y h

/-- A single block through a point would have to contain the whole ground set. -/
theorem degree_ge_two (hB : IsCovering v k 2 B) (hk : k < v) (hv : 2 ≤ v)
    (x : Fin v) : 2 ≤ (B.filter (x ∈ ·)).card := by
  obtain ⟨a, ha, hxa, _⟩ := together hB hv x x
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card
    (show a.card < (univ : Finset (Fin v)).card by simpa [hB.1 a ha] using hk)
  obtain ⟨b, hb, hxb, hyb⟩ := together hB hv x y
  exact one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩,
    fun e => hy (e.symm ▸ hyb)⟩

/-- Otherwise counting the incidences of block a twice gives at least three
incidences per point and at most five blocks' worth in total. -/
private theorem low_outside (hB : IsCovering v k 2 B) (hk : k < v) (hv : 2 ≤ v)
    (hr : 5 * k < 3 * v) (hfew : B.card ≤ 4) (a : Finset (Fin v)) (ha : a ∈ B) :
    ∃ x : Fin v, x ∉ a ∧ (B.filter (x ∈ ·)).card = 2 := by
  by_contra hn
  have hpt (x : Fin v) (_ : x ∈ (univ : Finset (Fin v))) :
      3 ≤ (B.filter (x ∈ ·)).card + (if x ∈ a then 1 else 0) := by
    have h := degree_ge_two hB hk hv x
    split
    · omega
    · rename_i hx
      have hne : (B.filter (x ∈ ·)).card ≠ 2 := fun e => hn ⟨x, hx, e⟩
      omega
  have col (b : Finset (Fin v)) (hb : b ∈ B) :
      ∑ x : Fin v, (if x ∈ b then 1 else 0 : ℕ) = k := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (subset_univ b), hB.1 b hb]
  have total : ∑ x : Fin v, (B.filter (x ∈ ·)).card = B.card * k := by
    simp only [card_filter]
    rw [sum_comm, sum_congr rfl col, sum_const, smul_eq_mul]
  have h := sum_le_sum hpt
  rw [sum_add_distrib, total, col a ha, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h
  have := Nat.mul_le_mul_right k hfew
  omega

/-- At a point of degree two the two incident blocks cover every point. -/
theorem full_union (hB : IsCovering v k 2 B) (hv : 2 ≤ v)
    {x : Fin v} (hx : (B.filter (x ∈ ·)).card = 2)
    {a b : Finset (Fin v)} (ha : a ∈ B) (hb : b ∈ B) (hxa : x ∈ a) (hxb : x ∈ b)
    (hne : a ≠ b) : a ∪ b = univ := by
  have heq : ({a, b} : Finset _) = B.filter (x ∈ ·) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨ha, hxa⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb, hxb⟩))
    · rw [hx, card_pair_eq_two_iff.mpr hne]
  apply eq_univ_of_forall
  intro y
  obtain ⟨c, hc, hxc, hyc⟩ := together hB hv x y
  have h : c ∈ B.filter (x ∈ ·) := mem_filter.mpr ⟨hc, hxc⟩
  rw [← heq, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact mem_union_left _ hyc
  · exact mem_union_right _ hyc

/-- All points of degree two lie in a common block. Otherwise three
degree-two points force three blocks with pairwise full unions. -/
theorem centre (hB : IsCovering v k 2 B) (hv : 2 ≤ v) (hr : 3 * k < 2 * v) :
    ∃ a ∈ B, ∀ x : Fin v, (B.filter (x ∈ ·)).card = 2 → x ∈ a := by
  by_contra hn
  have low (a : Finset (Fin v)) (ha : a ∈ B) :
      ∃ x : Fin v, x ∉ a ∧ (B.filter (x ∈ ·)).card = 2 := by
    by_contra h
    refine hn ⟨a, ha, ?_⟩
    intro x hx
    by_contra hxa
    exact h ⟨x, hxa, hx⟩
  -- Start with any block and obtain a point x of degree two.
  let p : Fin v := ⟨0, by omega⟩
  obtain ⟨d, hd, _⟩ := together hB hv p p
  obtain ⟨x, _, hx⟩ := low d hd
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (B.filter (x ∈ ·)).card by omega)
  obtain ⟨haB, hxa⟩ := mem_filter.mp ha
  obtain ⟨hbB, hxb⟩ := mem_filter.mp hb
  have ab := full_union hB hv hx haB hbB hxa hxb hab
  -- Pick degree-two points on opposite sides of a and b. Any block c
  -- joining them completes a triangle with a and b.
  obtain ⟨y, hya, hy⟩ := low a haB
  obtain ⟨z, hzb, hz⟩ := low b hbB
  have hyb := (mem_union.mp (show y ∈ a ∪ b by rw [ab]; simp)).resolve_left hya
  have hza := (mem_union.mp (show z ∈ a ∪ b by rw [ab]; simp)).resolve_right hzb
  obtain ⟨c, hcB, hyc, hzc⟩ := together hB hv y z
  have bc := full_union hB hv hy hbB hcB hyb hyc (fun e => hzb (e.symm ▸ hzc))
  have ac := full_union hB hv hz haB hcB hza hzc (fun e => hya (e.symm ▸ hyc))
  -- The points missed by c are in the intersection of a and b.
  have all : (a ∩ b) ∪ c = univ := by
    rw [inter_union_distrib_right, ac, bc, inter_self]
  have h₁ := card_union_add_card_inter a b
  have h₂ := card_union_le (a ∩ b) c
  rw [ab, card_univ, Fintype.card_fin, hB.1 a haB, hB.1 b hbB] at h₁
  rw [all, card_univ, Fintype.card_fin, hB.1 c hcB] at h₂
  omega

/-- Mills's strict threshold for excluding at most four blocks in a pair covering. -/
theorem lowerBound_five (hk : 2 ≤ k) (hkv : k < v) (hr : 5 * k < 3 * v) :
    LowerBound v k 2 5 := by
  intro B hB
  by_contra h
  have hv : 2 ≤ v := by omega
  have low := low_outside hB hkv hv hr (by omega)
  obtain ⟨a, ha, hc⟩ := centre hB hv (by omega)
  obtain ⟨x, hxa, hx⟩ := low a ha
  exact hxa (hc x hx)

theorem lower_7_4_2 : LowerBound 7 4 2 5 :=
  lowerBound_five (by decide) (by decide) (by decide)

theorem lower_9_5_2 : LowerBound 9 5 2 5 :=
  lowerBound_five (by decide) (by decide) (by decide)

theorem lower_12_7_2 : LowerBound 12 7 2 5 :=
  lowerBound_five (by decide) (by decide) (by decide)

theorem lower_14_8_2 : LowerBound 14 8 2 5 :=
  lowerBound_five (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.CoveringDesignFive
