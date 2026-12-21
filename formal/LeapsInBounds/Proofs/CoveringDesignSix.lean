module

public import LeapsInBounds.Proofs.CoveringDesignFive
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Six blocks for pair coverings above the ratio 9/5

This proves the six-block lower bound attributed in the catalogue to
Stanton, Kalbfleisch and Mullin (1970), via Todorov (1985). The argument
extends the degree-two analysis used in the five-block proof. Above the
threshold the two incident blocks of every degree-two point have a
common centre. Counting how much of that block its partners can cover
excludes a family of at most five blocks.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoveringDesignSix

open LeapsInBounds.CoveringDesign Finset CoveringDesignFive

variable {v k : ℕ}

/-- Count incidences with the points in a designated set. -/
private theorem incidences (A : Finset (Fin v)) (P : Finset (Finset (Fin v))) (j : ℕ)
    (h : ∀ b ∈ P, (A ∩ b).card = j) :
    ∑ x ∈ A, (P.filter (x ∈ ·)).card = P.card * j := by
  have col (b : Finset (Fin v)) (hb : b ∈ P) :
      ∑ x ∈ A, (if x ∈ b then 1 else 0 : ℕ) = j := by
    rw [← card_filter, filter_mem_eq_inter, h b hb]
  simp only [card_filter]
  rw [sum_comm, sum_congr rfl col, sum_const, smul_eq_mul]

/-- If 5v > 9k, at least six blocks are needed to cover every pair. -/
theorem lowerBound_six (hk : 2 ≤ k) (hkv : k < v) (hr : 9 * k < 5 * v) :
    LowerBound v k 2 6 := by
  intro B hB
  by_contra h
  have hfew : B.card ≤ 5 := by omega
  have hv : 2 ≤ v := by omega
  obtain ⟨a, ha, hc⟩ := centre hB hv (by omega)
  have ha' := hB.1 a ha
  -- A partner b is a different block whose union with a covers all points.
  let P := (B.erase a).filter (fun b => a ∪ b = univ)
  have hP : P ⊆ B.erase a := filter_subset _ _
  have hsize : P.card ≤ 4 := by
    have h₁ := card_le_card hP
    rw [card_erase_of_mem ha] at h₁
    omega
  have cap : ∑ x ∈ a, (P.filter (x ∈ ·)).card = P.card * (2 * k - v) := by
    apply incidences
    intro b hb
    obtain ⟨hb', hu⟩ := mem_filter.mp hb
    have he := card_union_add_card_inter a b
    rw [hu, card_univ, Fintype.card_fin, ha', hB.1 b (mem_erase.mp hb').2] at he
    omega
  -- Each point of degree two contributes a partner incidence in a.
  have hits (x : Fin v) (hx : (B.filter (x ∈ ·)).card = 2) :
      1 ≤ (P.filter (x ∈ ·)).card := by
    have hxa := hc x hx
    obtain ⟨b, hb, hne⟩ := exists_mem_ne (s := B.filter (x ∈ ·)) (by omega) a
    obtain ⟨hbB, hxb⟩ := mem_filter.mp hb
    have hu := full_union hB hv hx ha hbB hxa hxb hne.symm
    exact card_pos.mpr ⟨b, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hbB⟩, hu⟩, hxb⟩⟩
  -- Adding these incidences gives at least three per point. Two partners
  -- would account for at most 2(2k - v), too few to achieve this.
  have many : 3 ≤ P.card := by
    have hpt (x : Fin v) (_ : x ∈ (univ : Finset (Fin v))) :
        3 ≤ (B.filter (x ∈ ·)).card + (if x ∈ a then (P.filter (x ∈ ·)).card else 0) := by
      by_cases hx : (B.filter (x ∈ ·)).card = 2
      · rw [ite_eq_left (hc x hx), hx]
        have := hits x hx
        omega
      · have := degree_ge_two hB hkv hv x
        omega
    have total := incidences univ B k (by
      intro b hb
      rw [inter_eq_right.mpr (subset_univ b), hB.1 b hb])
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, total, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (subset_univ a), cap, sum_const, smul_eq_mul,
      card_univ, Fintype.card_fin] at hs
    by_contra hn
    have h₁ := Nat.mul_le_mul_right k hfew
    have h₂ := Nat.mul_le_mul_right (2 * k - v) (show P.card ≤ 2 by omega)
    omega
  -- With at least three partners, at most one other block is left besides a.
  -- A point of a missed by the partners could then have degree at most two.
  have cover (x : Fin v) (_ : x ∈ a) : 1 ≤ (P.filter (x ∈ ·)).card := by
    by_contra hn
    have disj : Disjoint P (B.filter (x ∈ ·)) := by
      apply disjoint_left.mpr
      intro b hb hxb
      exact hn (card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, (mem_filter.mp hxb).2⟩⟩)
    have h₁ := card_le_card (union_subset (hP.trans (erase_subset a B))
      (show B.filter (x ∈ ·) ⊆ B from filter_subset _ _))
    rw [card_union_of_disjoint disj] at h₁
    have h₂ := degree_ge_two hB hkv hv x
    exact hn (hits x (by omega))
  -- Even four partners cover at most 4(2k - v) < k points of a.
  have hs := sum_le_sum cover
  rw [cap, sum_const, smul_eq_mul, Nat.mul_one, ha'] at hs
  have := Nat.mul_le_mul_right (2 * k - v) hsize
  omega

theorem lower_11_6_2 : LowerBound 11 6 2 6 :=
  lowerBound_six (by decide) (by decide) (by decide)

theorem lower_13_7_2 : LowerBound 13 7 2 6 :=
  lowerBound_six (by decide) (by decide) (by decide)

theorem lower_15_8_2 : LowerBound 15 8 2 6 :=
  lowerBound_six (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.CoveringDesignSix
