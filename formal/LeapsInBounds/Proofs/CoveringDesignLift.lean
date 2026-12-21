module

public import LeapsInBounds.Proofs.CoveringDesignSix
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred

/-!
# One Schönheim step from any covering lower bound

The incidence count follows `CoveringDesignSchonheim`.  Relabelling the
remaining points with `Fin.succAbove` lets us start the recursion from a
stronger theorem about pair coverings in the original `LowerBound` type.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoveringDesignLift

open LeapsInBounds.CoveringDesign Finset

variable {v k t m : ℕ}

/-- The blocks incident to a point give a covering on the other points. -/
private theorem degree_ge (seed : LowerBound v k t m)
    {B : Finset (Finset (Fin (v + 1)))} (hB : IsCovering (v + 1) (k + 1) (t + 1) B)
    (x : Fin (v + 1)) : m ≤ (B.filter (x ∈ ·)).card := by
  let pull (b : Finset (Fin (v + 1))) := univ.filter fun i : Fin v => x.succAbove i ∈ b
  have erase_eq (b : Finset (Fin (v + 1))) : (pull b).image x.succAbove = b.erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨x.succAbove_ne i, (mem_filter.mp hi).2⟩
    · intro hy
      obtain ⟨hne, hb⟩ := mem_erase.mp hy
      obtain ⟨i, heq⟩ := Fin.exists_succAbove_eq hne
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, heq.symm ▸ hb⟩, heq⟩
  refine (seed ((B.filter (x ∈ ·)).image pull) ⟨?_, ?_⟩).trans card_image_le
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
    obtain ⟨hbB, hxb⟩ := mem_filter.mp hb
    have h := congrArg card (erase_eq b)
    rw [card_image_of_injective _ Fin.succAbove_right_injective,
      card_erase_of_mem hxb, hB.1 b hbB] at h
    exact h
  · intro T hT
    have hmiss : x ∉ T.image x.succAbove := by
      intro hx
      obtain ⟨i, _, heq⟩ := mem_image.mp hx
      exact x.succAbove_ne i heq
    obtain ⟨b, hb, hsub⟩ := hB.2 (insert x (T.image x.succAbove))
      (by rw [card_insert_of_notMem hmiss,
        card_image_of_injective _ Fin.succAbove_right_injective, hT])
    have hxb : x ∈ b := hsub (mem_insert_self _ _)
    refine ⟨pull b, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, rfl⟩, ?_⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i, hsub (mem_insert_of_mem (mem_image_of_mem _ hi))⟩

/-- Schönheim's inequality with an arbitrary lower bound on the smaller design.
The resulting lower bound is the ceiling of `(v + 1) * m / (k + 1)`. -/
theorem pointDeletion (seed : LowerBound v k t m) :
    LowerBound (v + 1) (k + 1) (t + 1) (((v + 1) * m + k) / (k + 1)) := by
  intro B hB
  have hsum : ∑ x : Fin (v + 1), (B.filter (x ∈ ·)).card = (k + 1) * B.card := by
    simp only [card_filter]
    rw [sum_comm]
    have col (b : Finset (Fin (v + 1))) (hb : b ∈ B) :
        ∑ x : Fin (v + 1), (if x ∈ b then 1 else 0 : ℕ) = k + 1 := by
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (subset_univ b), hB.1 b hb]
    rw [sum_congr rfl col, sum_const, smul_eq_mul, mul_comm]
  have h := sum_le_sum (s := univ) (fun x _ => degree_ge seed hB x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hsum] at h
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos k)]
  exact Nat.add_le_add_right h k

theorem lower_8_5_3 : LowerBound 8 5 3 8 :=
  pointDeletion CoveringDesignFive.lower_7_4_2

theorem lower_9_6_4 : LowerBound 9 6 4 12 :=
  pointDeletion lower_8_5_3

theorem lower_12_7_3 : LowerBound 12 7 3 11 :=
  pointDeletion CoveringDesignSix.lower_11_6_2

theorem lower_13_8_4 : LowerBound 13 8 4 18 :=
  pointDeletion lower_12_7_3

theorem lower_14_8_3 : LowerBound 14 8 3 11 :=
  pointDeletion CoveringDesignSix.lower_13_7_2

end LeapsInBounds.Proofs.CoveringDesignLift
