module
public import LeapsInBounds.Proofs.CoveringDesignLinks
public import Mathlib.Data.Finset.Powerset

/-!
# Unique supports in a six-block link

A degree-six point in a hypothetical twelve-block covering has three
blocks in common with every other point. If the support of another
degree-six point repeats in this link, three points use up the twelve
blocks in four groups of three. Any fourth minimum point would then
have odd degree.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignStars
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignLinks

variable {v k : ℕ} {B : Finset (Finset (Fin v))}

def minima (B : Finset (Finset (Fin v))) := univ.filter (fun x => deg B x = 6)
@[simp] theorem is_min {x : Fin v} : x ∈ minima B ↔ deg B x = 6 := by simp [minima]

theorem many (hB : IsCovering v k 3 B) (low : ∀ x, 6 ≤ deg B x) :
    7*v ≤ B.card*k + (minima B).card := by
  have pt (x) (_ : x ∈ univ) : 7 ≤ deg B x + (if x ∈ minima B then 1 else 0) := by
    have := low x
    simp only [is_min]
    split <;> omega
  have h := sum_le_sum pt
  rw [sum_const, Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,total hB,
      ← card_filter,filter_mem_eq_inter,univ_inter,mul_comm] at h
  exact h

theorem intersection (B : Finset (Finset (Fin v))) (x y : Fin v) :
    rows B x ∩ rows B y = rows (rows B x) y := by ext; simp; tauto

theorem unique (size : B.card ≤ 12) (many : 4 ≤ (minima B).card)
    (low : ∀ x, 6 ≤ deg B x)
    (exactly : ∀ x ∈ minima B, ∀ y, y ≠ x → mult B x y = 3)
    {x y z} (hx : x ∈ minima B) (hy : y ∈ minima B) (ny : y ≠ x)
    (same : rows (rows B x) y = rows (rows B x) z) : y = z := by
  by_contra ne
  let X := rows B x
  let Y := rows B y
  let Z := rows B z
  let A := X ∩ Y
  have sx : X.card = 6 := is_min.mp hx
  have sy : Y.card = 6 := is_min.mp hy
  have sz : 6 ≤ Z.card := low z
  have sa : A.card = 3 := by unfold A X Y; rw [intersection]; exact exactly _ hx _ ny
  have xz : X ∩ Z = A := by unfold A X Y Z; rw [intersection,intersection,same]
  have yz : Y ∩ Z = A := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      exact mem_inter.mpr ⟨(mem_inter.mp hb).2,(mem_inter.mp (xz.symm ▸ hb : b ∈ X ∩ Z)).2⟩
    · rw [sa, show Y ∩ Z = rows (rows B y) z from intersection B y z]
      exact (exactly _ hy _ (Ne.symm ne)).le
  have both : (X ∪ Y) ∩ Z = A := by rw [union_inter_distrib_right, xz,yz,union_self]
  have sub (u : Fin v) : rows B u ⊆ B := filter_subset _ _
  have all : X ∪ Y ∪ Z = B := by
    refine eq_of_subset_of_card_le (union_subset (union_subset (sub x) (sub y)) (sub z)) ?_
    have h := card_union_add_card_inter X Y
    have g := card_union_add_card_inter (X ∪ Y) Z
    rw [both] at g
    change (X ∪ Y).card + A.card = _ at h
    omega
  have small : ({x,y,z} : Finset _).card < (minima B).card :=
    (card_insert_le x {y,z}).trans_lt (by rw [card_pair_eq_two_iff.mpr ne]; omega)
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton,not_or] at nw
  let W := rows B w
  have count (u) (nu : w ≠ u) : (W ∩ rows B u).card = 3 := by
    unfold W; rw [intersection]; exact exactly w hw u nu.symm
  have a := card_union_add_card_inter (W ∩ X) (W ∩ Y)
  have b := card_union_add_card_inter (W ∩ (X ∪ Y)) (W ∩ Z)
  have law (U V : Finset (Finset (Fin v))) :
      (W ∩ U) ∩ (W ∩ V) = W ∩ (U ∩ V) := by ext; simp; tauto
  rw [law,← inter_union_distrib_left,show (W ∩ X).card = 3 from count x nw.1,
    show (W ∩ Y).card = 3 from count y nw.2.1] at a
  rw [law,← inter_union_distrib_left,both,all,inter_eq_left.mpr (sub w),
    show W.card = 6 from is_min.mp hw,show (W ∩ Z).card = 3 from count z nw.2.2] at b
  unfold A at b
  omega

end LeapsInBounds.Proofs.CoveringDesignStars
